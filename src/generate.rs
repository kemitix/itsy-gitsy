/*
 * Copyright 2023 Trevor Bentley
 *
 * Author: Trevor Bentley
 * Contact: gitsy@@trevorbentley.com
 * Source: https://github.com/mrmekon/itsy-gitsy
 *
 * This file is part of Itsy-Gitsy.
 *
 * Itsy-Gitsy is free software: you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as published by
 * the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * Itsy-Gitsy is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public License
 * along with Itsy-Gitsy.  If not, see <http://www.gnu.org/licenses/>.
 */
use crate::{
    error,
    git::{dir_listing, parse_repo, GitFile, GitObject, GitRepo, GitsyMetadata},
    loud, louder, loudest, normal, normal_noln,
    settings::{GitsyCli, GitsyRepoDescriptions, GitsySettings, GitsySettingsOutputs, GitsySettingsRepo},
    template::{
        DirFilter, FileFilter, HexFilter, MaskFilter, OctFilter, Pagination, TsDateFn, TsTimestampFn, UrlStringFilter,
    },
    util::{sanitize_path_component, GitsyError, GitsyErrorKind, VERBOSITY},
};
use chrono::{DateTime, Local};
use git2::{Error, Repository};
use rayon::prelude::*;
use std::cmp;
use std::collections::BTreeMap;
use std::fs::File;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;
use tera::{Context, Tera};

#[cfg(feature = "markdown")]
use pulldown_cmark::{html, Event, Options, Parser as MdParser, Tag};

#[cfg(any(feature = "highlight", feature = "highlight_fast"))]
use syntect::{
    highlighting::ThemeSet,
    html::{css_for_theme_with_class_style, ClassStyle, ClassedHTMLGenerator},
    parsing::SyntaxSet,
    util::LinesWithEndings,
};

macro_rules! size_check {
    ($settings:expr, $cur:expr, $total:expr, $action:expr) => {
        let cur: usize = $cur;
        if cur > $settings.limit_repo_size.unwrap_or(usize::MAX) {
            $action;
        }
        let total: usize = $total;
        if total.saturating_add($cur) > $settings.limit_total_size.unwrap_or(usize::MAX) {
            $action;
        }
    };
}

macro_rules! size_check_atomic {
    ($settings:expr, $cur:expr, $total:expr, $action:expr) => {
        let cur: usize = $cur.load(Ordering::SeqCst);
        if cur > $settings.limit_repo_size.unwrap_or(usize::MAX) {
            $action;
        }
        let total: usize = $total.load(Ordering::SeqCst);
        if total.saturating_add(cur) > $settings.limit_total_size.unwrap_or(usize::MAX) {
            $action;
        }
    };
}

/// Maps the relative links and images of a README to pages and raw copies
/// of the branch tree.  A text file links to its file page, a directory to
/// its dir page, and an image or a binary file to a raw copy of its blob,
/// written next to its file page as HASH.EXT.
#[cfg_attr(not(feature = "markdown"), allow(dead_code))]
struct ReadmeLinks<'a> {
    outputs: &'a GitsySettingsOutputs,
    repo: &'a GitRepo,
    readme_dir: Vec<&'a str>,
    root_url: String,
}

/// A blob that a README references, and the path of its raw copy.
#[cfg_attr(not(feature = "markdown"), allow(dead_code))]
struct RawCopy {
    blob_id: String,
    path: PathBuf,
}

#[cfg_attr(not(feature = "markdown"), allow(dead_code))]
impl<'a> ReadmeLinks<'a> {
    fn url(&self, path: &Path) -> String {
        format!("{}/{}", self.root_url, self.outputs.to_relative(&path))
    }

    /// The new URL for a link or image destination, and the raw copy it
    /// needs.  None leaves the destination unchanged.
    fn rewrite(&self, dest: &str, is_image: bool) -> Option<(String, Option<RawCopy>)> {
        let has_scheme = dest
            .split_once(':')
            .map(|(s, _)| {
                s.chars().next().map(|c| c.is_ascii_alphabetic()).unwrap_or(false)
                    && s.chars().all(|c| c.is_ascii_alphanumeric() || "+.-".contains(c))
            })
            .unwrap_or(false);
        if dest.is_empty() || dest.starts_with('#') || dest.starts_with('/') || has_scheme {
            return None;
        }
        let (target, anchor) = match dest.split_once('#') {
            Some((target, anchor)) => (target, format!("#{}", anchor)),
            None => (dest, String::new()),
        };
        let mut segments = self.readme_dir.clone();
        for segment in target.split('/') {
            match segment {
                "" | "." => {}
                ".." => {
                    if segments.pop().is_none() {
                        error!("Warning: README link leaves the repository, left unchanged: {}", dest);
                        return None;
                    }
                }
                _ => segments.push(segment),
            }
        }
        let path = segments.join("/");
        let file = match self.repo.all_files.iter().find(|f| f.path == path) {
            Some(file) if !path.is_empty() => file,
            _ => {
                error!("Warning: README link target not found, left unchanged: {}", dest);
                return None;
            }
        };
        let page = match file.kind.as_str() {
            "dir" => self.outputs.dir(Some(self.repo), Some(file)),
            "file" => self.outputs.file(Some(self.repo), Some(file)),
            _ => vec![],
        };
        let page = match page.first() {
            Some((_, page)) => page.clone(),
            None => {
                error!("Warning: README link target has no output page, left unchanged: {}", dest);
                return None;
            }
        };
        let extension = Path::new(&path).extension().map(|x| sanitize_path_component(&x.to_string_lossy()));
        let is_html = extension.as_deref().map(|x| x.eq_ignore_ascii_case("html")).unwrap_or(false);
        if file.kind == "file" && (is_image || file.is_binary) && !is_html {
            let name = match &extension {
                Some(x) if !x.is_empty() => format!("{}.{}", file.id, x),
                _ => file.id.clone(),
            };
            let raw = page.with_file_name(name);
            let url = format!("{}{}", self.url(&raw), anchor);
            return Some((url, Some(RawCopy { blob_id: file.id.clone(), path: raw })));
        }
        Some((format!("{}{}", self.url(&page), anchor), None))
    }

    fn write_raw_copies(&self, repo: &Repository, raw_copies: &[RawCopy]) {
        for raw in raw_copies {
            if raw.path.exists() {
                continue;
            }
            assert!(
                self.outputs.assert_valid(&raw.path),
                "ERROR: attempted to write invalid path: {}",
                raw.path.display()
            );
            let written = git2::Oid::from_str(&raw.blob_id)
                .and_then(|id| repo.find_blob(id))
                .map_err(|e| e.to_string())
                .and_then(|blob| std::fs::write(&raw.path, blob.content()).map_err(|e| e.to_string()));
            match written {
                Ok(_) => louder!(" - wrote raw copy: {}", raw.path.display()),
                Err(e) => error!("Warning: failed to write raw copy {}: {}", raw.path.display(), e),
            }
        }
    }
}

pub struct GitsyGenerator {
    cli: GitsyCli,
    settings: GitsySettings,
    repo_descriptions: GitsyRepoDescriptions,
    tera: Option<Tera>,
    total_bytes: AtomicUsize,
    generated_dt: DateTime<Local>,
}

impl GitsyGenerator {
    pub fn new(cli: GitsyCli, settings: GitsySettings, repo_descriptions: GitsyRepoDescriptions) -> GitsyGenerator {
        GitsyGenerator {
            cli,
            settings,
            repo_descriptions,
            tera: None,
            total_bytes: AtomicUsize::new(0),
            generated_dt: chrono::offset::Local::now(),
        }
    }
    fn new_context(&self, repo: Option<&GitRepo>) -> Result<Context, GitsyError> {
        let mut ctx = match repo {
            Some(repo) => Context::from_serialize(repo)?,
            _ => Context::new(),
        };
        if let Some(extra) = &self.settings.extra {
            ctx.try_insert("extra", extra)
                .expect("Failed to add extra settings to template engine.");
        }
        if let Some(site_name) = &self.settings.site_name {
            ctx.insert("site_name", site_name);
        }
        if let Some(site_url) = &self.settings.site_url {
            let site_url = match site_url.chars().last() {
                Some('/') => &site_url[0..site_url.len() - 1],
                _ => site_url,
            };
            ctx.insert("site_url", site_url);
        }
        if let Some(site_description) = &self.settings.site_description {
            ctx.insert("site_description", site_description);
        }
        ctx.insert("site_dir", &self.settings.outputs.output_dir());
        if self.settings.outputs.global_assets.is_some() {
            ctx.insert(
                "site_assets",
                &self
                    .settings
                    .outputs
                    .to_relative(&self.settings.outputs.global_assets::<GitFile>(None, None)),
            );
        }
        ctx.insert("site_generated_ts", &self.generated_dt.timestamp());
        ctx.insert("site_generated_offset", &self.generated_dt.offset().local_minus_utc());
        Ok(ctx)
    }

    fn find_repo(&self, name: &str, repo_desc: &GitsySettingsRepo) -> Result<String, GitsyError> {
        let repo_path = match &repo_desc.path {
            url if url.starts_with("https://") || url.to_str().unwrap_or_default().contains("@") => {
                if self.settings.outputs.cloned_repos.is_none() {
                    return Err(GitsyError::kind(
                        GitsyErrorKind::Settings,
                        Some(&format!(
                            "ERROR: Found remote repo [{}], but `cloned_repos` directory not configured.",
                            name
                        )),
                    ));
                };
                let clone_path: PathBuf = [self.settings.outputs.cloned_repos.as_deref().unwrap(), name]
                    .iter()
                    .collect();
                match Repository::open(&clone_path) {
                    Ok(r) => {
                        match self.settings.fetch_remote {
                            Some(false) => {}
                            _ => { // explicitly true, or unspecified (default)
                                // Repo already cloned, so update all refs
                                let refs: Vec<String> = r
                                    .references()
                                    .expect(&format!("Unable to enumerate references for repo [{}]", name))
                                    .map(|x| {
                                        x.expect(&format!("Found invalid reference in repo [{}]", name))
                                            .name()
                                            .expect(&format!("Found unnamed reference in repo: [{}]", name))
                                            .to_string()
                                    })
                                    .collect();
                                r.find_remote("origin")
                                    .expect(&format!("Clone of repo [{}] missing `origin` remote.", name))
                                    .fetch(&refs, None, None)
                                    .expect(&format!("Failed to fetch updates from remote repo [{}]", name));
                            },
                        }
                        clone_path.to_string_lossy().to_string()
                    }
                    Err(_) => {
                        let mut builder = git2::build::RepoBuilder::new();

                        // TODO: git2-rs's ssh support just doesn't seem to
                        // work.  It finds the repo, but fails to either
                        // decrypt or use the private key.
                        //
                        //if !url.starts_with("https://") {
                        //    use secrecy::ExposeSecret;
                        //    // this must be SSH, which needs credentials.
                        //    let mut callbacks = git2::RemoteCallbacks::new();
                        //    callbacks.credentials(|_url, username_from_url, _allowed_types| {
                        //        //git2::Cred::ssh_key_from_agent(username_from_url.unwrap())
                        //
                        //        let keyfile = format!("{}/.ssh/id_rsa", std::env::var("HOME").unwrap());
                        //        let passphrase = pinentry::PassphraseInput::with_default_binary().unwrap()
                        //            .with_description(&format!("Enter passphrase for SSH key {} (repo: {})",
                        //                                       keyfile, url.display()))
                        //            .with_prompt("Passphrase:")
                        //            .interact().unwrap();
                        //        git2::Cred::ssh_key(
                        //            username_from_url.unwrap(),
                        //            None,
                        //            Path::new(&keyfile),
                        //            Some(passphrase.expose_secret()),
                        //        )
                        //    });
                        //    let mut options = git2::FetchOptions::new();
                        //    options.remote_callbacks(callbacks);
                        //    builder.fetch_options(options);
                        //}
                        builder
                            .bare(true)
                            .clone(&url.to_string_lossy().to_string(), &clone_path)
                            .expect(&format!("Failed to clone remote repo [{}]", name));
                        clone_path.to_string_lossy().to_string()
                    }
                }
            }
            dir => {
                match dir.metadata() {
                    Ok(m) if m.is_dir() => {}
                    _ => {
                        error!(
                            "ERROR: local repository [{}]: directory not found: {}",
                            name,
                            dir.display()
                        );
                        return Err(GitsyError::kind(
                            GitsyErrorKind::Settings,
                            Some(&format!("ERROR: Local repository not found: {}", name)),
                        ));
                    }
                }
                dir.to_string_lossy().to_string()
            }
        };
        Ok(repo_path)
    }

    fn readme_links<'a>(&'a self, parsed_repo: &'a GitRepo, readme: &'a GitFile) -> ReadmeLinks<'a> {
        let root_url = match &self.settings.site_url {
            Some(site_url) => site_url.trim_end_matches('/').to_string(),
            None => self.settings.outputs.output_dir().to_string_lossy().to_string(),
        };
        let mut readme_dir: Vec<&str> = readme.path.split('/').collect();
        readme_dir.pop();
        ReadmeLinks {
            outputs: &self.settings.outputs,
            repo: parsed_repo,
            readme_dir,
            root_url,
        }
    }

    #[cfg(feature = "markdown")]
    fn parse_markdown(contents: &str, readme_links: Option<&ReadmeLinks>) -> (String, Vec<RawCopy>) {
        let mut options = Options::empty();
        options.insert(Options::ENABLE_STRIKETHROUGH);
        options.insert(Options::ENABLE_TABLES);
        let mut raw_copies: Vec<RawCopy> = vec![];
        let parser = MdParser::new_ext(contents, options).map(|event| match (readme_links, event) {
            (Some(links), Event::Start(Tag::Link(kind, dest, title))) => match links.rewrite(&dest, false) {
                Some((url, raw)) => {
                    raw_copies.extend(raw);
                    Event::Start(Tag::Link(kind, url.into(), title))
                }
                None => Event::Start(Tag::Link(kind, dest, title)),
            },
            (Some(links), Event::Start(Tag::Image(kind, dest, title))) => match links.rewrite(&dest, true) {
                Some((url, raw)) => {
                    raw_copies.extend(raw);
                    Event::Start(Tag::Image(kind, url.into(), title))
                }
                None => Event::Start(Tag::Image(kind, dest, title)),
            },
            (_, event) => event,
        });
        let mut html_output: String = String::with_capacity(contents.len() * 3 / 2);
        html::push_html(&mut html_output, parser);
        (html_output, raw_copies)
    }

    #[cfg(any(feature = "highlight", feature = "highlight_fast"))]
    fn syntax_highlight(contents: &str, extension: &str) -> String {
        let syntax_set = SyntaxSet::load_defaults_newlines();
        let syntax = match syntax_set.find_syntax_by_extension(extension) {
            Some(s) => s,
            _ => {
                return contents.to_string();
            }
        };
        let mut html_generator = ClassedHTMLGenerator::new_with_class_style(syntax, &syntax_set, ClassStyle::Spaced);
        for line in LinesWithEndings::from(contents) {
            match html_generator.parse_html_for_line_which_includes_newline(line) {
                Ok(_) => {}
                Err(_) => {
                    error!("Warning: failed to apply syntax highlighting.");
                    return contents.to_string();
                }
            }
        }
        html_generator.finalize()
    }

    #[cfg_attr(not(feature = "markdown"), allow(unused_variables))]
    fn fill_file_contents(
        repo: &Repository,
        file: &GitFile,
        settings: &GitsySettingsRepo,
        readme_links: Option<&ReadmeLinks>,
    ) -> Result<GitFile, Error> {
        let mut file = file.clone();
        if file.kind == "file" {
            let blob = repo.find_blob(git2::Oid::from_str(&file.id)?)?;
            file.contents = match blob.is_binary() {
                false => {
                    let path = Path::new(&file.path);
                    let cstr = String::from_utf8_lossy(blob.content()).to_string();
                    let (content, rendered, pre) = match path.extension() {
                        #[cfg(feature = "markdown")]
                        Some(x) if settings.render_markdown.unwrap_or(false) && x == "md" => {
                            loudest!(" - rendering Markdown in {}", path.display());
                            let (cstr, raw_copies) = GitsyGenerator::parse_markdown(&cstr, readme_links);
                            if let Some(links) = readme_links {
                                links.write_raw_copies(repo, &raw_copies);
                            }
                            (cstr, true, false)
                        }
                        #[cfg(any(feature = "highlight", feature = "highlight_fast"))]
                        Some(x) if settings.syntax_highlight.unwrap_or(false) => {
                            loudest!(" - syntax highlighting {}", path.display());
                            (
                                GitsyGenerator::syntax_highlight(&cstr, x.to_string_lossy().to_string().as_str()),
                                true,
                                true,
                            )
                        }
                        _ => (cstr, false, true),
                    };
                    file.contents_safe = rendered;
                    file.contents_preformatted = pre;
                    Some(content)
                }
                true => Some(format!("[Binary data ({} bytes)]", blob.content().len())),
            };
        }
        Ok(file)
    }

    fn write_rendered<P: AsRef<Path>>(&self, path: &P, rendered: &str) -> usize {
        let path: &Path = path.as_ref();
        assert!(
            self.settings.outputs.assert_valid(&path),
            "ERROR: attempted to write invalid path: {}",
            path.display()
        );
        // Write the file to disk
        let mut file = File::create(path).expect(&format!("Unable to write to output path: {}", path.display()));
        file.write(rendered.as_bytes())
            .expect(&format!("Failed to save rendered html to path: {}", path.display()));
        louder!(" - wrote file: {}", path.display());
        rendered.as_bytes().len()
    }

    fn tera_init(&self) -> Result<Tera, GitsyError> {
        let mut template_path = self.settings.outputs.template_dir();
        template_path.push("**");
        template_path.push("*.html");
        let mut tera = Tera::new(&template_path.to_string_lossy().to_string())?;
        tera.register_filter("only_files", FileFilter {});
        tera.register_filter("only_dirs", DirFilter {});
        tera.register_filter("hex", HexFilter {});
        tera.register_filter("oct", OctFilter {});
        tera.register_filter("mask", MaskFilter {});
        tera.register_filter("url_string", UrlStringFilter {});
        tera.register_function("ts_to_date", TsDateFn {});
        tera.register_function("ts_to_git_timestamp", TsTimestampFn {});
        Ok(tera)
    }

    pub fn gen_repo_list(&self, ctx: &Context) -> Result<usize, GitsyError> {
        let tera = self.tera.as_ref().expect("ERROR: generate called without a context!?");
        let mut global_bytes = 0;
        for (templ_path, out_path) in self.settings.outputs.repo_list::<GitRepo>(None, None) {
            let templ_path = templ_path.to_str().expect(&format!(
                "ERROR: a summary template path is invalid: {}",
                templ_path.display()
            ));
            let out_path = out_path.to_str().expect(&format!(
                "ERROR: a summary output path is invalid: {}",
                out_path.display()
            ));
            let rendered = tera.render(templ_path, &ctx)?;
            global_bytes += self.write_rendered(&out_path, &rendered);
        }
        Ok(global_bytes)
    }

    pub fn gen_error(&self, ctx: &Context) -> Result<usize, GitsyError> {
        let tera = self.tera.as_ref().expect("ERROR: generate called without a context!?");
        let mut global_bytes = 0;
        for (templ_path, out_path) in self.settings.outputs.error::<GitRepo>(None, None) {
            let templ_path = templ_path.to_str().expect(&format!(
                "ERROR: a summary template path is invalid: {}",
                templ_path.display()
            ));
            let out_path = out_path.to_str().expect(&format!(
                "ERROR: a summary output path is invalid: {}",
                out_path.display()
            ));
            match tera.render(templ_path, &ctx) {
                Ok(rendered) => {
                    global_bytes += self.write_rendered(&out_path, &rendered);
                }
                Err(x) => match x.kind {
                    _ => error!("ERROR: {:?}", x),
                },
            }
        }
        Ok(global_bytes)
    }

    pub fn gen_summary(
        &self,
        ctx: &Context,
        atomic_bytes: &AtomicUsize,
        parsed_repo: &GitRepo,
        repo_desc: &GitsySettingsRepo,
        _repo: &Repository,
    ) -> Result<usize, GitsyError> {
        let tera = self.tera.as_ref().expect("ERROR: generate called without a context!?");
        let mut repo_bytes = 0;
        for (templ_path, out_path) in self.settings.outputs.summary::<GitRepo>(Some(parsed_repo), None) {
            let templ_path = templ_path.to_str().expect(&format!(
                "ERROR: a summary template path is invalid: {}",
                templ_path.display()
            ));
            let out_path = out_path.to_str().expect(&format!(
                "ERROR: a summary output path is invalid: {}",
                out_path.display()
            ));
            match tera.render(templ_path, &ctx) {
                Ok(rendered) => {
                    let bytes = self.write_rendered(&out_path, &rendered);
                    repo_bytes += bytes;
                    atomic_bytes.fetch_add(bytes, Ordering::SeqCst);
                }
                Err(x) => match x.kind {
                    _ => error!("ERROR: {:?}", x),
                },
            }
            size_check_atomic!(
                repo_desc,
                atomic_bytes,
                self.total_bytes,
                return Err(GitsyError::kind(
                    GitsyErrorKind::Settings,
                    Some("ERROR: size limit exceeded")
                ))
            );
        }
        Ok(repo_bytes)
    }

    pub fn gen_history(
        &self,
        ctx: &Context,
        atomic_bytes: &AtomicUsize,
        parsed_repo: &GitRepo,
        repo_desc: &GitsySettingsRepo,
        _repo: &Repository,
    ) -> Result<usize, GitsyError> {
        let tera = self.tera.as_ref().expect("ERROR: generate called without a context!?");
        let repo_bytes = AtomicUsize::new(0);
        for (templ_path, out_path) in self.settings.outputs.history::<GitRepo>(Some(parsed_repo), None) {
            let templ_path = templ_path.to_str().expect(&format!(
                "ERROR: a summary template path is invalid: {}",
                templ_path.display()
            ));
            let out_path = out_path.to_str().expect(&format!(
                "ERROR: a summary output path is invalid: {}",
                out_path.display()
            ));
            let pages = parsed_repo.history.chunks(self.settings.paginate_history());
            let page_count = pages.len();
            parsed_repo
                .history
                .par_chunks(self.settings.paginate_history())
                .enumerate()
                .try_for_each(|(idx, page)| {
                    let mut paged_ctx = ctx.clone();
                    let pagination = Pagination::new(idx + 1, page_count, &out_path);
                    // make sure the 'commits' map contains the same
                    // commits as the current page.
                    let commits: BTreeMap<String, GitObject> = page
                        .iter()
                        .map(|entry| match parsed_repo.commits.get(&entry.full_hash) {
                            Some(com) => Some((entry.full_hash.clone(), com.clone())),
                            _ => None,
                        })
                        .map_while(|x| x)
                        .collect();
                    if repo_desc.limit_commit_ids_to_related == Some(true) {
                        let parent_ids: Vec<String> = commits.keys().cloned().collect();
                        paged_ctx.insert("commit_ids", &parent_ids);
                    }
                    paged_ctx.insert("page", &pagination.with_relative_paths());
                    paged_ctx.insert("history", &page);
                    paged_ctx.insert("commits", &commits);
                    let rendered = tera.render(templ_path, &paged_ctx)?;
                    let bytes = self.write_rendered(&pagination.cur_page, &rendered);
                    repo_bytes.fetch_add(bytes, Ordering::SeqCst);
                    atomic_bytes.fetch_add(bytes, Ordering::SeqCst);
                    paged_ctx.remove("page");
                    paged_ctx.remove("history");
                    paged_ctx.remove("commits");
                    size_check_atomic!(
                        repo_desc,
                        atomic_bytes,
                        self.total_bytes,
                        return Err(GitsyError::kind(
                            GitsyErrorKind::Settings,
                            Some("ERROR: size limit exceeded")
                        ))
                    );
                    Ok::<(), GitsyError>(())
                })?;
        }
        Ok(repo_bytes.load(Ordering::SeqCst))
    }

    pub fn gen_commit(
        &self,
        ctx: &Context,
        atomic_bytes: &AtomicUsize,
        parsed_repo: &GitRepo,
        repo_desc: &GitsySettingsRepo,
        _repo: &Repository,
    ) -> Result<usize, GitsyError> {
        let mut ctx = ctx.clone();
        let tera = self.tera.as_ref().expect("ERROR: generate called without a context!?");
        let mut repo_bytes = 0;
        for (_id, commit) in &parsed_repo.commits {
            ctx.try_insert("commit", &commit)
                .expect("Failed to add commit to template engine.");
            if repo_desc.limit_commit_ids_to_related == Some(true) {
                let parent_ids: Vec<String> = commit
                    .parents
                    .iter()
                    .filter(|x| parsed_repo.commits.contains_key(*x))
                    .cloned()
                    .collect();
                ctx.insert("commit_ids", &parent_ids);
            }
            for (templ_path, out_path) in self.settings.outputs.commit(Some(parsed_repo), Some(commit)) {
                let templ_path = templ_path.to_str().expect(&format!(
                    "ERROR: a summary template path is invalid: {}",
                    templ_path.display()
                ));
                let out_path = out_path.to_str().expect(&format!(
                    "ERROR: a summary output path is invalid: {}",
                    out_path.display()
                ));
                match tera.render(templ_path, &ctx) {
                    Ok(rendered) => {
                        let bytes = self.write_rendered(&out_path, &rendered);
                        repo_bytes += bytes;
                        atomic_bytes.fetch_add(bytes, Ordering::SeqCst);
                    }
                    Err(x) => match x.kind {
                        _ => error!("ERROR: {:?}", x),
                    },
                }
            }
            ctx.remove("commit");
            size_check_atomic!(
                repo_desc,
                atomic_bytes,
                self.total_bytes,
                return Err(GitsyError::kind(
                    GitsyErrorKind::Settings,
                    Some("ERROR: size limit exceeded")
                ))
            );
        }
        Ok(repo_bytes)
    }

    pub fn gen_branches(
        &self,
        ctx: &Context,
        atomic_bytes: &AtomicUsize,
        parsed_repo: &GitRepo,
        repo_desc: &GitsySettingsRepo,
        _repo: &Repository,
    ) -> Result<usize, GitsyError> {
        let tera = self.tera.as_ref().expect("ERROR: generate called without a context!?");
        let mut repo_bytes = 0;
        for (templ_path, out_path) in self.settings.outputs.branches::<GitRepo>(Some(parsed_repo), None) {
            let templ_path = templ_path.to_str().expect(&format!(
                "ERROR: a summary template path is invalid: {}",
                templ_path.display()
            ));
            let out_path = out_path.to_str().expect(&format!(
                "ERROR: a summary output path is invalid: {}",
                out_path.display()
            ));
            let mut paged_ctx = ctx.clone();
            paged_ctx.remove("branches");
            let pages = parsed_repo.branches.chunks(self.settings.paginate_branches());
            let page_count = pages.len();
            for (idx, page) in pages.enumerate() {
                let pagination = Pagination::new(idx + 1, page_count, &out_path);
                paged_ctx.insert("page", &pagination.with_relative_paths());
                paged_ctx.insert("branches", &page);
                match tera.render(templ_path, &paged_ctx) {
                    Ok(rendered) => {
                        let bytes = self.write_rendered(&pagination.cur_page, &rendered);
                        repo_bytes += bytes;
                        atomic_bytes.fetch_add(bytes, Ordering::SeqCst);
                    }
                    Err(x) => match x.kind {
                        _ => error!("ERROR: {:?}", x),
                    },
                }
                paged_ctx.remove("page");
                paged_ctx.remove("branches");
            }
            size_check_atomic!(
                repo_desc,
                atomic_bytes,
                self.total_bytes,
                return Err(GitsyError::kind(
                    GitsyErrorKind::Settings,
                    Some("ERROR: size limit exceeded")
                ))
            );
        }
        Ok(repo_bytes)
    }

    pub fn gen_branch(
        &self,
        ctx: &Context,
        atomic_bytes: &AtomicUsize,
        parsed_repo: &GitRepo,
        repo_desc: &GitsySettingsRepo,
        _repo: &Repository,
    ) -> Result<usize, GitsyError> {
        let mut ctx = ctx.clone();
        let tera = self.tera.as_ref().expect("ERROR: generate called without a context!?");
        let mut repo_bytes = 0;
        for branch in &parsed_repo.branches {
            ctx.insert("branch", branch);
            if repo_desc.limit_commit_ids_to_related == Some(true) {
                let parent_ids: Vec<String> = [&branch.full_hash]
                    .iter()
                    .filter(|x| parsed_repo.commits.contains_key(**x))
                    .map(|x| (**x).clone())
                    .collect();
                ctx.insert("commit_ids", &parent_ids);
            }
            for (templ_path, out_path) in self.settings.outputs.branch(Some(parsed_repo), Some(branch)) {
                let templ_path = templ_path.to_str().expect(&format!(
                    "ERROR: a summary template path is invalid: {}",
                    templ_path.display()
                ));
                let out_path = out_path.to_str().expect(&format!(
                    "ERROR: a summary output path is invalid: {}",
                    out_path.display()
                ));
                match tera.render(templ_path, &ctx) {
                    Ok(rendered) => {
                        let bytes = self.write_rendered(&out_path, &rendered);
                        repo_bytes += bytes;
                        atomic_bytes.fetch_add(bytes, Ordering::SeqCst);
                    }
                    Err(x) => match x.kind {
                        _ => error!("ERROR: {:?}", x),
                    },
                }
            }
            ctx.remove("branch");
            size_check_atomic!(
                repo_desc,
                atomic_bytes,
                self.total_bytes,
                return Err(GitsyError::kind(
                    GitsyErrorKind::Settings,
                    Some("ERROR: size limit exceeded")
                ))
            );
        }
        Ok(repo_bytes)
    }

    pub fn gen_tags(
        &self,
        ctx: &Context,
        atomic_bytes: &AtomicUsize,
        parsed_repo: &GitRepo,
        repo_desc: &GitsySettingsRepo,
        _repo: &Repository,
    ) -> Result<usize, GitsyError> {
        let tera = self.tera.as_ref().expect("ERROR: generate called without a context!?");
        let mut repo_bytes = 0;
        for (templ_path, out_path) in self.settings.outputs.tags::<GitRepo>(Some(parsed_repo), None) {
            let templ_path = templ_path.to_str().expect(&format!(
                "ERROR: a summary template path is invalid: {}",
                templ_path.display()
            ));
            let out_path = out_path.to_str().expect(&format!(
                "ERROR: a summary output path is invalid: {}",
                out_path.display()
            ));
            let mut paged_ctx = ctx.clone();
            paged_ctx.remove("tags");
            let pages = parsed_repo.tags.chunks(self.settings.paginate_tags());
            let page_count = pages.len();
            for (idx, page) in pages.enumerate() {
                let pagination = Pagination::new(idx + 1, page_count, &out_path);
                paged_ctx.insert("page", &pagination.with_relative_paths());
                paged_ctx.insert("tags", &page);
                match tera.render(templ_path, &paged_ctx) {
                    Ok(rendered) => {
                        let bytes = self.write_rendered(&pagination.cur_page, &rendered);
                        repo_bytes += bytes;
                        atomic_bytes.fetch_add(bytes, Ordering::SeqCst);
                    }
                    Err(x) => match x.kind {
                        _ => error!("ERROR: {:?}", x),
                    },
                }
                paged_ctx.remove("page");
                paged_ctx.remove("tags");
                size_check_atomic!(
                    repo_desc,
                    atomic_bytes,
                    self.total_bytes,
                    return Err(GitsyError::kind(
                        GitsyErrorKind::Settings,
                        Some("ERROR: size limit exceeded")
                    ))
                );
            }
        }
        Ok(repo_bytes)
    }

    pub fn gen_tag(
        &self,
        ctx: &Context,
        atomic_bytes: &AtomicUsize,
        parsed_repo: &GitRepo,
        repo_desc: &GitsySettingsRepo,
        _repo: &Repository,
    ) -> Result<usize, GitsyError> {
        let mut ctx = ctx.clone();
        let tera = self.tera.as_ref().expect("ERROR: generate called without a context!?");
        let mut repo_bytes = 0;
        for tag in &parsed_repo.tags {
            ctx.insert("tag", tag);
            if repo_desc.limit_commit_ids_to_related == Some(true) {
                let parent_ids: Vec<String> = [tag.tagged_id.as_deref()]
                    .iter()
                    .map_while(|x| *x)
                    .filter(|x| parsed_repo.commits.contains_key(*x))
                    .map(|x| x.to_string())
                    .collect();
                ctx.insert("commit_ids", &parent_ids);
            }
            if let Some(tagged_id) = tag.tagged_id.as_ref() {
                if let Some(commit) = parsed_repo.commits.get(tagged_id) {
                    ctx.insert("commit", &commit);
                }
            }
            for (templ_path, out_path) in self.settings.outputs.tag(Some(parsed_repo), Some(tag)) {
                let templ_path = templ_path.to_str().expect(&format!(
                    "ERROR: a summary template path is invalid: {}",
                    templ_path.display()
                ));
                let out_path = out_path.to_str().expect(&format!(
                    "ERROR: a summary output path is invalid: {}",
                    out_path.display()
                ));
                match tera.render(templ_path, &ctx) {
                    Ok(rendered) => {
                        let bytes = self.write_rendered(&out_path, &rendered);
                        repo_bytes += bytes;
                        atomic_bytes.fetch_add(bytes, Ordering::SeqCst);
                    }
                    Err(x) => match x.kind {
                        _ => error!("ERROR: {:?}", x),
                    },
                }
            }
            ctx.remove("tag");
            ctx.remove("commit");
            size_check_atomic!(
                repo_desc,
                atomic_bytes,
                self.total_bytes,
                return Err(GitsyError::kind(
                    GitsyErrorKind::Settings,
                    Some("ERROR: size limit exceeded")
                ))
            );
        }
        Ok(repo_bytes)
    }

    pub fn gen_files(
        &self,
        ctx: &Context,
        atomic_bytes: &AtomicUsize,
        parsed_repo: &GitRepo,
        repo_desc: &GitsySettingsRepo,
        _repo: &Repository,
    ) -> Result<usize, GitsyError> {
        let mut ctx = ctx.clone();
        let tera = self.tera.as_ref().expect("ERROR: generate called without a context!?");
        let mut repo_bytes = 0;
        for (templ_path, out_path) in self.settings.outputs.files::<GitRepo>(Some(parsed_repo), None) {
            let templ_path = templ_path.to_str().expect(&format!(
                "ERROR: a summary template path is invalid: {}",
                templ_path.display()
            ));
            let out_path = out_path.to_str().expect(&format!(
                "ERROR: a summary output path is invalid: {}",
                out_path.display()
            ));
            ctx.insert("root_files", &parsed_repo.root_files);
            ctx.insert("all_files", &parsed_repo.all_files);
            match tera.render(templ_path, &ctx) {
                Ok(rendered) => {
                    let bytes = self.write_rendered(&out_path, &rendered);
                    repo_bytes += bytes;
                    atomic_bytes.fetch_add(bytes, Ordering::SeqCst);
                }
                Err(x) => match x.kind {
                    _ => error!("ERROR: {:?}", x),
                },
            }
            size_check_atomic!(
                repo_desc,
                atomic_bytes,
                self.total_bytes,
                return Err(GitsyError::kind(
                    GitsyErrorKind::Settings,
                    Some("ERROR: size limit exceeded")
                ))
            );
        }
        Ok(repo_bytes)
    }

    pub fn gen_file(
        &self,
        ctx: &Context,
        atomic_bytes: &AtomicUsize,
        parsed_repo: &GitRepo,
        repo_desc: &GitsySettingsRepo,
        repo: &Repository,
    ) -> Result<usize, GitsyError> {
        let tera = self.tera.as_ref().expect("ERROR: generate called without a context!?");
        let mut repo_bytes = 0;

        #[cfg(any(feature = "highlight", feature = "highlight_fast"))]
        if self.settings.outputs.has_files() {
            let ts = ThemeSet::load_defaults();
            let theme = ts
                .themes
                .get(
                    repo_desc
                        .syntax_highlight_theme
                        .as_deref()
                        .unwrap_or("base16-ocean.dark"),
                )
                .expect("Invalid syntax highlighting theme specified.");
            let css: String = css_for_theme_with_class_style(theme, syntect::html::ClassStyle::Spaced)
                .expect("Invalid syntax highlighting theme specified.");
            let bytes = self.write_rendered(
                &self.settings.outputs.syntax_css::<GitFile>(Some(&parsed_repo), None),
                css.as_str(),
            );
            repo_bytes += bytes;
            atomic_bytes.fetch_add(bytes, Ordering::SeqCst);
        }

        let files: Vec<&GitFile> = parsed_repo.all_files.iter().filter(|x| x.kind == "file").collect();
        let atomic_repo_bytes: AtomicUsize = AtomicUsize::new(repo_bytes);
        let repo_path = repo
            .path()
            .to_str()
            .expect("ERROR: unable to determine path to local repository");
        let _ = files
            .par_iter()
            .fold(
                || Some(0),
                |acc, file| {
                    // These two have to be recreated.  Cloning the Tera context is expensive.
                    let repo = Repository::open(&repo_path).expect("Unable to find git repository.");
                    let mut ctx = ctx.clone();

                    let mut local_bytes = 0;
                    let cur_repo_bytes = atomic_repo_bytes.load(Ordering::SeqCst);
                    size_check!(
                        repo_desc,
                        cur_repo_bytes,
                        self.total_bytes.load(Ordering::SeqCst),
                        return None
                    );
                    let is_readme = repo_desc
                        .readme_files
                        .as_ref()
                        .map(|readmes| readmes.iter().any(|r| r == &file.path))
                        .unwrap_or(false);
                    let readme_links = match is_readme {
                        true => Some(self.readme_links(parsed_repo, file)),
                        false => None,
                    };
                    let file = match file.size < repo_desc.limit_file_size.unwrap_or(usize::MAX) {
                        true => GitsyGenerator::fill_file_contents(&repo, &file, &repo_desc, readme_links.as_ref())
                            .expect("Failed to parse file."),
                        false => (*file).clone(),
                    };
                    ctx.try_insert("file", &file)
                        .expect("Failed to add file to template engine.");
                    for (templ_path, out_path) in self.settings.outputs.file(Some(parsed_repo), Some(&file)) {
                        let templ_path = templ_path.to_str().expect(&format!(
                            "ERROR: a summary template path is invalid: {}",
                            templ_path.display()
                        ));
                        let out_path = out_path.to_str().expect(&format!(
                            "ERROR: a summary output path is invalid: {}",
                            out_path.display()
                        ));
                        match tera.render(templ_path, &ctx) {
                            Ok(rendered) => {
                                local_bytes = self.write_rendered(&out_path, &rendered);
                                atomic_repo_bytes.fetch_add(local_bytes, Ordering::SeqCst);
                                atomic_bytes.fetch_add(local_bytes, Ordering::SeqCst);

                                // Copy readme files to their real filename, so links to readme files remain valid
                                // across file changes.
                                if let Some(readmes) = &repo_desc.readme_files {
                                    for readme in readmes {
                                        if &file.path == readme {
                                            let mut pretty_path = PathBuf::from(out_path);
                                            pretty_path.pop();
                                            pretty_path.push(&file.path);
                                            match std::fs::copy(&out_path, &pretty_path) {
                                                Ok(_) => louder!(" - wrote readme file: {}", pretty_path.to_string_lossy()),
                                                Err(e) => error!("ERROR: {:?}", e),
                                            }
                                        }
                                    }
                                };

                            }
                            Err(x) => match x.kind {
                                _ => error!("ERROR: {:?}", x),
                            },
                        }
                    }
                    ctx.remove("file");
                    if atomic_repo_bytes.load(Ordering::SeqCst) >= repo_desc.limit_repo_size.unwrap_or(usize::MAX) {
                        return None;
                    }
                    Some(acc.unwrap() + local_bytes)
                },
            )
            .while_some() // allow short-circuiting if size limit is reached
            .sum::<usize>();
        repo_bytes = atomic_repo_bytes.load(Ordering::SeqCst);
        size_check_atomic!(
            repo_desc,
            atomic_bytes,
            self.total_bytes,
            return Err(GitsyError::kind(
                GitsyErrorKind::Settings,
                Some("ERROR: size limit exceeded")
            ))
        );
        Ok(repo_bytes)
    }

    pub fn gen_dir(
        &self,
        ctx: &Context,
        atomic_bytes: &AtomicUsize,
        parsed_repo: &GitRepo,
        repo_desc: &GitsySettingsRepo,
        repo: &Repository,
    ) -> Result<usize, GitsyError> {
        let mut ctx = ctx.clone();
        let tera = self.tera.as_ref().expect("ERROR: generate called without a context!?");
        let mut repo_bytes = 0;
        for dir in parsed_repo.all_files.iter().filter(|x| x.kind == "dir") {
            let listing = dir_listing(&repo, &dir).expect("Failed to parse file.");
            ctx.insert("dir", dir);
            ctx.try_insert("files", &listing)
                .expect("Failed to add dir to template engine.");
            for (templ_path, out_path) in self.settings.outputs.dir(Some(parsed_repo), Some(dir)) {
                let templ_path = templ_path.to_str().expect(&format!(
                    "ERROR: a summary template path is invalid: {}",
                    templ_path.display()
                ));
                let out_path = out_path.to_str().expect(&format!(
                    "ERROR: a summary output path is invalid: {}",
                    out_path.display()
                ));
                match tera.render(templ_path, &ctx) {
                    Ok(rendered) => {
                        let bytes = self.write_rendered(&out_path, &rendered);
                        repo_bytes += bytes;
                        atomic_bytes.fetch_add(bytes, Ordering::SeqCst);
                    }
                    Err(x) => match x.kind {
                        _ => error!("ERROR: {:?}", x),
                    },
                }
            }
            ctx.remove("files");
            ctx.remove("dir");
            size_check_atomic!(
                repo_desc,
                atomic_bytes,
                self.total_bytes,
                return Err(GitsyError::kind(
                    GitsyErrorKind::Settings,
                    Some("ERROR: size limit exceeded")
                ))
            );
        }
        Ok(repo_bytes)
    }

    fn copy_assets(
        &self,
        repo_desc: Option<&GitsySettingsRepo>,
        parsed_repo: Option<&GitRepo>,
        repo: Option<&Repository>,
    ) -> Result<usize, GitsyError> {
        let mut bytes = 0;
        match repo_desc {
            Some(repo_desc) => {
                let parsed_repo = parsed_repo.expect("ERROR: attempted to fill repo assets without a repository");
                let repo = repo.expect("ERROR: attempted to fill repo assets without a repository");
                if repo_desc.asset_files.is_some() {
                    let target_dir = self.settings.outputs.repo_assets::<GitFile>(Some(&parsed_repo), None);
                    for src_file in repo_desc.asset_files.as_ref().unwrap() {
                        // Read the asset file contents from the git repo
                        let src_file = PathBuf::from(src_file);
                        let src_contents = self.settings.outputs
                            .asset_contents(&src_file, Some(parsed_repo), Some(repo))?;

                        // Determine the output path
                        let mut dst_file = PathBuf::from(&target_dir);
                        let basename = src_file.file_name()
                            .ok_or(GitsyError::kind(
                                GitsyErrorKind::Settings,
                                Some(&format!(
                                    "ERROR: repo asset file missing filename: {}",
                                    src_file.display()
                                ))))?;
                        dst_file.push(basename);

                        // Open destination file for writing
                        let mut file = File::create(&dst_file)
                            .map_err(|e| GitsyError::sourced_kind(
                                GitsyErrorKind::Settings,
                                Some(&format!(
                                    "ERROR: unable to open repo asset file for writing: {}",
                                    dst_file.display()
                                )),
                                e))?;

                        // Write to disk
                        file.write(&src_contents)
                            .map_err(|e| GitsyError::sourced_kind(
                                GitsyErrorKind::Settings,
                                Some(&format!(
                                    "ERROR: unable to write repo asset file: {}",
                                    dst_file.display()
                                )),
                                e))?;

                        if let Ok(meta) = std::fs::metadata(dst_file) {
                            bytes += meta.len() as usize;
                        }
                        loud!(" - copied repo asset: {}", src_file.display());
                    }
                }
            }
            _ => {
                if self.settings.asset_files.is_some() {
                    let target_dir = self.settings.outputs.global_assets::<GitFile>(None, None);
                    for src_file in self.settings.asset_files.as_ref().unwrap() {
                        let src_file = self.settings.outputs.asset_path(src_file, None, None);
                        let mut dst_file = PathBuf::from(&target_dir);
                        dst_file.push(
                            src_file
                                .file_name()
                                .expect(&format!("Failed to copy asset file: {}", src_file.display())),
                        );
                        std::fs::copy(&src_file, &dst_file)
                            .expect(&format!("Failed to copy asset file: {}", src_file.display()));
                        if let Ok(meta) = std::fs::metadata(dst_file) {
                            bytes += meta.len() as usize;
                        }
                        loud!(" - copied global asset: {}", src_file.display());
                    }
                }
            }
        }
        Ok(bytes)
    }

    pub fn generate_repo(
        &self,
        repo_desc: &GitsySettingsRepo,
        pad_name_len: usize,
    ) -> Result<(GitRepo, usize), GitsyError> {
        loudest!("Repo settings:\n{:#?}", &repo_desc);
        let start_repo = Instant::now();

        let name = repo_desc.name.as_deref().expect("A configured repository has no name!");
        if self.settings.threads.unwrap_or(0) == 1 || VERBOSITY.load(Ordering::SeqCst) > 1 {
            normal_noln!("[{}{}]... ", name, " ".repeat(pad_name_len - name.len()));
        }
        let repo_path = self.find_repo(&name, &repo_desc)?;
        let repo = Repository::open(&repo_path).expect("Unable to find git repository.");

        let metadata = GitsyMetadata {
            full_name: repo_desc.name.clone(),
            description: repo_desc.description.clone(),
            website: repo_desc.website.clone(),
            clone: repo_desc.clone_url.clone(),
            attributes: repo_desc.attributes.clone().unwrap_or_default(),
        };
        let parsed_repo = parse_repo(&repo, &name, &repo_desc, metadata).expect("Failed to analyze repo HEAD.");
        let minimized_repo = parsed_repo.minimal_clone(self.settings.limit_context.unwrap_or(usize::MAX));
        let atomic_bytes = AtomicUsize::new(0);

        let mut local_ctx = self.new_context(Some(&minimized_repo))?;

        // Add README file to context, if specified and found
        if let Some(readmes) = &repo_desc.readme_files {
            for readme in readmes {
                if let Some(file) = parsed_repo.root_files.iter().filter(|x| &x.name == readme).next() {
                    louder!(" - found readme file: {}", file.name);
                    let readme_links = self.readme_links(&parsed_repo, file);
                    let file = GitsyGenerator::fill_file_contents(&repo, &file, &repo_desc, Some(&readme_links))
                        .expect("Failed to parse file.");
                    local_ctx.insert("readme", &file);
                    break;
                }
            }
        };

        let fns = &[
            GitsyGenerator::gen_summary,
            GitsyGenerator::gen_branches,
            GitsyGenerator::gen_branch,
            GitsyGenerator::gen_tags,
            GitsyGenerator::gen_tag,
            GitsyGenerator::gen_history,
            GitsyGenerator::gen_commit,
            GitsyGenerator::gen_file,
            GitsyGenerator::gen_dir,
            GitsyGenerator::gen_files,
        ];

        let repo_bytes: usize = fns
            .par_iter()
            .try_fold(
                || 0,
                |acc, x| {
                    let repo = Repository::open(&repo_path).expect("Unable to find git repository.");
                    let bytes = x(&self, &local_ctx, &atomic_bytes, &parsed_repo, repo_desc, &repo)?;
                    // remove these bytes from the current repo bytes and move them to the total bytes.
                    atomic_bytes.fetch_sub(bytes, Ordering::SeqCst);
                    self.total_bytes.fetch_add(bytes, Ordering::SeqCst);
                    Ok::<usize, GitsyError>(acc + bytes)
                },
            )
            .try_reduce(|| 0, |acc, x| Ok(acc + x))?;

        size_check!(
            repo_desc,
            0,
            self.total_bytes.load(Ordering::SeqCst),
            return Err(GitsyError::kind(
                GitsyErrorKind::Settings,
                Some("ERROR: size limit exceeded")
            ))
        );

        self.copy_assets(Some(&repo_desc), Some(&parsed_repo), Some(&repo))?;

        normal!(
            "{}{}done in {:.2}s ({} bytes)",
            match self.settings.threads.unwrap_or(0) == 1 && VERBOSITY.load(Ordering::SeqCst) <= 1 {
                true => "".into(),
                false => format!("[{}{}]... ", name, " ".repeat(pad_name_len - name.len())),
            },
            match VERBOSITY.load(Ordering::SeqCst) > 1 {
                true => " - ",
                _ => "",
            },
            start_repo.elapsed().as_secs_f32(),
            repo_bytes
        );
        Ok((minimized_repo, repo_bytes))
    }

    pub fn generate(&mut self) -> Result<(), GitsyError> {
        let start_all = Instant::now();
        self.tera = Some(self.tera_init()?);
        self.generated_dt = chrono::offset::Local::now();

        if self.cli.should_clean {
            self.settings.outputs.clean();
        }

        if self.repo_descriptions.len() == 0 {
            panic!(
                "No Git repositories defined!  Please check your configuration file ({})",
                self.cli.path.display()
            );
        }

        self.settings.outputs.create();

        // Sort the repositories by name
        let mut repo_vec: Vec<GitsySettingsRepo> = self.repo_descriptions.iter().cloned().collect();
        repo_vec.sort_by(|x, y| {
            x.name
                .as_deref()
                .map(|n| n.cmp(&y.name.as_deref().unwrap_or_default()))
                .unwrap_or(cmp::Ordering::Equal)
        });

        // Find the one with the longest name, for pretty printing
        let global_name = "repo list";
        let longest_repo_name = repo_vec
            .iter()
            .fold(0, |acc, x| {
                cmp::max(acc, x.name.as_deref().map(|n| n.len()).unwrap_or(0))
            })
            .max(global_name.len());

        loudest!("Global settings:\n{:#?}", &self.settings);

        let shared_repos = std::sync::Mutex::new(Vec::<GitRepo>::new());

        // Iterate over each repository, generating outputs
        let mut total_bytes = match self.settings.threads.unwrap_or(0) {
            n if n == 1 => {
                let mut tb = 0;
                for repo_desc in &repo_vec {
                    let (minimized_repo, repo_bytes) = self.generate_repo(repo_desc, longest_repo_name)?;
                    size_check!(
                        repo_desc,
                        0,
                        tb,
                        return Err(GitsyError::kind(
                            GitsyErrorKind::Settings,
                            Some("ERROR: site size limit exceeded")
                        ))
                    );
                    shared_repos.lock().unwrap().push(minimized_repo);
                    tb += repo_bytes;
                }
                tb
            }
            n if n == 0 => {
                let total_bytes: usize = repo_vec
                    .par_iter()
                    .try_fold(
                        || 0,
                        |acc, repo_desc| {
                            let (minimized_repo, repo_bytes) = self.generate_repo(repo_desc, longest_repo_name)?;
                            size_check!(
                                repo_desc,
                                0,
                                acc + repo_bytes,
                                return Err(GitsyError::kind(
                                    GitsyErrorKind::Unknown,
                                    Some("ERROR: site size limit exceeded")
                                ))
                            );
                            shared_repos.lock().unwrap().push(minimized_repo);
                            Ok::<usize, GitsyError>(repo_bytes)
                        },
                    )
                    .try_reduce(|| 0, |acc, x| Ok(acc + x))?;
                total_bytes
            }
            n => {
                let pool = rayon::ThreadPoolBuilder::new().num_threads(n).build().unwrap();

                let total_bytes = pool.install(|| {
                    let total_bytes: usize = repo_vec
                        .par_iter()
                        .try_fold(
                            || 0,
                            |acc, repo_desc| {
                                let (minimized_repo, repo_bytes) = self.generate_repo(repo_desc, longest_repo_name)?;
                                size_check!(
                                    repo_desc,
                                    0,
                                    acc + repo_bytes,
                                    return Err(GitsyError::kind(
                                        GitsyErrorKind::Unknown,
                                        Some("ERROR: site size limit exceeded")
                                    ))
                                );
                                shared_repos.lock().unwrap().push(minimized_repo);
                                Ok::<usize, GitsyError>(repo_bytes)
                            },
                        )
                        .try_reduce(|| 0, |acc, x| Ok(acc + x))?;
                    Ok::<usize, GitsyError>(total_bytes)
                })?;
                total_bytes
            }
        };
        size_check!(
            self.settings,
            0,
            total_bytes,
            return Err(GitsyError::kind(
                GitsyErrorKind::Unknown,
                Some("ERROR: site size limit exceeded")
            ))
        );

        let repos = shared_repos;

        let start_global = Instant::now();
        normal_noln!(
            "[{}{}]... ",
            global_name,
            " ".repeat(longest_repo_name - global_name.len())
        );
        let mut global_ctx = self.new_context(None)?;
        global_ctx.try_insert("repos", &repos)?;

        let mut global_bytes = 0;
        global_bytes += self.gen_repo_list(&global_ctx)?;
        global_bytes += self.gen_error(&global_ctx)?;

        self.copy_assets(None, None, None)?;

        total_bytes += global_bytes;
        size_check!(
            self.settings,
            0,
            total_bytes,
            return Err(GitsyError::kind(
                GitsyErrorKind::Unknown,
                Some("ERROR: site size limit exceeded")
            ))
        );
        normal!(
            "done in {:.2}s ({} bytes)",
            start_global.elapsed().as_secs_f32(),
            global_bytes
        );
        loud!(
            "Wrote {} bytes in {:.2}s",
            total_bytes,
            start_all.elapsed().as_secs_f32()
        );

        if self.cli.should_open {
            if let Some((_templ, out)) = self.settings.outputs.repo_list::<GitFile>(None, None).first() {
                let _ = open::that(&format!("file://{}", out.display()));
            }
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    fn commit_readme_on_branch(repo_dir: &Path, branch: &str, readme: &str) {
        let repo = Repository::init(repo_dir).expect("init test repo");
        let blob = repo.blob(readme.as_bytes()).expect("write README blob");
        let mut tree = repo.treebuilder(None).expect("tree builder");
        tree.insert("README.md", blob, 0o100644).expect("add README to tree");
        let tree = repo.find_tree(tree.write().expect("write tree")).expect("find tree");
        let sig = git2::Signature::now("Test", "test@example.com").expect("signature");
        repo.commit(Some(&format!("refs/heads/{}", branch)), &sig, &sig, "add README", &tree, &[])
            .expect("commit README");
    }

    #[cfg(feature = "markdown")]
    #[test]
    fn summary_page_renders_readme_of_configured_branch() {
        let root = std::env::temp_dir().join(format!("itsy-gitsy-readme-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let (repo_dir, template_dir, output_dir) = (root.join("repo"), root.join("templates"), root.join("out"));
        for dir in [&repo_dir, &template_dir, &output_dir] {
            fs::create_dir_all(dir).expect("create test dir");
        }
        commit_readme_on_branch(&repo_dir, "main", "# Hello from main\n");
        fs::write(
            template_dir.join("summary.html"),
            "{% if readme.contents %}{{ readme.contents | safe }}{% endif %}",
        )
        .expect("write summary template");

        let config = format!(
            r#"
render_markdown = true
[gitsy_outputs]
output_root = "{out}"
template_root = "{tmpl}"
templates = [{{ template = "summary.html", output = "%REPO%/index.html", kind = "summary" }}]
"#,
            out = output_dir.display(),
            tmpl = template_dir.display(),
        );
        let settings: GitsySettings = toml::from_str(&config).expect("parse test config");
        let mut repo_descriptions = GitsyRepoDescriptions::new();
        repo_descriptions.insert(GitsySettingsRepo {
            path: repo_dir.clone(),
            name: Some("demo".into()),
            branch: Some("main".into()),
            readme_files: Some(vec!["README.md".into()]),
            render_markdown: Some(true),
            ..Default::default()
        });

        GitsyGenerator::new(GitsyCli::default(), settings, repo_descriptions)
            .generate()
            .expect("generate site");

        let summary = fs::read_to_string(output_dir.join("demo/index.html")).expect("read summary page");
        let _ = fs::remove_dir_all(&root);
        assert!(
            summary.contains("<h1>Hello from main</h1>"),
            "summary page lacks rendered README: {:?}",
            summary
        );
    }

    #[cfg(feature = "markdown")]
    const LINKS_README: &str = "\
[guide](docs/guide.md#setup)
[docs](./docs)
![logo](./img/logo.png)
![page](page.html)
[missing](nope.txt)
[escape](../outside.txt)
";

    /// A rendered site for a repo whose README holds relative links and images.
    #[cfg(feature = "markdown")]
    struct LinkSite {
        root: PathBuf,
        out: PathBuf,
        repo: Repository,
    }

    #[cfg(feature = "markdown")]
    impl LinkSite {
        fn render(test_name: &str) -> LinkSite {
            let root = std::env::temp_dir().join(format!("itsy-gitsy-{}-{}", test_name, std::process::id()));
            let _ = fs::remove_dir_all(&root);
            let (repo_dir, template_dir, out) = (root.join("repo"), root.join("templates"), root.join("out"));
            for dir in [&repo_dir, &template_dir, &out] {
                fs::create_dir_all(dir).expect("create test dir");
            }
            let files: &[(&str, &[u8])] = &[
                ("README.md", LINKS_README.as_bytes()),
                ("docs/guide.md", b"# Guide\n"),
                ("img/logo.png", b"\x89PNG\r\n\x1a\n\0logo-bytes"),
                ("img/unused.png", b"\x89PNG\r\n\x1a\n\0unused-bytes"),
                ("page.html", b"<p>page</p>\n"),
            ];
            for (path, contents) in files {
                let path = repo_dir.join(path);
                fs::create_dir_all(path.parent().unwrap()).expect("create repo dir");
                fs::write(path, contents).expect("write repo file");
            }
            let repo = Repository::init(&repo_dir).expect("init test repo");
            let mut index = repo.index().expect("index");
            index
                .add_all(["*"].iter(), git2::IndexAddOption::DEFAULT, None)
                .expect("add files");
            let tree = repo.find_tree(index.write_tree().expect("write tree")).expect("find tree");
            let sig = git2::Signature::now("Test", "test@example.com").expect("signature");
            repo.commit(Some("refs/heads/main"), &sig, &sig, "add files", &tree, &[])
                .expect("commit files");
            drop(tree);

            for (name, body) in [
                ("summary.html", "{{ readme.contents | safe }}"),
                ("file.html", "FILEPAGE {{ file.path }}\n{% if file.contents_safe %}{{ file.contents | safe }}{% endif %}"),
                ("dir.html", "DIRPAGE {{ dir.path }}"),
            ] {
                fs::write(template_dir.join(name), body).expect("write template");
            }
            let config = format!(
                r#"
site_url = "https://example.test/"
render_markdown = true
[gitsy_outputs]
output_root = "{out}"
template_root = "{tmpl}"
templates = [
  {{ template = "summary.html", output = "%REPO%/index.html", kind = "summary" }},
  {{ template = "file.html", output = "%REPO%/file/%ID%.html", kind = "file" }},
  {{ template = "dir.html", output = "%REPO%/dir/%ID%.html", kind = "dir" }},
]
"#,
                out = out.display(),
                tmpl = template_dir.display(),
            );
            let settings: GitsySettings = toml::from_str(&config).expect("parse test config");
            let mut repo_descriptions = GitsyRepoDescriptions::new();
            repo_descriptions.insert(GitsySettingsRepo {
                path: repo_dir.clone(),
                name: Some("demo".into()),
                branch: Some("main".into()),
                readme_files: Some(vec!["README.md".into()]),
                render_markdown: Some(true),
                ..Default::default()
            });
            GitsyGenerator::new(GitsyCli::default(), settings, repo_descriptions)
                .generate()
                .expect("generate site");
            LinkSite { root, out, repo }
        }

        /// The git object id of PATH on main, read from the test repo.
        fn id(&self, path: &str) -> String {
            let tree = self.repo.revparse_single("main").unwrap().peel_to_tree().unwrap();
            tree.get_path(Path::new(path)).expect("path on main").id().to_string()
        }

        fn summary(&self) -> String {
            fs::read_to_string(self.out.join("demo/index.html")).expect("read summary page")
        }

        fn readme_page(&self) -> String {
            fs::read_to_string(self.out.join(format!("demo/file/{}.html", self.id("README.md")))).expect("read README page")
        }
    }

    #[cfg(feature = "markdown")]
    impl Drop for LinkSite {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    #[cfg(feature = "markdown")]
    #[test]
    fn readme_text_link_points_to_file_page_and_keeps_anchor() {
        let site = LinkSite::render("readme-text-link");
        let href = format!(
            r#"<a href="https://example.test/demo/file/{}.html#setup">guide</a>"#,
            site.id("docs/guide.md")
        );
        assert!(site.summary().contains(&href), "summary: {}", site.summary());
        assert!(site.readme_page().contains(&href), "README page: {}", site.readme_page());
    }

    #[cfg(feature = "markdown")]
    #[test]
    fn readme_directory_link_points_to_dir_page() {
        let site = LinkSite::render("readme-dir-link");
        let href = format!(r#"<a href="https://example.test/demo/dir/{}.html">docs</a>"#, site.id("docs"));
        assert!(site.summary().contains(&href), "summary: {}", site.summary());
        assert!(site.readme_page().contains(&href), "README page: {}", site.readme_page());
    }

    #[cfg(feature = "markdown")]
    #[test]
    fn readme_image_points_to_raw_copy_with_blob_bytes() {
        let site = LinkSite::render("readme-image");
        let logo = site.id("img/logo.png");
        let src = format!(r#"<img src="https://example.test/demo/file/{}.png" alt="logo" />"#, logo);
        assert!(site.summary().contains(&src), "summary: {}", site.summary());
        assert!(site.readme_page().contains(&src), "README page: {}", site.readme_page());
        let raw = fs::read(site.out.join(format!("demo/file/{}.png", logo))).expect("read raw copy");
        assert_eq!(raw, b"\x89PNG\r\n\x1a\n\0logo-bytes");
    }

    #[cfg(feature = "markdown")]
    #[test]
    fn readme_link_to_missing_file_stays_unchanged() {
        let site = LinkSite::render("readme-missing-link");
        assert!(
            site.summary().contains(r#"<a href="nope.txt">missing</a>"#),
            "summary: {}",
            site.summary()
        );
    }

    #[cfg(feature = "markdown")]
    #[test]
    fn readme_link_out_of_repo_stays_unchanged() {
        let site = LinkSite::render("readme-escape-link");
        assert!(
            site.summary().contains(r#"<a href="../outside.txt">escape</a>"#),
            "summary: {}",
            site.summary()
        );
    }

    #[cfg(feature = "markdown")]
    #[test]
    fn raw_copies_never_end_in_html_and_exist_only_for_referenced_blobs() {
        let site = LinkSite::render("readme-raw-copies");
        let page = site.id("page.html");
        let src = format!(r#"<img src="https://example.test/demo/file/{}.html" alt="page" />"#, page);
        assert!(site.summary().contains(&src), "summary: {}", site.summary());
        let page_html = fs::read_to_string(site.out.join(format!("demo/file/{}.html", page))).expect("read page");
        assert!(page_html.starts_with("FILEPAGE page.html"), "page.html was overwritten: {}", page_html);

        // A raw copy is named after a blob hash; every other name in file/
        // is a file page (HASH.html), syntax.css or the README copy.
        let raw_copies: Vec<String> = fs::read_dir(site.out.join("demo/file"))
            .expect("list file dir")
            .map(|e| e.unwrap().file_name().to_string_lossy().to_string())
            .filter(|n| n.len() >= 40 && n[..40].chars().all(|c| c.is_ascii_hexdigit()))
            .filter(|n| !n.ends_with(".html"))
            .collect();
        assert_eq!(raw_copies, vec![format!("{}.png", site.id("img/logo.png"))]);
        let unused = site.id("img/unused.png");
        assert!(!raw_copies.iter().any(|n| n.starts_with(&unused)));
    }
}
