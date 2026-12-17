# Release notes: preparing PhysicsLib for a public GitHub repository

This file is for the repository owner. It records what was changed to make the
repository publishable, and what still needs a decision. It can be deleted after publishing.

## Proposed repository

- **Name:** `physicslib-lean` (alternative: `PhysicsLib`; the Lean package and namespace stay
  `PhysicsLib`). A `-lean` suffix avoids confusion with the official `physlib`.
- **Description:** "Kernel-checked undergraduate physics in Lean 4 (mechanics,
  electromagnetism, quantum mechanics), written by AI agents, built on Mathlib and Physlib."
- **Topics:** `lean4`, `mathlib`, `physlib`, `formal-verification`, `theorem-proving`,
  `physics`, `classical-mechanics`, `electromagnetism`, `quantum-mechanics`, `ai-generated`.

## What changed

| File | Change |
|---|---|
| `lakefile.toml` | Physlib is now a git dependency, `https://github.com/leanprover-community/physlib` at `3a61c790632fbb863b1a9a0f42cb9ff83a46af4f` (the commit the library was developed against), instead of a local path. `lean-toolchain` unchanged (`v4.36.0`). |
| `lake-manifest.json` | Physlib entry changed from `path` (with an absolute local directory) to the matching `git` entry. Other entries unchanged. |
| `scripts/link-physlib-packages.sh` | No longer has a hard-coded local path; needs `PHYSLIB=/path/to/physlib`, warns if that checkout is not at the pinned commit, also links Physlib itself. Optional speed-up only, documented in README. |
| `AGENTS.md`, `CLAUDE.md` | **Removed.** They contained local agent instructions with machine paths. The public rules are in `CONTRIBUTING.md`. |
| `CONTRIBUTING.md` | New: no `sorry`, docstrings with sources, catalog rows, reuse Mathlib/Physlib, honest statements. |
| `README.md` | New: what it is, AI-authorship statement, area counts, representative Lean names, assumptions, status/novelty, build instructions, versions, citation. |
| `LICENSE` | New: Apache-2.0, "Copyright (c) 2026 The authors". |
| `NOTICE` | New: licence of build-time dependencies. |
| `CITATION.cff` | New: citation metadata, author "The PhysicsLib authors". |
| `.github/workflows/build.yml` | New: `leanprover/lean-action@v1.6.1` (installs toolchain, `lake exe cache get`), then `lake build` failing on any "declaration uses 'sorry'" warning; separate job runs `scripts/check_no_sorry.py`. |
| `scripts/check_no_sorry.py` | New: fails on `sorry`/`admit` outside comments and strings, and on new `axiom` declarations. |

No Lean source, `CATALOG.md` or `TODO.md` was changed, so this merges cleanly with ongoing work.

## Verification done

- With the git dependency in place (Physlib satisfied by a local checkout at the same commit,
  no download), `lake env true` resolves and `lake build` succeeds.
- `#print axioms` on all 110 public names in CATALOG.md: each depends only on `propext`,
  `Classical.choice`, `Quot.sound`. (One catalog row, `cos_half_isq_mul`, is a `private`
  lemma and cannot be named from outside its file.)
- `scripts/check_no_sorry.py` passes on `PhysicsLib/`, and was checked to catch `sorry`
  in a proof and `axiom` declarations while ignoring comments, docstrings and strings.
- CI itself has not run (no remote yet). The first CI run will compile Physlib from source,
  which takes a while.

## Licence findings

- The repository contains no third-party files: all `.lean` files were written for this
  project; no file carries a foreign copyright header.
- Dependencies (not redistributed): Physlib, Mathlib, Batteries, Aesop, Qq, ProofWidgets4,
  Plausible, LeanSearchClient, import-graph are Apache-2.0; lean4-cli is MIT. All compatible
  with Apache-2.0; listed in `NOTICE`.

## Privacy scan

Searched for tokens, API keys, passwords, secrets, e-mail addresses, home paths, local user
and host names. Hits in the working tree were the local paths in `AGENTS.md`, `CLAUDE.md`,
`lakefile.toml`, `lake-manifest.json` and the link script; all removed. Nothing else found.

## Open questions for the owner

1. **Git history contains author e-mail addresses and names.** Existing commits are authored
   with a personal name and an e-mail address on a private domain, and earlier
   commits contain the removed files with local paths. Pushing this history publishes them.
   Options: (a) publish a fresh single-commit history (e.g. `git checkout --orphan release`
   from the final tree), or (b) rewrite authors with `git filter-repo --mailmap`. This was not
   done here because other agents are still committing to `main`.
2. **Agent instructions.** Agents still working on `main` relied on `CLAUDE.md`/`AGENTS.md`
   (setup paths). After merging this branch, keep a local untracked copy for them (e.g. in
   `.git/info/exclude`d files or user-level agent config) rather than re-adding it to the repo.
3. **`TODO.md`** mentions internal agent nicknames ("hermit worker") and is a working
   document. It is harmless, but you may want to tidy or drop it before publishing.
4. **Repository URL.** README and `CITATION.cff` have no repository URL yet; add it once the
   repository exists.
5. **CI action pin.** The workflow pins `leanprover/lean-action@v1.6.1` by tag (Physlib pins
   the same release by commit SHA `f061402b…`); switch to the SHA if you prefer.
6. **Name/description:** confirm the proposed name and whether "AI-generated" should be in the
   description and topics (recommended for transparency).
