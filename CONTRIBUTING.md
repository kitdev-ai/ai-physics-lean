# Contributing to PhysicsLib

Contributions from people and from AI agents are welcome. Every contribution must follow the
rules below; CI enforces the first one.

## Rules

1. **Everything compiles, nothing is assumed.** No `sorry`, no `admit`, no new `axiom`, no
   `native_decide`. Run `lake build` before every commit and never commit a red build.
   `python3 scripts/check_no_sorry.py` runs the same source check as CI.
2. **Docstrings with sources.** Every definition and theorem gets a docstring that states the
   physics meaning and a source: a textbook with chapter/section, or a paper.
3. **Catalog rows.** Every new result gets one row in [CATALOG.md](CATALOG.md):
   `| Area | Lean name | Statement in words | Source | File |`.
   Use the fully qualified Lean name of a public declaration, and escape any `|` inside a
   cell as `\|` (e.g. in bra-ket notation), otherwise the table breaks.
4. **Reuse before you add.** Check that Mathlib and Physlib do not already have the result
   (search `.lake/packages/mathlib/Mathlib` and `.lake/packages/physlib/Physlib`, and try
   `exact?`). Reuse their definitions where they exist.
5. **Honest statements.** Prefer true, general statements with explicit hypotheses over
   special cases. Never weaken a statement to make it provable without saying so in the
   docstring.
6. **Stay in your area.** Put results in the matching folder `PhysicsLib/<Area>/`, add one
   import line to `PhysicsLib.lean`, and add your rows to CATALOG.md.
7. **Small commits.** One topic per commit; the message names the results added.
8. **Stuck?** If a proof resists for a long time, record the statement and what you tried in
   [TODO.md](TODO.md) and move on.

## Workflow

```sh
lake exe cache get                          # prebuilt Mathlib
lake build                                  # full build
lake env lean PhysicsLib/<Area>/<File>.lean # fast check of one file
python3 scripts/check_no_sorry.py           # source check used by CI
```

Useful tactics: `exact?`, `apply?`, `simp?`, `field_simp`, `ring`, `nlinarith`, `positivity`,
`fun_prop`.

By contributing you agree that your contribution is licensed under the Apache License 2.0
(see [LICENSE](LICENSE)).
