# PhysicsLib

A small Lean 4 library of machine-checked results from undergraduate physics
(classical mechanics, electromagnetism, quantum mechanics), built on
[Mathlib](https://github.com/leanprover-community/mathlib4) and
[Physlib](https://github.com/leanprover-community/physlib).

> **How this was made.** The definitions, statements and proofs in this repository were
> written by AI coding agents. Every proof is checked by the Lean kernel when the project
> builds. The kernel guarantees that each proof proves the Lean statement as written; it does
> **not** guarantee that the Lean statement is the physics claim you expect. Read the
> statements (and their docstrings) before relying on them, and please report anything that is
> mis-stated, too weak, or vacuous.

## Contents

The full list of results, one row per result with its Lean name, a plain-language statement,
a textbook source and the file, is in **[CATALOG.md](CATALOG.md)**.

| Area | Catalog rows | Folder |
|---|---:|---|
| Basics | 1 | `PhysicsLib/Basic.lean` |
| Classical mechanics | 30 | `PhysicsLib/ClassicalMechanics/` |
| Electromagnetism | 30 | `PhysicsLib/Electromagnetism/` |
| Quantum mechanics | 50 | `PhysicsLib/QuantumMechanics/` |
| **Total** | **111** | |

Of the 111 catalog rows, 7 are definitions (`coulombConstant`, `coulombField`, `planeWaveE`,
`planeWaveB`, `energyDensity`, `poynting`, `lorentzForce`); the rest are theorems.
Counts are taken from CATALOG.md at the time of writing and will change as results are added.

Some representative statements (all in namespace `PhysicsLib`):

- **Classical mechanics**:
  `ClassicalMechanics.elasticCollision_formulas_unique` (momentum and energy conservation in a
  non-trivial 1D collision force the standard final-velocity formulas);
  `ClassicalMechanics.work_energy_theorem_integral` (∫⟨F, v⟩ dt = ΔKE under m a = F in ℝⁿ);
  `ClassicalMechanics.energy_conservation` (m a = −∇V implies ½m‖v‖² + V(x) is constant);
  `ClassicalMechanics.angularMomentum_conservation_central_force_3d`;
  `ClassicalMechanics.harmonic_oscillator_ode`, `…_energy_conserved`; projectile apex and range.
- **Electromagnetism** (SI units, on Physlib's `FreeSpace` and `Space d`):
  `coulombField_div_eq_zero` and `coulombField_curl_eq_zero` (the Coulomb field is divergence-
  and curl-free away from the charge); `planeWaveE_wave_eq` (a plane wave solves
  ∂ₜ²E = c²ΔE when ω = c‖k‖); `energyDensity_equipartition`; `norm_crossProduct_sq`
  (Lagrange's identity); `lorentzForce_dot_velocity` (the magnetic force does no work);
  `rc_discharge_unique` (uniqueness of RC discharge).
- **Quantum mechanics** (finite-dimensional, matrices over ℂ):
  Pauli-matrix algebra (`pauliMat_anticomm`, `pauliX_commutator_pauliY`, …); pure-state
  density matrices (`isDensityMatrix_ketBra`, `purity_le_one`, `purity_eq_sum_eigenvalues_sq`);
  expectation values (`expectationDM_isReal`); unitary evolution
  (`unitaryConj_isDensityMatrix`, `unitaryConj_purity`); spin-½ z-rotations
  (`spinRotZ_eq_diag`).

## Assumptions and trust

- **Axioms.** No `sorry`, `admit`, `native_decide` or new `axiom` is used. Checking every
  catalogued public name with `#print axioms` shows that each depends only on Lean's standard
  axioms `propext`, `Classical.choice` and `Quot.sound`. CI rejects `sorry`/`admit`/`axiom` in
  the source (`scripts/check_no_sorry.py`) and any "declaration uses 'sorry'" build warning.
- **Hypotheses are explicit.** Physical assumptions (positive mass, non-zero distance,
  differentiability, transversality `⟪k, E₀⟫ = 0`, dispersion relation `ω = c‖k‖`, …) appear as
  hypotheses of each theorem. Several results are deliberately special cases (e.g. a specific
  closed-form solution satisfies an ODE, rather than a general existence/uniqueness theorem);
  the project rules require the docstring to say so where a statement is narrower than the
  textbook claim, but this has not been independently reviewed for every result.
- **Modelling choices.** Results are about the mathematical model given in the Lean
  definitions, e.g. point particles, 1D or ℝⁿ kinematics, finite-dimensional Hilbert spaces.
  Nothing here is a statement about experiments.
- **Trusted base.** Lean 4 kernel, Mathlib and Physlib at the pinned versions below.

## Status and novelty

This is an early, small collection of **standard textbook results**; none of it is new
physics, and it is not a substitute for Mathlib or Physlib. Physlib in particular already
formalises much more (Lagrangian/Hamiltonian mechanics, Maxwell's equations, quantum
harmonic oscillator, hydrogen atom, …), and this project builds on its definitions where it
can. Agents were instructed to check Mathlib and Physlib before adding a result, but that check
was done by text search and is not exhaustive, so some results may duplicate existing lemmas
under other names. The value of the repository is as a catalogued, kernel-checked set of
worked examples, and as a data point on what current AI coding agents can formalise.

Open targets (statements attempted but not yet proved, with notes on what was tried) are in
[TODO.md](TODO.md).

## Building

Versions: Lean `v4.36.0` (see `lean-toolchain`), Mathlib `v4.36.0`, Physlib at commit
`3a61c790632fbb863b1a9a0f42cb9ff83a46af4f` (see `lakefile.toml` / `lake-manifest.json`).

1. Install [elan](https://github.com/leanprover/elan) (the Lean toolchain manager).
2. Build:

   ```sh
   git clone <this repository> PhysicsLib && cd PhysicsLib
   lake exe cache get   # download prebuilt Mathlib oleans
   lake build           # compiles Physlib and PhysicsLib
   ```

   Physlib is compiled from source on the first build, which takes a while.

**Optional local speed-up.** If you already have a built Physlib checkout at the pinned
commit, you can reuse it (and its Mathlib) instead of downloading and building again:

```sh
PHYSLIB=/path/to/physlib bash scripts/link-physlib-packages.sh
lake build
```

To check a single file: `lake env lean PhysicsLib/<Area>/<File>.lean`.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). In short: no `sorry`, a docstring with the physics
meaning and a source for every declaration, and a row in CATALOG.md for every result.

## Licence

Apache License 2.0, the same as Mathlib and Physlib; see [LICENSE](LICENSE) and
[NOTICE](NOTICE).

## Citation

If you use this library, please cite it as

```bibtex
@software{physicslib,
  title  = {PhysicsLib: machine-checked undergraduate physics in Lean 4},
  author = {{The PhysicsLib authors}},
  year   = {2026},
  note   = {Lean 4 library built on Mathlib and Physlib; results written by AI coding agents and checked by the Lean kernel}
}
```

and please also cite [Mathlib](https://github.com/leanprover-community/mathlib4) and
[Physlib](https://github.com/leanprover-community/physlib), on which this work depends.
See also [CITATION.cff](CITATION.cff).
