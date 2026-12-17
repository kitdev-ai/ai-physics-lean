# Open targets (statements tried but not yet proved)

## ClassicalMechanics (area owner: hermit worker)

Status: 30 theorems committed across the five area files; `lake build` green.
Everything below is deliberately left for future work (with notes on what was tried).

### Lagrangian / Hamiltonian mechanics
- **Euler–Lagrange equation for general Lagrangians, Noether's theorem, Hamilton's
  equations.** The task area mentions Lagrangian mechanics, but a faithful formalisation
  needs the first-variation / variational-principle machinery. Physlib already develops
  this (`Physlib.ClassicalMechanics.EulerLagrange`, `Physlib/ClassicalMechanics/Lagrangian/*`,
  `Physlib/ClassicalMechanics/HamiltonianMechanics/*`), so the right move is to build on
  Physlib's `EulerLagrange` infrastructure rather than re-derive it here. A cheap first
  step would be: for `L(x, v) = ½ m v² − ½ m ω² x²` on `ℝ × ℝ → ℝ`, show the Euler–Lagrange
  expression `d/dt (∂L/∂v) − ∂L/∂x` equals `m (x'' + ω² x)` (so it vanishes exactly for
  harmonic-oscillator solutions). Partial derivatives via `fderiv`/`HasFDerivAt` on product
  spaces were not attempted yet.

### Kepler / central forces
- **Kepler's second law (equal areas in equal times).** Needs an integral of the swept area
  (`∫ ½ ‖x × x'‖ dt` or a `Real`-valued areal velocity); angular-momentum conservation
  (committed, 2D and 3D) is the core input.
- **Kepler's first law / orbit equation (conic sections).** Requires solving the radial ODE
  for `r(θ)` (Binet equation); substantial ODE-existence work, not attempted.
- **Inverse-square specialisation.** `angularMomentum_conservation_central_force(_3d)` take a
  general radial density `f(t)`; a version with `f t = −k / ‖x t‖^2` (gravity) was not
  written (the `‖x‖ ≠ 0` side condition and `rpow` handling make it fiddly).

### Two-body reduction
- **Reduction to the relative coordinate (reduced mass μ).** The center of mass uniform
  motion is committed (`center_of_mass_uniform_motion`); the complementary statement that the
  relative coordinate `x₁ − x₂` obeys a one-body equation with mass `μ = m₁m₂/(m₁+m₂)` was
  not written (straightforward corollary of the committed two-body momentum theorem, but
  needs the force to depend only on the relative coordinate).

### Notes / API gotchas found (useful for the next worker)
- `HasDerivAt.inner` (Mathlib `Analysis/InnerProductSpace/Calculus.lean`) takes the scalar
  field as an *explicit* first argument: `HasDerivAt.inner ℝ hf hg`.
- `HasFDerivAt.comp_hasDerivAt` takes the point explicitly:
  `HasFDerivAt.comp_hasDerivAt t hl hf`.
- `ContinuousLinearMap.hasDerivAt_of_bilinear` applied to `crossProduct.toContinuousLinearMap`
  fails: the codomain of `crossProduct` is a plain `LinearMap` type with no
  `TopologicalSpace` instance. Workaround used in `AngularMomentum.lean`: prove the 3D
  conservation law componentwise and reduce each component to the 2D theorem
  (`angularMomentum_conservation_central_force`), with `ContinuousLinearMap.proj` +
  `HasFDerivAt.comp_hasDerivAt` for component extraction.
- `is_const_of_deriv_eq_zero` (Mathlib `Analysis/Calculus/MeanValue.lean`) turns
  `deriv f = 0` everywhere into global constancy; used for all conservation laws here.
- For `ℝⁿ` results, `EuclideanSpace ℝ (Fin n)` + `open scoped InnerProductSpace` gives the
  `⟪·,·⟫_ℝ` notation; `∇` comes from `open scoped Gradient`
  (`Mathlib/Analysis/Calculus/Gradient/Basic.lean`).
## QuantumMechanics

### 1. Matrix exponential of the spin-rotation generator (`SpinRotations.lean`)

Goal: `NormedSpace.exp ((-(θ : ℂ) / 2) • (Complex.I • pauliZ)) = spinRotZ θ`
(i.e. `R_z(θ) = exp(-i θ σ_z / 2)`), and more generally
`exp(-i θ (n̂·σ)/2) = cos(θ/2) I - i sin(θ/2) (n̂·σ)` for a unit axis `n̂`.

What was tried / what blocks it:

- `Matrix.exp_diagonal` (Analysis/Normed/Algebra/MatrixExponential.lean) applies with only
  weak typeclasses (`[Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] [T2Space 𝔸]
  [Algebra ℚ 𝔸]`) and rewrites `exp (diagonal v) = diagonal (exp v)`. The generator
  `-i(θ/2) σ_z` is provably `diagonal ![-(θ:ℂ)/2 * I, (θ:ℂ)/2 * I]` entrywise.
- Blocker 1: the inner `NormedSpace.exp` then acts on `Fin 2 → ℂ` pointwise, but there is
  no lemma pushing the application inside (`NormedSpace.exp v i = NormedSpace.exp (v i)`
  is not definitional, and no `exp_pi`/`exp_apply` lemma exists in Mathlib v4.36.0).
- Blocker 2: `NormedSpace.exp` on `Matrix (Fin 2) (Fin 2) ℂ` itself needs
  `NormedRing (Matrix n n ℂ)`, which Mathlib does not provide canonically (several norms
  exist; the MatrixExponential file says to choose one with `attribute [local instance]`).
  Route if attempted: `attribute [local instance] Matrix.linftyOpNormedAddCommGroup` (or
  the Frobenius norm), check `NormedRing`/`NormedAlgebra ℚ`/`CompleteSpace` instances, then
  use `NormedSpace.exp_mem_unitary_of_mem_skewAdjoint` (the generator is skew-adjoint for
  Hermitian `H`: `-iH` has `(-iH)ᴴ = -(-iH)`) to get unitarity of `exp(-iH)` for free —
  this would give Schrödinger evolution `ρ(t) = exp(-iHt) ρ exp(iHt)` as a corollary of
  `unitaryConj_*` in TimeEvolution.lean.
- For the scalar step: `Complex.exp_eq_exp_ℂ : Complex.exp = NormedSpace.exp` bridges the
  two exponentials on `ℂ`, and `Complex.exp_eq_exp_re_mul_sin_add_cos` gives
  `exp (↑r * I) = ↑(Real.cos r) + ↑(Real.sin r) * I`.

### 2. Unitarity of `spinRotZ` (`SpinRotations.lean`)

Goal: `spinRotZ θ ∈ Matrix.unitaryGroup (Fin 2) ℂ`, i.e.
`spinRotZ θ * star (spinRotZ θ) = 1`.

Statement reduced entrywise to `(↑c - I↑s) * (↑c + I↑s) = 1` for `c = Real.cos (θ/2)`,
`s = Real.sin (θ/2)` — this is `cos_half_isq_mul` (proved) — plus
`star (↑c ± I↑s) = ↑c ∓ I↑s`.

What was tried: the route via `spinRotZ_eq_diag`, `star (diagonal v) = diagonal (star v)`
and `Matrix.diagonal_mul_diagonal'` works structurally, but `simp` rewrites
`↑(Real.cos x)` to `Complex.cos (↑x)` (a norm_cast-style lemma) and then gets stuck on
`starRingEnd ℂ (Complex.cos (↑θ/2))`. Fix candidates: prove the scalar star identities by
`Complex.ext` + `simp [Complex.ext_iff]` with explicit `Complex.ofReal_re/im` and
`Real.cos/im` lemmas (no high-level `simp`), or `set c := Real.cos (θ/2)`/`set s :=
Real.sin (θ/2)` to keep the casts abstract during simplification, or
`norm_cast`-free `linear_combination`.

### 3. Group law `spinRotZ θ₁ * spinRotZ θ₂ = spinRotZ (θ₁ + θ₂)`

Route via the diagonal form and `Matrix.diagonal_mul_diagonal'`, reducing to
`(c₁ - I s₁)(c₂ - I s₂) = c₁₂ - I s₁₂` with `cos_add`/`sin_add`
(`Complex.ext_iff` + re/im + `ring`). Alternatively via
`Matrix.exp_add_of_commute` once item 1 is unblocked (generators are scalar multiples of
`σ_z`, hence commute).

### 4. Bloch-vector parametrisation of qubit states (`Bloch.lean`, not started)

Goal: `bloch r = (1/2)(I + ∑ᵢ rᵢ σᵢ)` for `r : Fin 3 → ℝ`; Hermitian, trace one; PSD iff
`∑ᵢ rᵢ² ≤ 1`; purity `(1 + ∑ᵢ rᵢ²)/2`; every qubit density matrix is `bloch r` with
`rᵢ = tr(ρ σᵢ)` (N&C Exercise 2.72).

Useful facts already in the library: `pauliMat_sq`, `pauliMat_anticomm`, and the identity
`(∑ᵢ rᵢ σᵢ)² = (∑ᵢ rᵢ²) I`, provable by expanding the double sum and cancelling the
off-diagonal pairs via antisymmetry of `rᵢ rⱼ (σᵢσⱼ - δᵢⱼ)` under `i ↔ j`
(`Finset.sum_comm` + `Finset.sum_eq_zero` style). The PSD-iff direction needs the
eigenvalues of `bloch r`, `(1 ± √(∑ rᵢ²))/2`; via `Matrix.charpoly_fin_two`
(`M.charpoly = X² - C (tr M) X + C (det M)`) plus `det (bloch r) = (1 - ∑ rᵢ²)/4`, or via
the 2×2 positive-semidefinite criterion (diagonal entries ≥ 0 and `det ≥ 0`, which Mathlib
gives as `Matrix.PosSemidef.diag_nonneg` and `Matrix.PosSemidef.det_nonneg`).

### 5. Uncertainty-style inequality for 2×2 states (N&C Exercise 2.71 territory)

Goal A: for a qubit density matrix `ρ`,
`(tr(ρ σₓ))² + (tr(ρ σᵧ))² + (tr(ρ σ_z))² ≤ 1` (the Bloch vector lies in the unit ball).
Planned proof: entrywise, `tr(ρ σₓ) = ρ 0 1 + ρ 1 0 = 2 Re(ρ 0 1)`,
`tr(ρ σᵧ) = I(ρ 0 1 - ρ 1 0) = -2 Im(ρ 0 1)`, `tr(ρ σ_z) = ρ 0 0 - ρ 1 1 = 2 Re(ρ 0 0) - 1`
(using Hermiticity `ρ 1 0 = star (ρ 0 1)` and `Matrix.det_fin_two`); the sum of squares
equals `4 * Complex.normSq (ρ 0 1) + (2 Re(ρ 0 0) - 1)²`, and
`0 ≤ ρ.det` (`Matrix.PosSemidef.det_nonneg`) gives
`Complex.normSq (ρ 0 1) ≤ Re(ρ 0 0) (1 - Re(ρ 0 0))`, so `nlinarith` finishes.
Care needed: `≤` on `ℂ` is the `ComplexOrder` partial order (`RCLike.le_iff_re_im`); it is
cleaner to state the bound over `ℝ` via `Complex.normSq` and real parts.

Goal B (Robertson form for Paulis): `(1 - (tr ρ σₓ)²) (1 - (tr ρ σᵧ)²) ≥ (tr ρ σ_z)²`,
an algebraic corollary of Goal A (`nlinarith` with square non-negativity hints).

### 6. Purity equals one iff the state is pure

`purity ρ = 1 ↔ ∃ ψ, ‖ψ‖ = 1 ∧ ρ = ketBra ψ` for density matrices `ρ` (the hard direction
needs the spectral decomposition and eigenvalue analysis; N&C Exercise 2.71). The easy
direction (`purity (ketBra ψ) = 1`) is proved.

### 7. Expectation values: variance and Robertson uncertainty in general

Variance `Var_ρ(A) = tr(ρA²) - tr(ρA)²` and the full Robertson inequality
`Var(A) Var(B) ≥ |(1/2i) tr(ρ[A,B])|²` via Cauchy–Schwarz in `EuclideanSpace`; not
attempted (heavy).
## Poynting vector of a plane wave (`PhysicsLib/Electromagnetism/EnergyPoynting.lean`)

Definitions `poynting` (S = (E × B)/μ₀) and `planeWaveB` (B = cos(phase) • ((1/ω) k0 × E0))
are in place, along with `norm_crossProduct_sq` (Lagrange's identity) and the energy-density
results. Two theorems remain:

1. **Direction**: for a transverse plane wave (`inner ℝ k0 E0 = 0`),
   `(poynting 𝓕 (planeWaveE E0 k0 ω t x) (planeWaveB E0 k0 ω t x)).ofLp
   = (cos(phase)² * ‖E0‖² / (μ₀ * ω)) • (basis.repr k0).ofLp`.
   Proof plan: bilinearity of `crossProduct` on the two `cos` factors, then BAC-CAB
   (`Matrix.cross_cross_eq_smul_sub_smul'`): `E0 × (k0 × E0) = ‖E0‖² k0 - ⟪k0,E0⟫ E0 = ‖E0‖² k0`,
   with `dotProduct (basis.repr E0) (basis.repr E0) = ‖E0‖²` and
   `dotProduct (basis.repr k0) (basis.repr E0) = inner ℝ k0 E0 = 0` via `Space.inner_eq_sum`.

2. **Magnitude** (`S = c·u` along `k`): with `ω = c‖k0‖`, `k0 ≠ 0`,
   `‖poynting 𝓕 (planeWaveE E0 k0 ω t x) (planeWaveB E0 k0 ω t x)‖
   = c * energyDensity 𝓕 (planeWaveE E0 k0 ω t x) (planeWaveB E0 k0 ω t x)`.
   Follows from (1) plus `norm_crossProduct_sq` for `‖(1/ω) k0 × E0‖ = ‖k0‖‖E0‖/ω`.

What blocked the first attempt: the `WithLp`/`EuclideanSpace` ↔ `Fin 3 → ℝ` coercions.
`crossProduct` lives on `Fin 3 → R`, so `crossProduct E B` inserts `WithLp.ofLp`; the
bilinearity step `crossProduct (a • v) (b • w) = (a*b) • crossProduct v w` needs
`LinearMap.map_smul` plus the *LinearMap* smul-application lemma (not `Pi.smul_apply`,
which does not fire on bundled linear maps). Also the final scalar identity involves
`1/ω`, so `ring` alone fails — split on `ω = 0` (both sides are `0` by Lean's division
convention) and use `field_simp` otherwise. A componentwise route (`ext i; fin_cases i;
simp [cross_apply, Pi.smul_apply]; ring`) avoids the bundled-map issue entirely.

## LC circuit general solution (`PhysicsLib/Electromagnetism/Circuits.lean`)

The mode solutions `cos(ωt)`, `sin(ωt)` of `Q″ + ω²Q = 0` are proved
(`lc_cos_satisfies`, `lc_sin_satisfies`). Still open: the **general solution /
uniqueness** — any differentiable `Q` with `Q″ = -ω²Q` equals
`Q(0)cos(ωt) + (Q'(0)/ω)sin(ωt)`. Proof plan: the energy `E(t) = Q'(t)² + ω²Q(t)²`
has `E' = 2Q'(Q'' + ω²Q) = 0`, hence is constant (`is_const_of_deriv_eq_zero` applied
to `E`); applying it to the difference of two solutions with the same initial data
shows the difference has zero energy, hence vanishes. Needs `Differentiable`/`ContDiff`
hypotheses on `Q` and `ω ≠ 0`.

## Electromagnetic duality rotation

Vacuum duality `(E, B) ↦ (E cos a + cB sin a, B cos a − (E/c) sin a)` preserves the
energy density `u = ε₀‖E‖²/2 + ‖B‖²/(2μ₀)` when `c² = 1/(ε₀μ₀)` (the cross terms
cancel since `ε₀c = 1/(cμ₀)`). Proof plan: expand both squared norms with
`norm_add_sq_real`/`norm_sub_sq_real` and inner-product bilinearity
(`real_inner_add_add`, `real_inner_smul_left/right`, `real_inner_comm`), then collapse
with `Real.cos_sq_add_sin_sq` and `c² = 1/(ε₀μ₀)`; the final scalar identity has
`1/c`, so split on `c = 0` (excluded by `c² = 1/(ε₀μ₀)`) and use `field_simp`.
