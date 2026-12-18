# Open targets (statements tried but not yet proved)

## ClassicalMechanics (area owner: hermit worker)

Status: 127 theorems committed across the twelve area files; `lake build` green.
Round 1 (30 results): elastic collisions, harmonic oscillator, projectile motion,
Newtonian mechanics in ℝⁿ (work-energy differential + integral forms, energy conservation
for `F = -∇V`, two-body momentum, uniform center-of-mass motion), angular momentum
(2D and 3D central forces).
Round 2 (24 results): rigid-body basics (moment of inertia, parallel-axis theorem),
two-body reduction (reduced mass), Kepler (second law, circular inverse-square orbits,
third law), and Lagrangian/Euler–Lagrange via Physlib (EL operator of the harmonic
Lagrangian, EL equation ⟺ equation of motion, energy conservation, sinusoid satisfies EL).
Round 3 (10 results): Noether's theorem for spatial translations (differential + constancy
forms, free-particle momentum instance), vector inverse-square force on `EuclideanSpace`
with angular momentum conservation, and the Binet equation of the inverse-square force
(conic ansatz solves `u'' + u = A`; every `C²` solution is a conic section — Kepler's
first law in conic form).
Round 4 (9 results): eccentricity form `r(θ) = p/(1 + e cos(θ−θ₁))` via amplitude–phase
rewriting; conservativeness of the inverse-square force (`F = −∇(−k/‖x‖)` away from 0,
via the `rpow` chain rule on `‖x‖²`); Binet's equation derived from Newton's law (radial
equation `r r̈ = h²/r² − k/(m r)` and its time-domain Binet form, using `d/dθ = (r²/h)d/dt`);
and time-translation Noether for autonomous natural-mechanical Lagrangians
(`L = ½mv² − V(x)`: energy `E = ½m q̇² + V(q)` conserved on EL solutions).
Round 5 (25 results): the **general time-translation Noether theorem** for arbitrary
autonomous `C^∞` Lagrangians (`noether_time_translation_energy_conserved_general`, closing
the open target below via the autonomous fderiv splitting, momentum-map C¹ smoothness from
`contDiff_infty_iff_fderiv` + CLM-evaluation smoothness, and the trajectory chain rule);
Kepler's third law for elliptical orbits (`T² = 4π²(m/k)a³` from areal velocity `h/2`,
ellipse area `πab`, and the conic orbit relation); the **Laplace-Runge-Lenz vector**
conserved for the inverse-square force (planar form); the **damped harmonic oscillator**
(energy dissipation `dE/dt = −c v²`, antitone energy, explicit underdamped solutions);
the **simple pendulum period** `T = 2π√(L/g)` in the small-angle approximation; and the
**virial theorem** for power-law potentials in time-averaged form (`2⟨T⟩ = n⟨V⟩`, 1D).
Round 6 (15 results): the **conic orbit relation** `h² = (k/m)b²/a` derived from the Binet
equation + eccentricity data (so `kepler_third_law_ellipse_conic` proves `T² = 4π²(m/k)a³`
without taking it as a hypothesis); the **3D vector Laplace-Runge-Lenz vector**
(`A = v × h − (k/m)x/r`, componentwise, all components conserved); **Hamiltonian mechanics
for 1D natural systems** (Hamilton's equations ⟺ Euler–Lagrange for `L = ½mv² − V(x)` under
`p = m q̇`; `H = p²/(2m) + V(x)` conserved); the **perpendicular-axis theorem**
`I_z = I_x + I_y` for finite planar point-mass systems + the two-point parallel-axis
theorem; the **reduced-mass reduction with a central force** (`μ r̈ = f·r`) and conservation
of the relative angular momentum.
Round 7 (14 results): **Liouville's theorem in 1D** (the Hamiltonian flow vector field
`(∂H/∂p, −∂H/∂q)` is divergence-free, via `contDiff_succ_iff_fderiv` + evaluation CLMs +
the phase-space fderiv bridge + `IsSymmSndFDerivAt`); **Poisson brackets** (antisymmetry,
Leibniz rule, `{q,p} = 1`, and `dF/dt = {F,H}` along Hamilton flow); **coupled
oscillators** (normal modes at `ω² = k/m` and `3k/m` + general superposition); the
**forced undamped oscillator** (particular solution away from resonance + amplitude
formula); **rigid-body rotation about a fixed axis** (`½Iω²`, `L = Iω`, planar
`momentOfInertia` connection).

### Open targets
- ~~General time-translation Noether for arbitrary autonomous `L`~~ **CLOSED in round 5**:
  `noether_time_translation_energy_conserved_general` (`Noether.lean`) proves `E = q̇·∂L/∂q̇ − L`
  conserved for any autonomous `C^∞` (uncurried) Lagrangian along `C²` EL solutions. The
  round-4 gap (momentum-map differentiability) was resolved by: `contDiff_infty_iff_fderiv`
  (C^∞ of `fderiv ↿L`), `ContDiff.comp` with the trajectory triple, and CLM-evaluation
  smoothness via `isBoundedBilinearMap_apply.contDiff`; the chain rule comes from applying
  Physlib's `fderiv_uncurry` twice (time-component vanishes by autonomy). Remaining
  variants: a vector version (`L = ½m‖v‖² − V(q)` on `EuclideanSpace`) is still blocked by
  the missing `Time.deriv` algebra for vector-valued curves.
- **Binet in genuine polar-angle form.** The time-domain derivation from Newton's law is
  committed (`kepler_radial_equation`, `binet_equation_from_newton` in `Kepler.lean`, using
  `d/dθ = (r²/h) d/dt` along the orbit since `dθ/dt = h/r²`); a version with an actual
  angle function `θ(t)` (e.g. via `Real.arctan2`, with `dθ/dt = h/r²` proved from the
  angular-momentum hypothesis) and the reparametrisation `u(θ)` connecting to
  `binet_solution_is_conic` are still open.
- **Inverse-square extras.** The force field, angular momentum conservation, and
  conservativeness (`invSquarePotential_grad`, `invSquareForce_eq_neg_grad_potential`) are
  committed. Open: the vector-form circular orbit on `EuclideanSpace` (needs `‖x(t)‖ = R`
  via inner-product/norm component computations and reassembly).
- **Euler–Lagrange for general `X` / general `L`.** `harmonicLagrangian_eulerLagrangeOp_eq`
  and `naturalLagrangian_eulerLagrangeOp_eq` are for `X = ℝ` (where `gradient = deriv`
  via `gradient_eq_deriv'`).
- **Continuous rigid bodies** (moments of inertia by integration, rod/sphere): Physlib's
  `RigidBody` module has the tensor version
  (`inertiaTensorAbout_eq_centerOfMass_add_pointMass`); a PhysicsLib version would reuse or
  integrate that; not attempted.
- **General `Time` ↔ `ℝ` bridge.** `harmonic_sinusoid_satisfies_eulerLagrange` uses the
  concrete sinusoid via `Time.deriv_eq_of_hasDerivAt`; a general reparametrisation lemma
  through `Time.toRealCLE` for arbitrary trajectories was not written.
  (`time_deriv_eq_zero_is_const` in `Noether.lean` is a step: constancy on `Time` via
  `τ ↦ F ⟨τ⟩` and `is_const_of_deriv_eq_zero`.)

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
- **Do NOT `open ContDiff` in files using `ω` as a binder name**: Mathlib declares
  `scoped[ContDiff] notation3 "ω" => (⊤ : WithTop ℕ∞)` (`FTaylorSeries.lean`), so opening
  ContDiff turns `ω` into a notation token that no longer parses as an identifier
  ("unexpected token 'ω'; expected identifier").
- Importing Physlib modules is cheap: their oleans are pre-built under
  the local Physlib checkout's `.lake/build`, and `lake build` here reuses them without
  rebuilding or writing into the physlib checkout (verified with
  `Physlib.ClassicalMechanics.EulerLagrange`).
- Physlib's `Time` is a structure wrapping `ℝ` (`t.val`); `∂ₜ` = `Time.deriv` =
  `fderiv ℝ f t 1`. Bridges to Mathlib calculus: `Time.deriv_eq_of_hasDerivAt`
  (`HasDerivAt (fun τ => f ⟨τ⟩) v t.val → ∂ₜ f t = v`),
  `Time.hasDerivAt_mk_of_differentiableAt`, `Time.deriv_mul_const`,
  `Time.deriv_differentiable_of_contDiff_two` (`ContDiff ℝ 2 f → Differentiable ℝ (∂ₜ f)`).
  `Time.val_contDiff` is `@[fun_prop]`, so `by fun_prop` proves ContDiff of concrete
  sinusoids on `Time`.
- `HasDerivAt.pow`/`HasDerivAt.mul` produce Pi-level functions (`f ^ n`, `f * g`, `id ^ 2`)
  and derivative values containing `↑n`, `x ^ (n - 1)`, `id x`. For hand-computed derivative
  proofs it is easier to build squares from `hasDerivAt_id.mul hasDerivAt_id`, rewrite
  `(id * id : ℝ → ℝ) = (fun x => x * x) := rfl`, and close `convert` goals with
  `simp only [Pi.sub_apply]`/`[Pi.add_apply, Pi.mul_apply]` + `ring`.
- `hasDerivAt_const` takes explicit arguments `(x) (c)`.
- The `·` anonymous-lambda notation can fail to parse in some argument positions
  ("invalid occurrence of `·` notation"); prefer explicit `fun x => ...` (this is how
  `eulerLagrangeOp`'s `L t · (∂ₜ q t)` was rewritten in `Lagrangian.lean`).
- `ContDiff.differentiable` takes the side condition `n ≠ 0` (not `1 ≤ n`); for literal
  levels use `(by simp)`. `ContDiff.deriv'` (`ContDiff 𝕜 (n+1) f → ContDiff 𝕜 n (deriv f)`)
  needs the explicit `(n := 1)` when the level is a literal `2` (metavariables block the
  `n + 1 = 2` reduction). `DifferentiableAt.hasDerivAt : DifferentiableAt 𝕜 f x →
  HasDerivAt f (deriv f x) x` is the clean differentiable→HasDerivAt route.
- `EuclideanSpace ℝ (Fin n)` is `PiLp n (fun _ => ℝ)` = the `WithLp` **structure** wrapping
  `Fin n → ℝ` (field `ofLp`): component application `x i` works (it elaborates via `ofLp`),
  and `crossProduct` accepts EuclideanSpace arguments by inserting `ofLp`. Component
  extraction for derivatives: `PiLp.proj 2 (fun _ : Fin 3 => ℝ) i` +
  `HasFDerivAt.comp_hasDerivAt t (proj).hasFDerivAt hx`. NOTE: `HasDerivAt` does NOT
  transfer between `EuclideanSpace` (L² norm) and plain `Fin n → ℝ` (sup norm) — different
  norm instances — so the 3D central-force conservation law was reproved for
  `EuclideanSpace` (`angularMomentum_conservation_central_force_3d_euclid`) rather than
  transferred.
- After `funext i; fin_cases i`, the goal index can appear wrapped as
  `((fun i => i) ⟨0, ⋯⟩)`; a following `rw` with a literal-index lemma fails — normalise
  first with `show (… ) 0 = (… ) 0`.
- `deriv_sub`/`deriv_add` state their LHS eta-expanded (`deriv (fun x => f x - g x) x`),
  which `rw` does not always match against the Pi-level `deriv (f - g) x`; prefer
  `exact deriv_sub hf hg` (defeq) over `rw`.
- `simp only [someDef]` can report "made no progress" when unfolding a def under
  `Differentiable`; use `unfold someDef` + `fun_prop` instead.
- **Round 4 gotchas**:
  - `↿` (prefix, Mathlib `Logic/Function/Basic.lean`) = *recursive* uncurrying
    (`HasUncurry.uncurry`): `↿L` for `L : Time → X → X → ℝ` is `Time × X × X → ℝ`.
    Physlib's `fderiv_uncurry` (`Mathematics/ForMathlib/FDerivCurry.lean`) splits
    `fderiv 𝕜 ↿f xy dxy` into partial derivatives — the tool for chain rules of
    multi-argument Lagrangians.
  - `contDiff_infty_iff_fderiv : ContDiff 𝕜 ∞ f ↔ Differentiable 𝕜 f ∧ ContDiff 𝕜 ∞
    (fderiv 𝕜 f)` (ContDiff/Defs.lean) gives C^∞-ness of the fderiv for free;
    `ContDiff.fderiv` (ContDiff/Comp.lean) gives `ContDiff 𝕜 n (fun x => fderiv 𝕜 (f x) (g x))`
    from `ContDiff 𝕜 m (Function.uncurry f)`, `ContDiff 𝕜 n g`, `n + 1 ≤ m`.
    Missing piece for the general autonomous-L Noether: smoothness of CLM *evaluation*
    (`fun l => l a` composed with a ContDiff CLM family) — no ready lemma found.
  - `convert h using 1` on `HasDerivAt`/`HasFDerivAt` goals: when the function argument
    matches by defeq (after pre-rewriting with a `funext`-proved equality), convert closes
    it and only the derivative goal remains — a leading `· ext s; ...` bullet then hits
    "No applicable extensionality theorem found for type ℝ". Check the goal count first.
  - `HasDerivAt.comp` HO-unification pitfall: passing `(hV _).hasDerivAt` first makes the
    elaborator solve `h x =?= q t` wrongly (it does not use the expected type for `h`).
    Fix: state the `have` in composed form `HasDerivAt (V ∘ fun τ => q ⟨τ⟩) ...` and use
    `apply HasDerivAt.comp` with bullets (conclusion unifies syntactically).
  - `Differentiable.mul`/`.const_mul`/`.add` produce Pi-level functions; to restate
    pointwise: `convert this using 1; ext s; simp only [Pi.mul_apply, Pi.add_apply,
    Function.comp_apply]; ring`.
  - `Time.deriv_mul_const` concludes `∂ₜ (fun s => f s * c) t = ∂ₜ f t * c` (scalar on the
    right). `field_simp`/`rw` can close goals outright — a following `ring` then errors
    "No goals to be solved"; run the tactic and check before appending `ring`.
  - Gradient of `‖·‖⁻¹` on a general inner product space: chain through
    `(hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := (-1:ℝ)/2) (Or.inl hne)`
    then `.const_smul (-k)`; match the derivative against `InnerProductSpace.toDual ℝ E w`
    with `ext y; simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    smul_apply, smul_eq_mul, innerSL_apply_apply]`. `toDual` needs qualification
    (`InnerProductSpace.toDual`); `∇` needs `open scoped Gradient`. Finish with
    `hasFDerivAt_iff_hasGradientAt.mp` + `rwa [LinearIsometryEquiv.symm_apply_apply]` +
    `.gradient`.
  - `Real.rpow_natCast` matches an explicit `↑n` Nat.cast, not a literal `(3 : ℝ)`:
    first `have hcast : (-3 : ℝ) = -((3 : ℕ) : ℝ) := by norm_num`, then
    `rw [hcast, Real.rpow_neg (by positivity), Real.rpow_natCast]`.
  - Import cycle: `Noether.lean` imports `Lagrangian.lean`, so shared lemmas (e.g.
    `time_deriv_eq_zero_is_const`) must live in the imported file; new sections that use
    them go in `Noether.lean`, not `Lagrangian.lean`.
  - `-(c) • x` vs `-((c) • x)` are different terms; bridge with `neg_smul`.
  - `HasDerivAt.inv (hf) (hx0 : f x ≠ 0)` differentiates `1/f`; its derivative
    `-f' / f x ^ 2` matches syntactically (no convert bullet needed for the value).
- **Round 5 gotchas**:
  - `∞` and `ω` as ContDiff levels are **scoped notations of the `ContDiff` scope**
    (`ContDiff/Defs.lean`: `∞` = `(⊤ : ℕ∞) : WithTop ℕ∞`, `ω` = `⊤ : WithTop ℕ∞`); files
    using `ContDiff ℝ ∞ f` need `open scoped ContDiff` (safe only when the file has no `ω`
    identifier binders — the round-4 ω-hijack still applies).
  - `↿` (recursive uncurry, `HasUncurry.uncurry`) satisfies `↿(fun s => ↿(L s)) = ↿L` by
    `rfl` for `L : Time → ℝ → ℝ → ℝ`; Physlib's `fderiv_uncurry` applies to `fderiv ℝ ↿L`
    after that rewrite. The `·` terms in its RHS (`f · xy.2`, `f xy.1 ·`) may arrive
    eta-expanded (`fun x => ↿(L p.1) x`); bridge with `have heta : (fun x => f x) = f := rfl`
    before `rw`.
  - `contDiff_infty_iff_fderiv : ContDiff 𝕜 ∞ f ↔ Differentiable 𝕜 f ∧ ContDiff 𝕜 ∞
    (fderiv 𝕜 f)`; `ContDiff.of_le (hmn : m ≤ n)` lowers the level; `ContDiff.comp` needs
    the SAME level on both sides (lower first). `ContDiff.prodMk` pairs two ContDiff maps.
  - CLM evaluation is smooth: `isBoundedBilinearMap_apply.contDiff : ContDiff 𝕜 n
    (fun p : (E →L[𝕜] F) × E => p.1 p.2)` — compose with `ContDiff.comp` to evaluate a
    ContDiff CLM family at a fixed direction (this closed the round-4 momentum-map gap).
  - `HasFDerivAt.prodMk` produces the CLM `f₁'.prod f₂'` (`ContinuousLinearMap.prod`,
    NOT `prodMk`); apply with `ContinuousLinearMap.prod_apply`. `Differentiable.mul`
    produces Pi-level functions (`f * g`) — side conditions of `fderiv_sub` etc. are then
    discharged by defeq (`exact hf.mul hg |>.differentiableAt`) or `rw [fderiv_sub]` with
    bullets.
  - `DifferentiableAt.comp` / `HasDerivAt.comp` HO-unification: state the goal in `∘`-form
    and `apply` (conclusion unifies syntactically), as in round 4.
  - `Time.deriv_contDiff_of_contDiff_succ : ContDiff ℝ (n+1) f → ContDiff ℝ n (∂ₜ f)`
    (@[fun_prop]); `Time.deriv_inner` is the product rule `∂ₜ⟪f, g⟫ = ⟪∂ₜf, g⟫ + ⟪f, ∂ₜg⟫`
    (for scalar products, `inner ℝ a b` simp-reduces to `b * a`; finish with `ring`).
  - `fderiv_const_apply : fderiv 𝕜 (fun _ => c) x = 0` (the applied version;
    `fderiv_fun_const` is the function-level one). `fderiv ℝ g x y = deriv g x * y` for
    `g : ℝ → ℝ` via `show fderiv ℝ g x y = (fderiv ℝ g x) y from rfl; simp; ring`.
  - `intervalIntegral` binders have maximal scope: `m * ∫ t in a..b, f t - c * ∫ t in a..b,
    g t` parses with the subtraction INSIDE the first binder — parenthesize
    `(m * ∫ ...) - (c * ∫ ...)`. `integral_sub`/`integral_const_mul` need `IntervalIntegrable`
    hypotheses from `Continuous.intervalIntegrable (a b)` (explicit endpoints).
  - `antitone_of_deriv_nonpos (hf : Differentiable ℝ f) (hf' : ∀ x, deriv f x ≤ 0) :
    Antitone f` (MeanValue.lean) — the clean route for "nonincreasing energy".
  - `Real.sq_sqrt`, `Real.sqrt_pos`, `eq_div_iff`, `neg_smul` all as before; the pendulum
    period identity `2π/√(g/L) = 2π√(L/g)` via `√(L/g)·√(g/L) = 1` (`Real.sqrt_mul` +
    `field_simp`) and `eq_div_iff`.
- **Round 6 gotchas**:
  - `EuclideanSpace.real_norm_sq_eq : ‖x‖ ^ 2 = ∑ i, (x i) ^ 2` is the norm-to-coordinates
    bridge; with `Fin.sum_univ_three` it gives `‖x‖² = x 0² + x 1² + x 2²` for Fin 3.
    (`real_inner_self_eq_norm_sq` + `simp` loops back via `inner_self_eq_norm_sq_to_K` —
    go through `real_norm_sq_eq` instead.)
  - `HasDerivAt.const_mul c` produces `fun y => c * f y` (constant FIRST); when the goal is
    `fun y => f y * c`, bridge with `convert ... using 1` + `ext s; simp only
    [Pi.sub_apply, Pi.div_apply]; ring` (Pi-level `sub`/`div` need their `_apply` lemmas
    before `ring`).
  - `set_option linter.unusedVariables false in` must be placed BEFORE the docstring —
    a docstring must stay adjacent to its declaration ("expected 'lemma'" error otherwise).
  - `⨯₃` (cross product) is `scoped[Matrix]` notation — files using it need
    `open scoped Matrix`.
  - `two_body_reduced_mass_equation` takes the Newton laws `∀`-quantified; a conjunctive
    central-force hypothesis `∀ t, P t ∧ Q t` must be split as `fun t => (h t).1`,
    `fun t => (h t).2`.
  - `Time.deriv_mul_const` again the workhorse for `∂ₜ(f · c)`; `HamiltonEquations1D`
    style: state Time-domain equations as `Time.deriv` equalities (total, no
    differentiability side condition in the statement).
- **Round 7 gotchas**:
  - `contDiff_succ_iff_fderiv.mp h` (with explicit `(n := 1)` for literal `2`) yields a
    TRIPLE conjunction: `Differentiable f ∧ (1 = ω → AnalyticOn ...) ∧ ContDiff 1
    (fderiv f)` — the fderiv smoothness is `.2.2`.
  - `ContDiffAt.isSymmSndFDerivAt` needs `minSmoothness 𝕜 2 ≤ n`; for `𝕜 = ℝ` discharge
    with `simp [minSmoothness_of_isRCLikeNormedField]` (plain `simp [minSmoothness]`
    leaves an unreduced `if IsRCLikeNormedField ℝ`).
  - Evaluation CLMs at fixed directions (`fun L => L (0,1)`) can be built inline with
    the structure notation `{ toFun := ..., map_add' := ..., map_smul' := ... }`; the
    chain rule then goes through `fderiv_comp qp hg hf` (explicit point FIRST) +
    `ContinuousLinearMap.fderiv` (the fderiv of a CLM is itself).
  - `hasFDerivAt_const (c) (x)` — constant FIRST, point second.
  - `deriv_mul`/`deriv_add`/`deriv_sub` need Pi-level function forms: bridge lambda forms
    with `show deriv (f * g) x = ...` or `rw [show (fun q => f q * g q) = f * g from rfl]`.
  - `Finset.sum_mul` direction: `← Finset.sum_mul` turns `∑ i, g i * c` into
    `(∑ i, g i) * c`; `ring` cannot move sums.
  - Poisson-bracket / phase-space bridge pattern: `fderiv_phaseSpace_eq` (Hamiltonian.lean)
    converts `fderiv ℝ (fun qp => F qp.1 qp.2) (q,p) (v₁,v₂)` into partial-derivative
    expansions — reuse it for any phase-space chain rule (it powered both `{F,H}` and
    Liouville).
  - `EuclideanSpace.real_norm_sq_eq` + `Fin.sum_univ_three` for coordinate norm identities.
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
- Resolved meanwhile (round 2): unitarity (`spinRotZ_mem_unitaryGroup`) and the group law
  (`spinRotZ_add`) are now proved without the exponential, by `set c := Real.cos (θ/2)` /
  `set s := Real.sin (θ/2)` abstraction (which keeps `simp` from rewriting `↑(Real.cos x)`
  to `Complex.cos (↑x)`) plus entrywise computation; the group law goes through
  `spinRotZ_eq_diag` + `Matrix.diagonal_mul_diagonal'` + `Real.cos_add`/`Real.sin_add`.

### 2. Bloch parametrisation: the PSD characterisation (remainder of `Bloch.lean`)

Done in round 2: `pauliDot`/`blochVec`/`blochVector`, entries, Hermiticity, trace one,
`(r·σ)² = |r|² I`, `blochVec r * blochVec r`, `purity_bloch = (1 + |r|²)/2`,
reconstruction `ρ = blochVec (blochVector ρ)` (N&C Ex. 2.72), the Bloch ball bound
`∑ᵢ rᵢ² ≤ 1` via `purity_le_one`, the trace form
`(tr ρσₓ)² + (tr ρσᵧ)² + (tr ρσ_z)² ≤ 1` (via `RCLike.le_iff_re_im` + `norm_cast`), and
the Robertson inequality for Paulis `(1 - r₀²)(1 - r₁²) ≥ r₂²` (nlinarith from the ball
bound).

Round 3 added the **forward** direction: `sum_sq_le_one_of_posSemidef_blochVec` — if
`blochVec r` is PSD then `∑ᵢ rᵢ² ≤ 1`, via `purity_le_one (blochVec r) ⟨hermitian, PSD,
trace⟩` + `purity_bloch` + `linarith` (no eigenvalue computation needed).

Round 4 completed the **converse** and the full characterisation: `det_blochVec`
(`det(blochVec r) = (1 - ∑ rᵢ²)/4`, entrywise via `Matrix.det_fin_two` and the four entry
lemmas, using `(r₀ - i r₁)(r₀ + i r₁) = r₀² + r₁²`) and `blochVec_posSemidef_of_sum_sq_le_one`
(`∑ rᵢ² ≤ 1` implies PSD). The converse avoids charpoly: for a 2×2 Hermitian matrix the two
(real) eigenvalues sum to the trace (`hHer.trace_eq_sum_eigenvalues`) and multiply to the
determinant (`hHer.det_eq_prod_eigenvalues`); trace `= 1 ≥ 0` and det `= (1-∑rᵢ²)/4 ≥ 0` force
both eigenvalues `≥ 0` (product `≥ 0` + sum `> 0` ⇒ same sign, not both `≤ 0`), so
`hHer.posSemidef_iff_eigenvalues_nonneg` gives PSD. Combined as `blochVec_posSemidef_iff`
(PSD ↔ unit ball). Gotcha: `λ` is **not** a valid identifier character in Lean 4 — it lexes as
a token and breaks the parser; use ASCII names (`hev1`, not `hλ1`).

### 3. Purity equals one iff the state is pure — DONE in round 4 (`DensityMatrix.lean`)

`purity ρ = 1 ↔ ∃ ψ, ∑ᵢ star(ψᵢ)ψᵢ = 1 ∧ ρ = ketBra ψ` for qubit density matrices `ρ`
(N&C Exercise 2.71), proved as `purity_eq_one_iff`. The easy direction
(`purity (ketBra ψ) = 1`) is `purity_ketBra`.

Round 4 finished the spectral step. Eigenvalue half: `∑ᵢ eigenvalues i = 1` (trace) and
`∑ᵢ (eigenvalues i)² = 1` (purity via `purity_eq_sum_eigenvalues_sq`) give
`eigenvalues 0 * eigenvalues 1 = 0` by `nlinarith`, so one eigenvalue is `1`, the other `0`
(`rcases mul_eq_zero.mp`). Spectral half: `set U := hHer.eigenvectorUnitary`,
`set D := diagonal ((↑) ∘ hHer.eigenvalues)`, `hdec : ρ = U * D * star U` by
`rw [hHer.spectral_theorem]; rfl` (the `set` abstractions avoid the "motive is not type
correct" failure from inlining `hHer.eigenvalues`). The surviving eigenvector column
`ψ := U · j` is normalised from `Unitary.coe_star_mul_self`, and `ρ = ketBra ψ` entrywise.
Two gotchas that cost time: (a) `obtain ⟨hHer, _, _⟩ := hρ` **clears** `hρ`, so name the trace
component (`obtain ⟨hHer, _, htr⟩`); (b) the entrywise `simp` that inlines `D` and the
eigenvalue hypotheses leaves the cast `↑(eigenvalues _)` un-rewritten (hidden receiver
`⋯.eigenvalues`) — instead prove the four D-entries `D 0 0`, `D 0 1`, `D 1 0`, `D 1 1` as
separate `simp [D, Matrix.diagonal_apply, Function.comp_apply, …]` lemmas and feed those to the
final `simp`, which then collapses the double sum to the single column.

### 4. Expectation values: variance — DONE (round 4); general Robertson — open (plan below)

Variance `Var_ρ(A) = tr(ρA²) - tr(ρA)²` is proved non-negative (`variance_nonneg` in
`Expectation.lean`, round 4): completing the square with `a = tr(ρA)` (real, by
`expectationDM_isReal`) and `B = A - a•1` gives `Var_ρ(A) = tr(ρB²) = tr(BρBᴴ)`, the trace of
a PSD matrix (`PosSemidef.mul_mul_conjTranspose_same` + `PosSemidef.trace_nonneg` +
`Complex.nonneg_iff`). Note `Matrix.conjTranspose_one`/`OfNat (Matrix n n ℂ) 1` need
`[DecidableEq n]`, so `variance_nonneg` carries that instance.

Still open: the **general Robertson uncertainty relation**
`Var_ρ(A)·Var_ρ(B) ≥ (Complex.abs (tr(ρ[A,B])) / 2)²` for density `ρ` and Hermitian `A, B`
(the special Pauli-qubit case `(1 - r₀²)(1 - r₁²) ≥ r₂²` is already proved as
`robertson_pauli_qubit` in `Bloch.lean`). There is **no** trace-form Cauchy–Schwarz and no
`tr(ρ·W) ≥ 0` PSD-product lemma in Mathlib, and `Matrix.toMatrixInnerProductSpace` is awkward
to instantiate, so the working plan (round 4, fully derived) is a quadratic-discriminant
Cauchy–Schwarz that stays elementary:
1. Centre: `A₀ = A - a•1`, `B₀ = B - b•1` (`a = tr(ρA)`, `b = tr(ρB)` real), both Hermitian.
   Put `E = tr(ρ·(A₀*A₀))`, `D = tr(ρ·(B₀*B₀))` (real, `≥ 0`, PSD traces) and
   `z = tr(ρ·(A₀*B₀))`. Then `variance ρ A = E.re`, `variance ρ B = D.re` — this is the
   completing-the-square identity `tr(ρ·(A-a•1)²) = tr(ρ·(A*A)) - a²` (re-derive it; it is the
   `hid` computation inside `variance_nonneg`, or factor that out into a private lemma).
2. `tr(ρ·(B₀*A₀)) = star z`, via `Matrix.trace_conjTranspose : tr Mᴴ = star (tr M)` plus
   cyclicity (`(ρ·(A₀*B₀))ᴴ = B₀·A₀·ρ` since all three are Hermitian).
3. For real `c` set `X = A₀ + (c·I)•B₀`. Then `tr(ρ·X·Xᴴ) = tr(Xᴴ·ρ·X) ≥ 0` (`XᴴρX` is PSD by
   `mul_mul_conjTranspose_same`). Expanding, `X·Xᴴ = A₀² + c²B₀² - c·I·[A₀,B₀]`, and
   `tr(ρ[A₀,B₀]) = z - star z = 2i·z.im`, so `tr(ρ·X·Xᴴ) = E + c²·D + 2c·z.im` — a **real**
   number. Hence `∀ c : ℝ, 0 ≤ E.re + 2c·z.im + c²·D.re`.
4. Discriminant of that real quadratic: if `D.re > 0`, plug `c = -z.im/D.re` to get
   `z.im² ≤ E.re·D.re`; if `D.re = 0` the quadratic is the linear `2c·z.im + E.re ≥ 0 ∀c`, which
   forces `z.im = 0` (plug `c = -(E.re+1)/z.im`), so `z.im² = 0 ≤ E.re·D.re` either way.
5. `tr(ρ[A,B]) = tr(ρ[A₀,B₀]) = z - star z = 2i·z.im` (centre-shifting the commutator is free),
   so `(Complex.abs (tr(ρ[A,B])) / 2)² = z.im²`. Combine with step 4 and step 1.
Gotchas: keep the `ρ·(A₀*B₀)` parenthesisation consistent between the expansion and `z`;
`Complex.abs_im_le_abs` and `Complex.normSq`/`sq_abs` relate `|z.im|`, `normSq z`, `abs z`;
`abel`/`noncomm_ring` for the matrix products, `field_simp` + `nlinarith` for the discriminant.

### 5. Two-qubit basics — DONE in round 3 (`TwoQubit.lean`)

Committed: Kronecker wrappers `pauliX1/pauliX2/pauliZ1/pauliZ2` (built from Mathlib's
`Matrix.kronecker` `⊗ₖ`, via `mul_kronecker_mul`), their squares and the
different-qubits-commute laws; `partialTraceLeft`/`partialTraceRight` (not in Mathlib —
defined as `(tr₁ρ)ᵢⱼ = ∑ₖ ρ₍ₖᵢ₎₍ₖⱼ₎` and `(tr₂ρ)ᵢⱼ = ∑ₖ ρ₍ᵢₖ₎₍ⱼₖ₎`) with additivity,
scalar-linearity, trace preservation, Hermiticity preservation and the pure-state formula;
the four Bell states `|Φ±⟩, |Ψ±⟩` with normalisation, `|Φ⁺⟩⟨Φ⁺|` a density matrix, and
the flagship `partialTrace{Left,Right} (ketBra bell*) = maxMixed2` (maximal entanglement)
for all four states, plus `purity (ketBra bellPhiP) = 1` and `purity maxMixed2 = 1/2`.

Still open for two qubits: positivity of reduced states (`ρ.PosSemidef →
(partialTraceLeft ρ).PosSemidef` — needs the quadratic-form/Finsupp machinery or an
eigenvalue argument), `tr₁(ρ σ) = tr₂(σ ρ)`-style symmetry, and the
`purity (ketBra ψ) ≤ purity`-style mixedness monotonicity.

Care points learned this round: `fin_cases` on `ext`-introduced indices leaves beta-redexes
`((fun i => i) ⟨0, ⋯⟩)` that break `rw` — use `simp [...]` (which beta-reduces) or `show`
before rewriting; `simp` rewrites `↑(Real.cos x)` to `Complex.cos (↑x)` (use `set`
abstraction); `push_cast` may need a trailing `rfl`; for `ℂ`-valued inequalities use
`RCLike.le_iff_re_im`, `RCLike.ofReal_le_ofReal`, `norm_cast`/`exact_mod_cast` (the
`Complex.ofReal` vs `RCLike.ofReal` coercions are defeq but not syntactically equal, so
`rw` with `RCLike.ofReal_*` lemmas fails on `Complex.ofReal` terms).
## Electromagnetism — round 3 status (`lake build` green)

Round 2 proved the **LC general solution / uniqueness** by the energy method
(`lc_energy_deriv_zero`, `lc_energy_conserved`, `lc_zero_energy`, `lc_uniqueness`,
`lc_general_solution`: every `Q` with `Q″ = -ω²Q`, `ω ≠ 0`, equals
`Q(0)cos(ωt) + (Q'(0)/ω)sin(ωt)`), and the **duality rotation preserving the energy
density** (`dualityE`, `dualityB`, `duality_invariant`, `energyDensity_eq`,
`duality_preserves_energyDensity`, `dualityE_zero`, `dualityB_zero`), plus
`energyDensity_nonneg`. The round-1 targets "LC general solution" and "duality preserves
the energy density" are therefore **DONE**. Open targets:

### 1. Poynting vector of a plane wave (`EnergyPoynting.lean`) — DONE in round 3

`poynting` (S = (E × B)/μ₀) and `planeWaveB` are defined, with `norm_crossProduct_sq`
(Lagrange) and the energy-density results. **Both direction and magnitude are proved**:
* **Direction (`poynting_planeWave`)**: for a transverse plane wave (`inner ℝ k0 E0 = 0`),
  `(poynting 𝓕 (planeWaveE E0 k0 ω t x) (planeWaveB E0 k0 ω t x)).ofLp
  = (cos(phase)² * ‖E0‖² / (μ₀ * ω)) • (basis.repr k0).ofLp`. Plan: bilinearity of
  `crossProduct` on the two `cos` factors, then BAC-CAB (`cross_cross_eq_smul_sub_smul'`):
  `E0 × (k0 × E0) = ‖E0‖² k0` by transversality, with
  `dotProduct (basis.repr E0) (basis.repr E0) = ‖E0‖²` and
  `dotProduct (basis.repr k0) (basis.repr E0) = inner ℝ k0 E0 = 0` via `Space.inner_eq_sum`.
* **Magnitude (`poynting_norm_planeWave`)**: with `ω = c‖k0‖`, `k0 ≠ 0`,
  `‖S‖ = c·u`. Via `planeWaveBAmplitude` (B₀ = (1/ω) k₀ × E₀),
  `norm_planeWaveBAmplitude_sq` (‖B₀‖² = ‖k0‖²‖E0‖²/ω², Lagrange + transversality),
  `energyDensity_planeWave` (u = cos²·u(E₀,B₀)) and the scalar identity
  `1/(μ₀ω)·‖k0‖ = c·ε₀` from `FreeSpace.c_sq`. Gotchas: `sq_abs` needs `mul_pow` first;
  `calc` chains must end with the *exact* association of the goal's RHS (add a final
  `ring`-closed step or match the association); `field_simp` sometimes closes outright
  (a trailing `ring` then errors "no goals"); `positivity` needs local `have hμ0 :
  0 < 𝓕.μ₀ := 𝓕.μ₀_pos` (it does not find structure fields); `div_eq_iff (hden)`
  turns `a/b = c` into `a = c*b` for the final scalar step.

### 2. Duality preserves the source-free Maxwell equations — DONE in round 3 (`Duality.lean`)

`IsSourceFreeMaxwell` (the source-free system in the vector form of `PlaneWave.lean`:
fields `ℝ → Space 3 → EuclideanSpace ℝ (Fin 3)`, Physlib `∇ ⬝`/`∇ ⨯`, Mathlib `deriv`
for `∂ₜ`) and `dualityFieldE`/`dualityFieldB` are defined. The linearity lemmas
`div_dualityFieldE/B`, `curl_dualityFieldE/B` plus time-derivative linearity
(`_root_.deriv_add`, `_root_.deriv_const_smul`) give `duality_preserves_sourceFree_maxwell`
for any `c ≠ 0` (the physical case `c² = 1/(ε₀μ₀)` is `FreeSpace.c_sq`). Smoothness
hypotheses: `∀ t, Differentiable ℝ (E t)` etc. (space) and `∀ x, Differentiable ℝ
(fun τ => E τ x)` etc. (time). Gotchas: with `open Space`, `deriv_add` is ambiguous
with `Space.deriv_add` — use `_root_.deriv_add`; and `deriv_add`/`deriv_const_smul`
match only the Pi-level `c • f` form, so the helper `hf` must state the rotated
configuration as `(cos a) • (fun τ => E τ x) + …`, not as a lambda; the final vector
identities close componentwise with `ext i; simp only [PiLp.neg_apply, PiLp.add_apply,
PiLp.smul_apply, smul_eq_mul]; field_simp [hc]; ring`.

### 3. Magnetostatics: field of an infinite wire — div- and curl-free away from the wire

For an infinite straight wire with current `I`, the magnetic field
`B = (μ₀ I / 2π) φ̂ / ρ` (ρ = distance to the wire) is divergence-free and curl-free away
from the wire. Plan: define `B` pointwise (Cartesian components on `Space 3`), compute
`Space.div`/`Space.curl` componentwise via `Space.deriv`/fderiv, using the quotient rule on
components `x_j/(x_i² + x_j²)`. Physlib's `InfiniteWire.lean` is distributional/potential-
based; a pointwise div/curl-free statement is new.

### 4. Electric dipole field

Dipole potential `φ(x) = (1/4πε₀) p·x/‖x‖³`, field `E = -∇φ` (equivalently
`E(x) = (1/4πε₀)(3(p·x̂)x̂ − p)/‖x‖³`). Plan: define the dipole field, show `E = -∇φ` and
that `E` is curl-free and div-free away from the origin (as for the Coulomb field, but with
the directional `p`-dependence).

### 5. Continuity equation from Maxwell (Physlib form): `∂ρ/∂t + ∇·J = 0`

Plan: take the divergence of `ampereLaw`, use `div_of_curl_eq_zero` (`∇·(∇×B) = 0`) and
`gaussLawElectric` (`∇·E = ρ/ε₀`), commuting `∇·` past `∂ₜ` (the `Time`/`Space` derivative
commute lemmas, e.g. `time_deriv_comm_space_deriv`), giving `∂ₜρ + ∇·J = 0`. Needs the
`Electromagnetism.ThreeDimension` Maxwell API plus smoothness hypotheses.
