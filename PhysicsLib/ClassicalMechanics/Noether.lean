import Mathlib
import PhysicsLib.ClassicalMechanics.Lagrangian

/-!
# Noether's theorem for one-parameter symmetries: momentum conservation

This file states and proves Noether's theorem for the one-parameter symmetry group of
spatial translations, in the scalar `Time`-based Lagrangian setup of
`PhysicsLib.ClassicalMechanics.Lagrangian` (built on Physlib's
`ClassicalMechanics.eulerLagrangeOp`).

If a Lagrangian `L : Time → ℝ → ℝ → ℝ` is invariant under the one-parameter family of
spatial translations `q ↦ q + ε a` — which is exactly the condition `L t x y = L t 0 y`
(no explicit position dependence) — then along any trajectory satisfying the
Euler–Lagrange equation, the canonical momentum `∂L/∂v` has vanishing time derivative
(`noether_spatial_translation`, differential form, no smoothness needed), and with the
canonical momentum differentiable it is constant (`time_deriv_eq_zero_is_const` + the free
particle instance).

Instances:
- **Momentum conservation (free particle)**: for `L = ½ m v²`, Euler–Lagrange solutions
  have constant velocity `q̇`, i.e. the momentum `m q̇` is conserved
  (`free_particle_momentum_conserved`).
- **Energy conservation (time-translation symmetry)**: the harmonic instance is
  `harmonic_energy_conserved` in `PhysicsLib/ClassicalMechanics/Lagrangian.lean` (the total
  energy `½ m v² + ½ m ω² x²` is conserved along solutions of the Euler–Lagrange equation
  of the time-independent harmonic Lagrangian). The general time-translation version
  (`E = q̇ ∂L/∂q̇ − L` conserved for autonomous `L`) is left open — see TODO.md.

Source: Herbert Goldstein, *Classical Mechanics*, section 2.4–2.5 (Noether's theorem and
its mechanical instances); Cornelius Lanczos, *The Variational Principles of Mechanics*,
ch. on symmetry and conservation laws.
-/

namespace PhysicsLib.ClassicalMechanics

open scoped ContDiff

-- NB: do NOT `open ContDiff` here: Mathlib declares
-- `scoped[ContDiff] notation3 "ω" => (⊤ : WithTop ℕ∞)`, which would make the binder name
-- `ω` unparseable as an identifier.

section SpatialTranslation

/-- **Noether's theorem for spatial translations (differential form).** Let
`L : Time → ℝ → ℝ → ℝ` be invariant under spatial translations, `L t x y = L t 0 y` (the
one-parameter symmetry group `q ↦ q + ε a` of the Lagrangian). Then along any trajectory
`q` satisfying the Euler–Lagrange equation `eulerLagrangeOp L q t = 0` at `t` (Physlib's
operator), the canonical momentum `∂L/∂v` has vanishing time derivative:

`d/dt (∂L/∂v (q(t), q̇(t))) = 0` at `t`.

No smoothness hypotheses are needed (all derivatives here are the total `Time.deriv`).
Source: Goldstein, *Classical Mechanics*, §2.4–2.5; Lanczos, *The Variational Principles
of Mechanics*. -/
theorem noether_spatial_translation (L : Time → ℝ → ℝ → ℝ)
    (hL : ∀ t x y, L t x y = L t 0 y)
    (q : Time → ℝ) (t : Time)
    (heL : ClassicalMechanics.eulerLagrangeOp L q t = 0) :
    Time.deriv (fun t' => gradient (fun y => L t' (q t') y) (Time.deriv q t')) t = 0 := by
  simp only [ClassicalMechanics.eulerLagrangeOp_eq] at heL
  have hconst : (fun x => L t x (Time.deriv q t)) = (fun _ => L t 0 (Time.deriv q t)) := by
    funext x
    exact hL t x (Time.deriv q t)
  rw [hconst, gradient_fun_const] at heL
  linarith

end SpatialTranslation

section TimeConstancy

/-- **A differentiable function on `Time` with vanishing time derivative is constant.**
Pulls a trajectory back to `ℝ` via `τ ↦ F ⟨τ⟩` and applies
`is_const_of_deriv_eq_zero`. -/
theorem time_deriv_eq_zero_is_const {F : Time → ℝ} (hF : Differentiable ℝ F)
    (hF' : ∀ t, Time.deriv F t = 0) (t₁ t₂ : Time) : F t₁ = F t₂ := by
  have hHas : ∀ τ : ℝ, HasDerivAt (fun σ : ℝ => F ⟨σ⟩) 0 τ := by
    intro τ
    have h := Time.hasDerivAt_mk_of_differentiableAt (hF ⟨τ⟩)
    rw [hF' ⟨τ⟩] at h
    exact h
  have hconst : (fun τ : ℝ => F ⟨τ⟩) t₁.val = (fun τ : ℝ => F ⟨τ⟩) t₂.val :=
    is_const_of_deriv_eq_zero (fun τ => (hHas τ).differentiableAt)
      (fun τ => (hHas τ).deriv) t₁.val t₂.val
  exact hconst

end TimeConstancy

section FreeParticle

/-- The **free-particle Lagrangian** `L = ½ m v²` (no potential, no explicit time
dependence; invariant under spatial translations and time translations).
Source: Goldstein, *Classical Mechanics*, §1.2. -/
noncomputable def freeLagrangian (m : ℝ) : Time → ℝ → ℝ → ℝ := fun _ _ v => m / 2 * v ^ 2

/-- **Momentum conservation for the free particle (Noether instance).** If `q` is a `C²`
trajectory satisfying the Euler–Lagrange equation of the free-particle Lagrangian
`L = ½ m v²` at every instant, then its velocity is constant: the canonical momentum
`m q̇` is conserved. This is the momentum-conservation instance of Noether's theorem for
spatial translations (the energy-conservation instance for the time-translation symmetry is
`harmonic_energy_conserved` in the harmonic case).
Source: Goldstein, *Classical Mechanics*, §2.4–2.5; Morin, *Introduction to Classical
Mechanics*, Ch. 1–2. -/
theorem free_particle_momentum_conserved (m : ℝ) (q : Time → ℝ)
    (hq : ContDiff ℝ 2 q)
    (heL : ∀ t, ClassicalMechanics.eulerLagrangeOp (freeLagrangian m) q t = 0)
    (t₁ t₂ : Time) :
    Time.deriv q t₁ * m = Time.deriv q t₂ * m := by
  -- the canonical momentum of the free Lagrangian is `∂L/∂v = m q̇`
  have hmom : (fun t => gradient (fun y => freeLagrangian m t (q t) y) (Time.deriv q t))
      = (fun t => Time.deriv q t * m) := by
    funext t
    rw [show (fun y => freeLagrangian m t (q t) y) = (fun y : ℝ => m / 2 * y ^ 2) from rfl,
      gradient_eq_deriv']
    have hd : HasDerivAt (fun y : ℝ => m / 2 * y ^ 2) (Time.deriv q t * m) (Time.deriv q t) := by
      have sq : HasDerivAt (fun y : ℝ => y * y) (2 * Time.deriv q t) (Time.deriv q t) := by
        have h := (hasDerivAt_id (x := Time.deriv q t)).mul
          (hasDerivAt_id (x := Time.deriv q t))
        have h2 : (id * id : ℝ → ℝ) = (fun y : ℝ => y * y) := rfl
        rw [h2] at h
        convert h using 1
        · simp only [id, one_mul, mul_one]; ring
      have := sq.const_mul (m / 2)
      convert this using 1
      · ext y; ring
      · ring
    exact hd.deriv
  -- the time derivative of the momentum vanishes (Noether, differential form)
  have hzero : ∀ t, Time.deriv (fun t => Time.deriv q t * m) t = 0 := by
    intro t
    have h := noether_spatial_translation (freeLagrangian m)
      (fun t x y => by simp [freeLagrangian]) q t (heL t)
    rwa [hmom] at h
  -- the momentum is differentiable, hence constant
  have hdiff : Differentiable ℝ (fun t => Time.deriv q t * m) :=
    (Time.deriv_differentiable_of_contDiff_two q hq).mul (differentiable_const m)
  exact time_deriv_eq_zero_is_const hdiff hzero t₁ t₂

end FreeParticle

section TimeTranslationNoether

/-- **The autonomous natural-mechanical Lagrangian** `L = ½ m v² − V(x)`: kinetic energy
minus potential energy, with no explicit time dependence (invariant under time
translations). Source: Goldstein, *Classical Mechanics*, §1.2, §2.2. -/
noncomputable def naturalLagrangian (m : ℝ) (V : ℝ → ℝ) : Time → ℝ → ℝ → ℝ :=
  fun _ x v => m / 2 * v ^ 2 - V x

/-- **Euler–Lagrange operator of the natural-mechanical Lagrangian.** For a `C²`
trajectory, Physlib's Euler–Lagrange operator of `L = ½ m v² − V(x)` is
`eulerLagrangeOp L q t = -V'(q(t)) - m q̈(t)`; the Euler–Lagrange equation is therefore
Newton's law `m q̈ = -V'(q)`. Source: Goldstein, *Classical Mechanics*, §2.2. -/
theorem naturalLagrangian_eulerLagrangeOp_eq (m : ℝ) (V : ℝ → ℝ) (hV : Differentiable ℝ V)
    (q : Time → ℝ) (hq : ContDiff ℝ 2 q) (t : Time) :
    ClassicalMechanics.eulerLagrangeOp (naturalLagrangian m V) q t
      = -deriv V (q t) - m * Time.deriv (Time.deriv q) t := by
  -- the position term: ∂L/∂x = -V'(q t)
  have ht1 : gradient (fun x => naturalLagrangian m V t x (Time.deriv q t)) (q t)
      = -deriv V (q t) := by
    rw [gradient_eq_deriv']
    simp only [naturalLagrangian]
    have hd : HasDerivAt (fun x : ℝ => m / 2 * (Time.deriv q t) ^ 2 - V x)
        (-deriv V (q t)) (q t) := by
      have := (hasDerivAt_const (q t) (m / 2 * (Time.deriv q t) ^ 2)).sub
        ((hV (q t)).hasDerivAt)
      convert this using 1
      · ring
    exact hd.deriv
  -- the velocity term: d/dt (∂L/∂v) = d/dt (m q̇) = m q̈
  have ht2 : Time.deriv (fun t' => gradient (fun v => naturalLagrangian m V t' (q t') v)
      (Time.deriv q t')) t = m * Time.deriv (Time.deriv q) t := by
    have hinner : (fun t' => gradient (fun v => naturalLagrangian m V t' (q t') v)
        (Time.deriv q t')) = (fun t' => Time.deriv q t' * m) := by
      funext t'
      rw [gradient_eq_deriv']
      simp only [naturalLagrangian]
      have sq : HasDerivAt (fun v : ℝ => v * v) (2 * Time.deriv q t') (Time.deriv q t') := by
        have h := (hasDerivAt_id (x := Time.deriv q t')).mul
          (hasDerivAt_id (x := Time.deriv q t'))
        have h2 : (id * id : ℝ → ℝ) = (fun v : ℝ => v * v) := rfl
        rw [h2] at h
        convert h using 1
        · simp only [id, one_mul, mul_one]; ring
      have hd : HasDerivAt (fun v : ℝ => m / 2 * v ^ 2 - V (q t'))
          (Time.deriv q t' * m) (Time.deriv q t') := by
        have := (sq.const_mul (m / 2)).sub (hasDerivAt_const (Time.deriv q t') (V (q t')))
        convert this using 1
        · ext v; simp only [Pi.sub_apply]; ring
        · ring
      exact hd.deriv
    rw [hinner, Time.deriv_mul_const (Time.deriv q) m
      ((Time.deriv_differentiable_of_contDiff_two q hq) t)]
    ring
  -- assemble
  show gradient (fun x => naturalLagrangian m V t x (Time.deriv q t)) (q t)
      - Time.deriv (fun t' => gradient (fun v => naturalLagrangian m V t' (q t') v)
        (Time.deriv q t')) t
      = -deriv V (q t) - m * Time.deriv (Time.deriv q) t
  rw [ht1, ht2]

/-- **Noether's theorem for time translations: energy conservation.** For the autonomous
(natural-mechanical) Lagrangian `L = ½ m v² − V(x)` — invariant under the one-parameter
group of time translations — the Noether energy

`E = q̇ ∂L/∂q̇ − L = ½ m q̇² + V(q)`

is conserved along every `C²` solution of the Euler–Lagrange equation `eulerLagrangeOp L q t = 0`
(which by `naturalLagrangian_eulerLagrangeOp_eq` is Newton's law `m q̈ = -V'(q)`): indeed
`dE/dt = q̇ (m q̈ + V'(q)) = -q̇ · eulerLagrangeOp L q t = 0`. The general autonomous-L
version (`E = q̇ ∂L/∂q̇ − L` for arbitrary time-independent `L`) is left open — see TODO.md.
Source: Goldstein, *Classical Mechanics*, §2.4–2.5 (Noether's theorem and energy
conservation); Morin, *Introduction to Classical Mechanics*, Ch. 7 ("Energy"). -/
theorem noether_time_translation_energy_conserved (m : ℝ) (V : ℝ → ℝ) (hV : Differentiable ℝ V)
    (q : Time → ℝ) (hq : ContDiff ℝ 2 q)
    (heL : ∀ t, ClassicalMechanics.eulerLagrangeOp (naturalLagrangian m V) q t = 0) :
    ∀ t₁ t₂, m / 2 * (Time.deriv q t₁) ^ 2 + V (q t₁)
      = m / 2 * (Time.deriv q t₂) ^ 2 + V (q t₂) := by
  intro t₁ t₂
  -- the energy has vanishing time derivative
  have hE : ∀ t, Time.deriv (fun s => m / 2 * (Time.deriv q s) ^ 2 + V (q s)) t = 0 := by
    intro t
    apply Time.deriv_eq_of_hasDerivAt
    -- bridges from Time to ℝ at t.val
    have hq1 : HasDerivAt (fun τ : ℝ => q ⟨τ⟩) (Time.deriv q t) t.val :=
      Time.hasDerivAt_mk_of_differentiableAt ((hq.differentiable (by simp)) t)
    have hq2 : HasDerivAt (fun τ : ℝ => Time.deriv q ⟨τ⟩)
        (Time.deriv (Time.deriv q) t) t.val :=
      Time.hasDerivAt_mk_of_differentiableAt
        ((Time.deriv_differentiable_of_contDiff_two q hq) t)
    have h1 : HasDerivAt (fun τ : ℝ => m / 2 * (Time.deriv q ⟨τ⟩) ^ 2)
        (m / 2 * (2 * Time.deriv q t * Time.deriv (Time.deriv q) t)) t.val := by
      convert ((hq2.mul hq2).const_mul (m / 2)) using 1
      · ext τ; simp only [Pi.mul_apply]; ring
      · ring
    have h2 : HasDerivAt (V ∘ fun τ : ℝ => q ⟨τ⟩) (deriv V (q t) * Time.deriv q t) t.val := by
      apply HasDerivAt.comp
      · exact (hV (q t)).hasDerivAt
      · exact hq1
    -- the Euler–Lagrange equation gives m q̈ = -V'(q)
    have hEL : m * Time.deriv (Time.deriv q) t = -deriv V (q t) := by
      have := heL t
      rw [naturalLagrangian_eulerLagrangeOp_eq m V hV q hq t] at this
      linarith
    convert h1.add h2 using 1
    · ext τ; simp only [Pi.add_apply, Function.comp_apply]
    · have hfac : m / 2 * (2 * Time.deriv q t * Time.deriv (Time.deriv q) t)
          + deriv V (q t) * Time.deriv q t
          = Time.deriv q t * (m * Time.deriv (Time.deriv q) t + deriv V (q t)) := by ring
      rw [hfac, hEL]
      ring
  -- the energy is differentiable with vanishing time derivative, hence constant
  have hEdiff : Differentiable ℝ (fun s => m / 2 * (Time.deriv q s) ^ 2 + V (q s)) := by
    have hqd : Differentiable ℝ (Time.deriv q) :=
      Time.deriv_differentiable_of_contDiff_two q hq
    have hq1d : Differentiable ℝ q := hq.differentiable (by simp)
    have h1 : Differentiable ℝ (fun s => m / 2 * (Time.deriv q s) ^ 2) := by
      have := (hqd.mul hqd).const_mul (m / 2)
      convert this using 1
      ext s
      simp only [Pi.mul_apply]
      ring
    exact h1.add (hV.comp hq1d)
  exact time_deriv_eq_zero_is_const hEdiff hE t₁ t₂

end TimeTranslationNoether

section TimeTranslationNoetherGeneral

/-- **Splitting of the Fréchet derivative of an autonomous Lagrangian.** For a
time-independent (autonomous) Lagrangian `L`, the Fréchet derivative of the uncurried
`↿L : Time × ℝ × ℝ → ℝ` has vanishing time-component (the section `s ↦ L s x v` is
constant by autonomy):

`fderiv ℝ ↿L p d = fderiv ℝ (fun x => L p.1 x p.2.2) p.2.1 d.2.1
+ fderiv ℝ (fun v => L p.1 p.2.1 v) p.2.2 d.2.2`.

Auxiliary for the general time-translation Noether theorem. -/
lemma fderiv_uncurry_autonomous (L : Time → ℝ → ℝ → ℝ) (hauto : ∀ t s x y, L t x y = L s x y)
    (hL : ContDiff ℝ ∞ ↿L) (p d : Time × ℝ × ℝ) :
    fderiv ℝ ↿L p d
      = fderiv ℝ (fun x => L p.1 x p.2.2) p.2.1 d.2.1
        + fderiv ℝ (fun v => L p.1 p.2.1 v) p.2.2 d.2.2 := by
  have hd : DifferentiableAt ℝ (↿(fun s : Time => ↿(L s))) p :=
    (hL.differentiable (by simp)).differentiableAt
  have h1 := fderiv_uncurry (fun s : Time => ↿(L s)) p d hd
  -- the time-component is a constant section (autonomy), hence its fderiv vanishes
  have hfirst : fderiv ℝ ((fun s : Time => ↿(L s)) · p.2) p.1 d.1 = 0 := by
    have hsec' : ((fun s : Time => ↿(L s)) · p.2) = (fun _ => L 0 p.2.1 p.2.2) := by
      funext s
      exact hauto s 0 p.2.1 p.2.2
    rw [hsec', fderiv_const_apply]
    simp
  rw [hfirst, zero_add] at h1
  -- the space-velocity component splits again
  have hd2 : DifferentiableAt ℝ (↿(L p.1)) p.2 := by
    have hcomp : (fun r : ℝ × ℝ => ↿L (p.1, r)) = ↿(L p.1) := by
      funext r
      rfl
    rw [← hcomp]
    apply DifferentiableAt.comp
    · exact (hL.differentiable (by simp)).differentiableAt (x := p)
    · exact by fun_prop
  have h2 := fderiv_uncurry (L p.1) p.2 d.2 hd2
  have heta : (fun x => ↿(L p.1) x) = ↿(L p.1) := rfl
  rw [heta] at h1
  rw [h2] at h1
  exact h1

/-- **The momentum gradient as an fderiv slice.** For an autonomous Lagrangian, the
momentum gradient `∂L/∂v(q(t), q̇(t)) = gradient (fun y => L t (q t) y) (q̇ t)` equals the
velocity-component of the uncurried fderiv:

`gradient (fun y => L t (q t) y) (q̇ t) = fderiv ℝ ↿L (t, q t, q̇ t) (0, 0, 1)`. -/
lemma momentum_gradient_eq (L : Time → ℝ → ℝ → ℝ) (hauto : ∀ t s x y, L t x y = L s x y)
    (hL : ContDiff ℝ ∞ ↿L) (q : Time → ℝ) (t : Time) :
    gradient (fun y => L t (q t) y) (Time.deriv q t)
      = fderiv ℝ ↿L (t, q t, Time.deriv q t) (0, 0, 1) := by
  rw [gradient_eq_deriv']
  change fderiv ℝ (fun y => L t (q t) y) (Time.deriv q t) 1
      = fderiv ℝ ↿L (t, q t, Time.deriv q t) (0, 0, 1)
  rw [fderiv_uncurry_autonomous L hauto hL (t, (q t, Time.deriv q t)) (0, (0, 1))]
  -- first term: fderiv (fun x => L t x (q̇ t)) (q t) 0 = 0 (zero direction)
  -- second term: fderiv (fun v => L t (q t) v) (q̇ t) 1 = the section derivative
  simp only [ContinuousLinearMap.map_zero, zero_add]

/-- **Smoothness of the momentum map.** For a C^∞ autonomous Lagrangian and a C² trajectory,
the momentum map `t ↦ ∂L/∂v(q(t), q̇(t))` is C¹. This is the differentiability input for the
energy product rule in the general time-translation Noether theorem (via
`contDiff_infty_iff_fderiv`, `ContDiff.comp`, and smoothness of CLM evaluation
(`isBoundedBilinearMap_apply.contDiff`)). -/
lemma momentumMap_contDiff (L : Time → ℝ → ℝ → ℝ) (hauto : ∀ t s x y, L t x y = L s x y)
    (hL : ContDiff ℝ ∞ ↿L) (q : Time → ℝ) (hq : ContDiff ℝ 2 q) :
    ContDiff ℝ 1 (fun t => gradient (fun y => L t (q t) y) (Time.deriv q t)) := by
  have hGeq : (fun t => gradient (fun y => L t (q t) y) (Time.deriv q t))
      = (fun t => fderiv ℝ ↿L (t, q t, Time.deriv q t) (0, 0, 1)) :=
    funext fun t => momentum_gradient_eq L hauto hL q t
  rw [hGeq]
  have hfderiv : ContDiff ℝ ∞ (fderiv ℝ ↿L) := (contDiff_infty_iff_fderiv.mp hL).2
  have hΦ : ContDiff ℝ 1 (fun t : Time => (t, q t, Time.deriv q t)) := by
    have hq1 : ContDiff ℝ 1 q := hq.of_le (by simp)
    exact contDiff_id.prodMk
      (hq1.prodMk (Time.deriv_contDiff_of_contDiff_succ q hq))
  have hM : ContDiff ℝ 1 (fun t : Time => fderiv ℝ ↿L (t, q t, Time.deriv q t)) :=
    (hfderiv.of_le (by simp)).comp hΦ
  have heval : ContDiff ℝ ∞
      (fun p : ((Time × ℝ × ℝ) →L[ℝ] ℝ) × (Time × ℝ × ℝ) => p.1 p.2) :=
    isBoundedBilinearMap_apply.contDiff
  have hpair : ContDiff ℝ 1
      (fun t : Time => (fderiv ℝ ↿L (t, q t, Time.deriv q t),
        ((0 : Time), (0 : ℝ), (1 : ℝ)))) :=
    hM.prodMk contDiff_const
  exact (heval.of_le (by simp)).comp hpair

/-- **Fréchet derivative of a real function, applied.** For `g : ℝ → ℝ`,
`fderiv ℝ g x y = deriv g x * y`. Auxiliary for the autonomous chain rule. -/
lemma fderiv_real_apply (g : ℝ → ℝ) (x y : ℝ) :
    fderiv ℝ g x y = deriv g x * y := by
  rw [show fderiv ℝ g x y = (fderiv ℝ g x) y from rfl]
  simp
  ring

/-- **Chain rule along a trajectory for an autonomous Lagrangian.** For a
time-independent Lagrangian and a C² trajectory,

`d/dt L(t, q(t), q̇(t)) = (∂L/∂q)(q(t), q̇(t)) · q̇(t) + (∂L/∂v)(q(t), q̇(t)) · q̈(t)`

(the time-component of the fderiv vanishes by autonomy; the space- and velocity-components
are the gradients paired with `q̇` and `q̈`). This is the chain-rule input for the general
time-translation Noether theorem. -/
lemma autonomous_chain_rule (L : Time → ℝ → ℝ → ℝ) (hauto : ∀ t s x y, L t x y = L s x y)
    (hL : ContDiff ℝ ∞ ↿L) (q : Time → ℝ) (hq : ContDiff ℝ 2 q) (t : Time) :
    Time.deriv (fun s => L s (q s) (Time.deriv q s)) t
      = gradient (fun x => L t x (Time.deriv q t)) (q t) * Time.deriv q t
        + gradient (fun y => L t (q t) y) (Time.deriv q t) * Time.deriv (Time.deriv q) t := by
  -- the trajectory triple Φ(s) = (s, q(s), q̇(s)) and its fderiv at t
  have hΦfd : HasFDerivAt (fun s : Time => (s, q s, Time.deriv q s))
      ((ContinuousLinearMap.id ℝ Time).prod
        ((fderiv ℝ q t).prod (fderiv ℝ (Time.deriv q) t))) t := by
    apply HasFDerivAt.prodMk
    · exact hasFDerivAt_id t
    · apply HasFDerivAt.prodMk
      · exact (hq.differentiable (by simp)).differentiableAt.hasFDerivAt
      · exact (Time.deriv_differentiable_of_contDiff_two q hq).differentiableAt.hasFDerivAt
  -- chain rule for ↿L ∘ Φ
  have hcomp : HasFDerivAt (↿L ∘ fun s : Time => (s, q s, Time.deriv q s))
      ((fderiv ℝ ↿L (t, q t, Time.deriv q t)).comp
        ((ContinuousLinearMap.id ℝ Time).prod
          ((fderiv ℝ q t).prod (fderiv ℝ (Time.deriv q) t)))) t :=
    HasFDerivAt.comp t (hL.differentiable (by simp)).differentiableAt.hasFDerivAt hΦfd
  -- Time.deriv = fderiv ... 1, and the function is ↿L ∘ Φ
  show fderiv ℝ (↿L ∘ fun s : Time => (s, q s, Time.deriv q s)) t 1
    = gradient (fun x => L t x (Time.deriv q t)) (q t) * Time.deriv q t
      + gradient (fun y => L t (q t) y) (Time.deriv q t) * Time.deriv (Time.deriv q) t
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.prod_apply]
  -- the direction (id 1, (fderiv q t 1, fderiv q̇ t 1)) = (1, (q̇ t, q̈ t))
  have hid1 : (ContinuousLinearMap.id ℝ Time) (1 : Time) = (1 : Time) := rfl
  have hq1 : fderiv ℝ q t (1 : Time) = Time.deriv q t := rfl
  have hq2 : fderiv ℝ (Time.deriv q) t (1 : Time) = Time.deriv (Time.deriv q) t := rfl
  rw [hid1, hq1, hq2]
  -- split the fderiv of the autonomous Lagrangian at the direction (1, (q̇, q̈))
  rw [fderiv_uncurry_autonomous L hauto hL (t, (q t, Time.deriv q t))
    (1, (Time.deriv q t, Time.deriv (Time.deriv q) t))]
  -- each fderiv term is the gradient (ordinary derivative) times the direction
  rw [fderiv_real_apply, fderiv_real_apply, gradient_eq_deriv', gradient_eq_deriv']


/-- **Noether's theorem for time translations, general autonomous Lagrangian.** If the
Lagrangian `L : Time → ℝ → ℝ → ℝ` is autonomous (invariant under time translations,
`L t x y = L s x y`), is C^∞ in the uncurried sense (`ContDiff ℝ ∞ ↿L`), and `q` is a C²
solution of the Euler–Lagrange equation, then the Noether energy

`E = q̇ ∂L/∂q̇ - L`

is conserved: `E(t₁) = E(t₂)` for all `t₁ t₂`. Proof: `dE/dt = q̈ (∂L/∂q̇) + q̇ d/dt(∂L/∂q̇)
- d/dt L(t, q, q̇)`, the chain rule for `L(t, q(t), q̇(t))` gives `d/dt L = (∂L/∂q) q̇ +
(∂L/∂q̇) q̈` (the time-component of the fderiv vanishes by autonomy), and the
Euler–Lagrange equation identifies `d/dt(∂L/∂q̇) = ∂L/∂q`. The momentum map's differentiability
(`momentumMap_contDiff`) comes from `contDiff_infty_iff_fderiv`, `ContDiff.comp` and the
smoothness of CLM evaluation. This closes the open target from TODO.md (rounds 1–4).
Source: Goldstein, *Classical Mechanics*, §2.4–2.5 (Noether's theorem); Arnold,
*Mathematical Methods of Classical Mechanics*, §5.4; Morin, *Introduction to Classical
Mechanics*, Ch. 7. -/
theorem noether_time_translation_energy_conserved_general
    (L : Time → ℝ → ℝ → ℝ) (hauto : ∀ t s x y, L t x y = L s x y)
    (hL : ContDiff ℝ ∞ ↿L)
    (q : Time → ℝ) (hq : ContDiff ℝ 2 q)
    (heL : ∀ t, ClassicalMechanics.eulerLagrangeOp L q t = 0) :
    ∀ t₁ t₂, Time.deriv q t₁ * gradient (fun y => L t₁ (q t₁) y) (Time.deriv q t₁)
        - L t₁ (q t₁) (Time.deriv q t₁)
      = Time.deriv q t₂ * gradient (fun y => L t₂ (q t₂) y) (Time.deriv q t₂)
        - L t₂ (q t₂) (Time.deriv q t₂) := by
  intro t₁ t₂
  set G := fun t => gradient (fun y => L t (q t) y) (Time.deriv q t) with hGdef
  set E := fun t => Time.deriv q t * G t - L t (q t) (Time.deriv q t) with hEdef
  -- the momentum map is differentiable (C¹)
  have hGdiff : Differentiable ℝ G :=
    (momentumMap_contDiff L hauto hL q hq).differentiable (by simp)
  -- the velocity and the Lagrangian-along-trajectory terms are differentiable
  have hqd : Differentiable ℝ (Time.deriv q) :=
    Time.deriv_differentiable_of_contDiff_two q hq
  have hLΦ : Differentiable ℝ (fun s => L s (q s) (Time.deriv q s)) := by
    have hΦ : ContDiff ℝ 1 (fun t : Time => (t, q t, Time.deriv q t)) := by
      have hq1 : ContDiff ℝ 1 q := hq.of_le (by simp)
      exact contDiff_id.prodMk
        (hq1.prodMk (Time.deriv_contDiff_of_contDiff_succ q hq))
    have hcomp : ContDiff ℝ 1 (↿L ∘ fun t : Time => (t, q t, Time.deriv q t)) :=
      (hL.of_le (by simp)).comp hΦ
    have hfeq : (fun s => L s (q s) (Time.deriv q s))
        = ↿L ∘ fun t : Time => (t, q t, Time.deriv q t) := by
      funext s
      rfl
    rw [hfeq]
    exact hcomp.differentiable (by simp)
  -- E = (q̇ · G) - (L ∘ Φ)
  have hEsplit : E = (fun s => Time.deriv q s * G s)
      - (fun s => L s (q s) (Time.deriv q s)) := by
    funext s
    rfl
  -- dE/dt = 0
  have hEzero : ∀ t, Time.deriv E t = 0 := by
    intro t
    have hsub : Time.deriv E t
        = Time.deriv (fun s => Time.deriv q s * G s) t
          - Time.deriv (fun s => L s (q s) (Time.deriv q s)) t := by
      rw [hEsplit]
      show fderiv ℝ ((fun s => Time.deriv q s * G s)
          - (fun s => L s (q s) (Time.deriv q s))) t 1
        = fderiv ℝ (fun s => Time.deriv q s * G s) t 1
          - fderiv ℝ (fun s => L s (q s) (Time.deriv q s)) t 1
      rw [fderiv_sub]
      · rfl
      · exact (hqd.mul hGdiff).differentiableAt
      · exact hLΦ.differentiableAt
    -- product rule for q̇ · G (via the real inner product)
    have hprod : Time.deriv (fun s => Time.deriv q s * G s) t
        = Time.deriv (Time.deriv q) t * G t + Time.deriv q t * Time.deriv G t := by
      have h1 : (fun s => Time.deriv q s * G s)
          = (fun s => inner ℝ (Time.deriv q s) (G s)) := by
        funext s
        simp
        ring
      rw [h1, Time.deriv_inner
        ((Time.deriv_differentiable_of_contDiff_two q hq).differentiableAt)
        (hGdiff.differentiableAt)]
      simp
      ring
    -- chain rule for L(t, q(t), q̇(t))
    have hchain : Time.deriv (fun s => L s (q s) (Time.deriv q s)) t
        = gradient (fun x => L t x (Time.deriv q t)) (q t) * Time.deriv q t
          + G t * Time.deriv (Time.deriv q) t := by
      rw [hGdef]
      exact autonomous_chain_rule L hauto hL q hq t
    -- the Euler–Lagrange equation: ∂L/∂q = d/dt(∂L/∂q̇) = dG/dt
    have hEL : gradient (fun x => L t x (Time.deriv q t)) (q t) = Time.deriv G t := by
      have h := heL t
      have hunfold : ClassicalMechanics.eulerLagrangeOp L q t
          = gradient (fun x => L t x (Time.deriv q t)) (q t)
            - Time.deriv (fun t' => gradient (fun y => L t' (q t') y)
              (Time.deriv q t')) t := by
        rfl
      rw [hunfold] at h
      linarith
    -- assemble: dE/dt = q̈ G + q̇ Ġ - (P q̇ + G q̈) = q̇ (Ġ - P) = 0
    rw [hsub, hprod, hchain, hEL]
    ring
  -- E is differentiable
  have hEdiff : Differentiable ℝ E := by
    rw [hEsplit]
    exact (hqd.mul hGdiff).sub hLΦ
  exact time_deriv_eq_zero_is_const hEdiff hEzero t₁ t₂


end TimeTranslationNoetherGeneral

end PhysicsLib.ClassicalMechanics