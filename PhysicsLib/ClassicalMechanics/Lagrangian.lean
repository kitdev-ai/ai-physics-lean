import Mathlib
import Physlib.ClassicalMechanics.EulerLagrange
import PhysicsLib.ClassicalMechanics.HarmonicOscillator

/-!
# The Euler–Lagrange equation for the harmonic Lagrangian, and energy conservation

This file reuses Physlib's Euler–Lagrange infrastructure
(`ClassicalMechanics.eulerLagrangeOp` from `Physlib.ClassicalMechanics.EulerLagrange`,
built on the `Time` type of `Physlib.SpaceAndTime.Time`) to formalise the Euler–Lagrange
equation for the harmonic-oscillator Lagrangian

`L = T - V = ½ m v² - ½ m ω² x²` (a time-independent, natural mechanical Lagrangian),

and the associated conservation-of-energy result (the harmonic instance of Noether's
theorem for time-independent Lagrangians).

Main results:
- `harmonicLagrangian_eulerLagrangeOp_eq`: for any `C²` trajectory, the Euler–Lagrange
  operator of the harmonic Lagrangian equals `-m ω² q(t) - q̈(t) m`, i.e. `-m (q̈ + ω² q)`.
- `harmonicLagrangian_eulerLagrange_eq_zero` / `_iff`: the Euler–Lagrange equation
  `eulerLagrangeOp L q t = 0` is equivalent to the harmonic-oscillator equation
  `q̈ = -ω² q` (for `m ≠ 0`).
- `harmonic_energy_conserved`: along any solution of the equation of motion, the total
  energy `E = ½ m v² + ½ m ω² x²` is conserved.

The general Noether theorem (energy conservation from time-translation symmetry for
arbitrary time-independent Lagrangians) requires the full variational machinery and is
left open — see TODO.md.

Source: Herbert Goldstein, *Classical Mechanics* (the Lagrangian formulation and
conservation of energy for time-independent Lagrangians); for the concrete harmonic case,
David Morin, *Introduction to Classical Mechanics*, Chapter 3 ("Oscillations").
-/

namespace PhysicsLib.ClassicalMechanics

-- NB: do NOT `open ContDiff` here: Mathlib declares
-- `scoped[ContDiff] notation3 "ω" => (⊤ : WithTop ℕ∞)`, which would make the binder name
-- `ω` unparseable as an identifier.

/-- The harmonic-oscillator Lagrangian `L = T - V = ½ m v² - ½ m ω² x²` for a trajectory
on `Time` with position in `ℝ`: kinetic energy minus potential energy of a spring of
stiffness `m ω²`. Source: Goldstein, *Classical Mechanics*, Lagrangian formulation;
Morin, *Introduction to Classical Mechanics*, Ch. 3. -/
noncomputable def harmonicLagrangian (m ω : ℝ) : Time → ℝ → ℝ → ℝ :=
  fun _ x v => m / 2 * v ^ 2 - m * ω ^ 2 / 2 * x ^ 2

section EulerLagrange

/-- **Euler–Lagrange operator of the harmonic Lagrangian.** For any `C²` trajectory
`q : Time → ℝ` and any instant `t`, Physlib's Euler–Lagrange operator
`∂L/∂x - d/dt (∂L/∂v)` of the harmonic Lagrangian `L = ½ m v² - ½ m ω² x²` evaluates to
`-m ω² q(t) - q̈(t) m = -m (q̈(t) + ω² q(t))`. Source: Goldstein, *Classical Mechanics*;
see also Morin, *Introduction to Classical Mechanics*, Ch. 3. -/
theorem harmonicLagrangian_eulerLagrangeOp_eq (m ω : ℝ) (q : Time → ℝ)
    (hq : ContDiff ℝ 2 q) (t : Time) :
    ClassicalMechanics.eulerLagrangeOp (harmonicLagrangian m ω) q t
      = -m * ω ^ 2 * q t - Time.deriv (Time.deriv q) t * m := by
  have hdiff : DifferentiableAt ℝ (Time.deriv q) t :=
    (Time.deriv_differentiable_of_contDiff_two q hq).differentiableAt
  -- the position term: ∂L/∂x = -m ω² x
  have ht1 : gradient (fun x => harmonicLagrangian m ω t x (Time.deriv q t)) (q t)
      = -m * ω ^ 2 * q t := by
    have hfun : (fun x => harmonicLagrangian m ω t x (Time.deriv q t))
        = (fun x : ℝ => m / 2 * (Time.deriv q t) ^ 2 - m * ω ^ 2 / 2 * x ^ 2) := rfl
    rw [hfun, gradient_eq_deriv']
    have hd : HasDerivAt (fun x : ℝ => m / 2 * (Time.deriv q t) ^ 2 - m * ω ^ 2 / 2 * x ^ 2)
        (-m * ω ^ 2 * q t) (q t) := by
      have sq : HasDerivAt (fun x : ℝ => x * x) (2 * q t) (q t) := by
        have h := (hasDerivAt_id (x := q t)).mul (hasDerivAt_id (x := q t))
        have h2 : (id * id : ℝ → ℝ) = (fun x : ℝ => x * x) := rfl
        rw [h2] at h
        convert h using 1
        · simp only [id, one_mul, mul_one]; ring
      have := (hasDerivAt_const (q t) (m / 2 * (Time.deriv q t) ^ 2)).sub
        (sq.const_mul (m * ω ^ 2 / 2))
      convert this using 1
      · ext x; simp only [Pi.sub_apply]; ring
      · ring
    exact hd.deriv
  -- the velocity term: ∂L/∂v = m v̇, so d/dt (∂L/∂v) = q̈ m
  have ht2 : Time.deriv (fun t' => gradient (fun v => harmonicLagrangian m ω t' (q t') v)
      (Time.deriv q t')) t = Time.deriv (Time.deriv q) t * m := by
    have hinner : (fun t' => gradient (fun v => harmonicLagrangian m ω t' (q t') v)
        (Time.deriv q t')) = (fun t' => Time.deriv q t' * m) := by
      funext t'
      have hfun : (fun v => harmonicLagrangian m ω t' (q t') v)
          = (fun v : ℝ => m / 2 * v ^ 2 - m * ω ^ 2 / 2 * (q t') ^ 2) := rfl
      rw [hfun, gradient_eq_deriv']
      have hd : HasDerivAt (fun v : ℝ => m / 2 * v ^ 2 - m * ω ^ 2 / 2 * (q t') ^ 2)
          (Time.deriv q t' * m) (Time.deriv q t') := by
        have sq : HasDerivAt (fun v : ℝ => v * v) (2 * Time.deriv q t') (Time.deriv q t') := by
          have h := (hasDerivAt_id (x := Time.deriv q t')).mul
            (hasDerivAt_id (x := Time.deriv q t'))
          have h2 : (id * id : ℝ → ℝ) = (fun v : ℝ => v * v) := rfl
          rw [h2] at h
          convert h using 1
          · simp only [id, one_mul, mul_one]; ring
        have := (sq.const_mul (m / 2)).sub
          (hasDerivAt_const (Time.deriv q t') (m * ω ^ 2 / 2 * (q t') ^ 2))
        convert this using 1
        · ext v; simp only [Pi.sub_apply]; ring
        · ring
      exact hd.deriv
    rw [hinner, Time.deriv_mul_const (Time.deriv q) m hdiff]
  show gradient (fun x => harmonicLagrangian m ω t x (Time.deriv q t)) (q t)
      - Time.deriv (fun t' => gradient (fun v => harmonicLagrangian m ω t' (q t') v)
        (Time.deriv q t')) t
      = -m * ω ^ 2 * q t - Time.deriv (Time.deriv q) t * m
  rw [ht1, ht2]

/-- **The Euler–Lagrange equation of the harmonic Lagrangian is the harmonic-oscillator
equation.** A `C²` trajectory satisfying the equation of motion `q̈ = -ω² x` annihilates
Physlib's Euler–Lagrange operator of the time-independent harmonic Lagrangian
`L = ½ m v² - ½ m ω² x²`. Source: Goldstein, *Classical Mechanics*; Morin,
*Introduction to Classical Mechanics*, Ch. 3. -/
theorem harmonicLagrangian_eulerLagrange_eq_zero (m ω : ℝ) (q : Time → ℝ)
    (hq : ContDiff ℝ 2 q) (t : Time)
    (hode : Time.deriv (Time.deriv q) t = -ω ^ 2 * q t) :
    ClassicalMechanics.eulerLagrangeOp (harmonicLagrangian m ω) q t = 0 := by
  rw [harmonicLagrangian_eulerLagrangeOp_eq m ω q hq t, hode]
  ring

/-- **Converse: Euler–Lagrange solutions of the harmonic Lagrangian solve the equation of
motion.** For `m ≠ 0`, a `C²` trajectory annihilates the Euler–Lagrange operator of the
harmonic Lagrangian at `t` if and only if it satisfies `q̈(t) = -ω² q(t)` at `t`.
Source: Goldstein, *Classical Mechanics*; Morin, *Introduction to Classical Mechanics*,
Ch. 3. -/
theorem harmonicLagrangian_eulerLagrange_iff (m ω : ℝ) (hm : m ≠ 0) (q : Time → ℝ)
    (hq : ContDiff ℝ 2 q) (t : Time) :
    ClassicalMechanics.eulerLagrangeOp (harmonicLagrangian m ω) q t = 0
      ↔ Time.deriv (Time.deriv q) t = -ω ^ 2 * q t := by
  rw [harmonicLagrangian_eulerLagrangeOp_eq m ω q hq t]
  constructor
  · intro h
    have h2 : m * (Time.deriv (Time.deriv q) t + ω ^ 2 * q t) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hm
    · linarith
  · intro h
    rw [h]
    ring

end EulerLagrange

section Sinusoid

/-- **The sinusoidal solution satisfies the Euler–Lagrange equation.** The classical
harmonic-oscillator trajectory `q(t) = A cos(ω t + φ)` — as a curve `Time → ℝ` via
`t ↦ A cos(ω t.val + φ)` — is `C²` and satisfies the equation of motion `q̈ = -ω² q`, hence
annihilates Physlib's Euler–Lagrange operator of the harmonic Lagrangian
`L = ½ m v² - ½ m ω² x²` at every instant. This links the elementary scalar treatment of
`PhysicsLib.ClassicalMechanics.HarmonicOscillator` to Physlib's variational infrastructure.
Source: Goldstein, *Classical Mechanics*; Morin, *Introduction to Classical Mechanics*,
Ch. 3. -/
theorem harmonic_sinusoid_satisfies_eulerLagrange (m A ω φ : ℝ) :
    ∀ t : Time, ClassicalMechanics.eulerLagrangeOp (harmonicLagrangian m ω)
      (fun s => A * Real.cos (ω * s.val + φ)) t = 0 := by
  intro t
  have hq : ContDiff ℝ 2 (fun s : Time => A * Real.cos (ω * s.val + φ)) := by fun_prop
  have hode : Time.deriv (Time.deriv (fun s : Time => A * Real.cos (ω * s.val + φ))) t
      = -ω ^ 2 * (A * Real.cos (ω * t.val + φ)) := by
    -- first time derivative: the velocity -A ω sin(ω t + φ)
    have h1 : Time.deriv (fun s : Time => A * Real.cos (ω * s.val + φ))
        = (fun s : Time => -A * ω * Real.sin (ω * s.val + φ)) := by
      funext s
      apply Time.deriv_eq_of_hasDerivAt
      exact harmonic_oscillator_velocity A ω φ s.val
    rw [h1]
    -- second time derivative: the acceleration -ω² A cos(ω t + φ)
    apply Time.deriv_eq_of_hasDerivAt
    exact harmonic_oscillator_acceleration A ω φ t.val
  exact harmonicLagrangian_eulerLagrange_eq_zero m ω _ hq t hode

end Sinusoid

section Energy

/-- **Energy conservation along harmonic-oscillator solutions (Noether's theorem for a
time-independent Lagrangian, harmonic instance).** If `q(τ)` is a trajectory with velocity
`v(τ)` and acceleration `a(τ)` satisfying the harmonic equation of motion
`a(τ) = -ω² q(τ)` — equivalently (for `m ≠ 0`, by
`harmonicLagrangian_eulerLagrange_iff`) a solution of the Euler–Lagrange equation of the
time-independent harmonic Lagrangian `L = ½ m v² - ½ m ω² x²` — then the total energy
`E(τ) = ½ m v(τ)² + ½ m ω² q(τ)²` is conserved: it has the same value at any two times.
Source: Goldstein, *Classical Mechanics* (conservation of energy for time-independent
Lagrangians); Morin, *Introduction to Classical Mechanics*, Ch. 3 and Ch. 7. -/
theorem harmonic_energy_conserved (m ω : ℝ) (q v a : ℝ → ℝ)
    (hq : ∀ τ, HasDerivAt q (v τ) τ)
    (hv : ∀ τ, HasDerivAt v (a τ) τ)
    (ha : ∀ τ, a τ = -ω ^ 2 * q τ) (τ₁ τ₂ : ℝ) :
    m / 2 * v τ₁ ^ 2 + m * ω ^ 2 / 2 * q τ₁ ^ 2
      = m / 2 * v τ₂ ^ 2 + m * ω ^ 2 / 2 * q τ₂ ^ 2 := by
  have hE : ∀ τ, HasDerivAt (fun s => m / 2 * v s ^ 2 + m * ω ^ 2 / 2 * q s ^ 2) 0 τ := by
    intro τ
    have h1 := ((hv τ).mul (hv τ)).const_mul (m / 2)
    have h2 := ((hq τ).mul (hq τ)).const_mul (m * ω ^ 2 / 2)
    have hsum := h1.add h2
    have hz : m / 2 * (a τ * v τ + v τ * a τ)
        + m * ω ^ 2 / 2 * (v τ * q τ + q τ * v τ) = 0 := by
      rw [ha τ]
      ring
    convert hsum using 1
    · ext s; simp only [Pi.add_apply, Pi.mul_apply]; ring
    · rw [hz]
  exact is_const_of_deriv_eq_zero (fun τ => (hE τ).differentiableAt)
    (fun τ => (hE τ).deriv) τ₁ τ₂

end Energy

end PhysicsLib.ClassicalMechanics