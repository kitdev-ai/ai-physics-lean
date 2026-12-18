import Mathlib

/-!
# The one-dimensional harmonic oscillator

This file studies the classical harmonic oscillator `m x'' = -m ω² x` in the elementary
scalar setting: the motion of a point mass under a Hookean restoring force. The headline
result is that the sinusoidal function `x(t) = A cos(ω t + φ)` satisfies the equation of
motion (its second derivative is `-ω²` times itself) and that the total mechanical energy
`E = ½ m v² + ½ m ω² x²` is conserved along every such solution. The periodicity of the
solution with period `2π/ω` is recorded as well.

Note: Physlib (the official physics library) formalises the harmonic oscillator in the
`Physlib.ClassicalMechanics.HarmonicOscillator` hierarchy, with trajectories in
`EuclideanSpace ℝ (Fin 1)` and an initial-condition parametrisation. The present file gives
the elementary scalar statements, phrased directly in terms of `ℝ`-valued functions of time.

Source: David Morin, *Introduction to Classical Mechanics*, Chapter 3: "Oscillations".
-/

namespace PhysicsLib.ClassicalMechanics

open Real

/-- Position of a harmonic oscillator solution with amplitude `A`, angular frequency `ω`
and phase `φ`: `x(t) = A cos(ω t + φ)`. Source: Morin, *Introduction to Classical
Mechanics*, Ch. 3. -/
noncomputable def harmonicPosition (A ω φ : ℝ) : ℝ → ℝ := fun t => A * Real.cos (ω * t + φ)

/-- Velocity of a harmonic oscillator solution: `v(t) = -A ω sin(ω t + φ)`, the derivative
of `harmonicPosition`. Source: Morin, *Introduction to Classical Mechanics*, Ch. 3. -/
noncomputable def harmonicVelocity (A ω φ : ℝ) : ℝ → ℝ := fun t => -A * ω * Real.sin (ω * t + φ)

/-- Total mechanical energy of a harmonic oscillator with mass `m` and angular frequency
`ω` at position `x` and velocity `v`: `E = ½ m v² + ½ m ω² x²` (kinetic plus potential
energy of a spring with stiffness `k = m ω²`). Source: Morin, *Introduction to Classical
Mechanics*, Ch. 3 and Ch. 7 ("Energy"). -/
noncomputable def harmonicEnergy (m ω x v : ℝ) : ℝ := m / 2 * v ^ 2 + m * ω ^ 2 / 2 * x ^ 2

section Solutions

variable (A ω φ : ℝ)

private theorem harmonic_phase_hasDerivAt (ω φ t : ℝ) :
    HasDerivAt (fun s : ℝ => ω * s + φ) ω t := by
  have h := (hasDerivAt_id (x := t)).const_mul ω |>.add_const φ
  convert h using 1
  · ext s; simp
  · ring

/-- **Velocity of the harmonic oscillator solution.** The function `x(t) = A cos(ω t + φ)`
is differentiable with derivative `v(t) = -A ω sin(ω t + φ)`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 3. -/
theorem harmonic_oscillator_velocity (A ω φ t : ℝ) :
    HasDerivAt (harmonicPosition A ω φ) (harmonicVelocity A ω φ t) t := by
  have h2 := (harmonic_phase_hasDerivAt ω φ t).cos.const_mul A
  convert h2 using 1
  · ext s; simp [harmonicPosition]
  · simp [harmonicVelocity]; ring

/-- **Acceleration of the harmonic oscillator solution.** The velocity `v(t) = -A ω sin(ω t + φ)`
is differentiable with derivative `a(t) = -ω² A cos(ω t + φ)`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 3. -/
theorem harmonic_oscillator_acceleration (A ω φ t : ℝ) :
    HasDerivAt (harmonicVelocity A ω φ) (-ω ^ 2 * harmonicPosition A ω φ t) t := by
  have h2 := (harmonic_phase_hasDerivAt ω φ t).sin.const_mul (-A * ω)
  convert h2 using 1
  · ext s; simp [harmonicVelocity]
  · simp [harmonicPosition]; ring

/-- **The sinusoid solves the harmonic oscillator ODE.** The function `x(t) = A cos(ω t + φ)`
satisfies the equation of motion `x''(t) = -ω² x(t)` of a harmonic oscillator with angular
frequency `ω` (Newton's law `m x'' = -m ω² x` for a spring of stiffness `m ω²`).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 3. -/
theorem harmonic_oscillator_ode (A ω φ t : ℝ) :
    deriv (deriv (harmonicPosition A ω φ)) t = -ω ^ 2 * harmonicPosition A ω φ t := by
  have hvel : deriv (harmonicPosition A ω φ) = harmonicVelocity A ω φ :=
    funext fun s => (harmonic_oscillator_velocity A ω φ s).deriv
  rw [hvel]
  exact (harmonic_oscillator_acceleration A ω φ t).deriv

/-- **Periodicity of the harmonic oscillator.** For nonzero angular frequency `ω`, the
solution `x(t) = A cos(ω t + φ)` has period `2π/ω`: `x(t + 2π/ω) = x(t)`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 3. -/
theorem harmonic_oscillator_period (A ω φ t : ℝ) (hω : ω ≠ 0) :
    harmonicPosition A ω φ (t + 2 * π / ω) = harmonicPosition A ω φ t := by
  simp only [harmonicPosition]
  have h : ω * (t + 2 * π / ω) + φ = ω * t + φ + 2 * π := by field_simp; ring
  rw [h, Real.cos_add_two_pi]

end Solutions

section Energy

variable (m A ω φ : ℝ)

/-- **Energy is conserved along harmonic oscillator solutions.** The total mechanical energy
`E(t) = ½ m v(t)² + ½ m ω² x(t)²` has zero time derivative along the solution
`x(t) = A cos(ω t + φ)`, `v(t) = -A ω sin(ω t + φ)`, because the acceleration satisfies
`x'' = -ω² x`. Source: Morin, *Introduction to Classical Mechanics*, Ch. 3 and Ch. 7. -/
theorem harmonic_oscillator_energy_hasDerivAt_zero (m A ω φ t : ℝ) :
    HasDerivAt (fun s => harmonicEnergy m ω (harmonicPosition A ω φ s) (harmonicVelocity A ω φ s))
      0 t := by
  have hx := (harmonic_oscillator_velocity A ω φ t).pow 2
  have hv := (harmonic_oscillator_acceleration A ω φ t).pow 2
  have hsum := (hv.const_mul (m / 2)).add (hx.const_mul (m * ω ^ 2 / 2))
  convert hsum using 1
  · ext s; simp [harmonicEnergy]
  · simp [harmonicPosition, harmonicVelocity]; ring

/-- **Conservation of energy for the harmonic oscillator.** The total mechanical energy
`E = ½ m v² + ½ m ω² x²` takes the same value at any two times along a solution
`x(t) = A cos(ω t + φ)` of the equation of motion. Source: Morin, *Introduction to Classical
Mechanics*, Ch. 3 and Ch. 7. -/
theorem harmonic_oscillator_energy_conserved (m A ω φ t₁ t₂ : ℝ) :
    harmonicEnergy m ω (harmonicPosition A ω φ t₁) (harmonicVelocity A ω φ t₁)
      = harmonicEnergy m ω (harmonicPosition A ω φ t₂) (harmonicVelocity A ω φ t₂) :=
  is_const_of_deriv_eq_zero
    (fun t => (harmonic_oscillator_energy_hasDerivAt_zero m A ω φ t).differentiableAt)
    (fun t => (harmonic_oscillator_energy_hasDerivAt_zero m A ω φ t).deriv) t₁ t₂

end Energy

section DampedOscillator

/-- **Energy dissipation for the damped harmonic oscillator.** For a trajectory `q` with
velocity `v` and acceleration `a` solving the damped equation of motion
`m a + c v + m ω² q = 0` (damping coefficient `c`), the mechanical energy
`E = ½ m v² + ½ m ω² q²` satisfies

`dE/dt = -c v² ≤ 0`

for `c ≥ 0`: the damping force `F_d = -c v` removes energy at rate `c v²`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 10 ("Damped Oscillations");
French, *Vibrations and Waves*, Ch. 4. -/
theorem damped_energy_deriv_eq (m c ω : ℝ) (q v a : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hode : ∀ t, m * a t + c * v t + m * ω ^ 2 * q t = 0) (t : ℝ) :
    deriv (fun t => harmonicEnergy m ω (q t) (v t)) t = -c * v t ^ 2 := by
  have h1 : HasDerivAt (fun t => m / 2 * v t ^ 2) (m / 2 * (2 * v t * a t)) t := by
    convert ((hv t).mul (hv t)).const_mul (m / 2) using 1
    · ext s; simp only [Pi.mul_apply]; ring
    · ring
  have h2 : HasDerivAt (fun t => m * ω ^ 2 / 2 * q t ^ 2) (m * ω ^ 2 / 2 * (2 * q t * v t)) t := by
    convert ((hq t).mul (hq t)).const_mul (m * ω ^ 2 / 2) using 1
    · ext s; simp only [Pi.mul_apply]; ring
    · ring
  have hE : HasDerivAt (fun t => harmonicEnergy m ω (q t) (v t))
      (m / 2 * (2 * v t * a t) + m * ω ^ 2 / 2 * (2 * q t * v t)) t := by
    convert h1.add h2 using 1
    · ext s; simp [harmonicEnergy]
  rw [hE.deriv]
  have hfac : m / 2 * (2 * v t * a t) + m * ω ^ 2 / 2 * (2 * q t * v t)
      = v t * (m * a t + c * v t + m * ω ^ 2 * q t) - c * v t ^ 2 := by ring
  rw [hfac, hode t]
  ring

/-- **The energy of a damped harmonic oscillator is nonincreasing.** For `c ≥ 0` and any
solution of the damped equation of motion `m a + c v + m ω² q = 0`, the time derivative of
the mechanical energy `E = ½ m v² + ½ m ω² q²` is nonpositive (it equals `-c v²`).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 10; French, *Vibrations and
Waves*, Ch. 4. -/
theorem damped_energy_deriv_nonpos (m c ω : ℝ) (hc : 0 ≤ c) (q v a : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hode : ∀ t, m * a t + c * v t + m * ω ^ 2 * q t = 0) (t : ℝ) :
    deriv (fun t => harmonicEnergy m ω (q t) (v t)) t ≤ 0 := by
  rw [damped_energy_deriv_eq m c ω q v a hq hv hode t]
  nlinarith [sq_nonneg (v t)]

/-- **The energy of a damped harmonic oscillator is an antitone function of time.** For
`c ≥ 0`, the mechanical energy `E(t) = ½ m v(t)² + ½ m ω² q(t)²` along any solution of the
damped equation of motion never increases: `t₁ ≤ t₂ → E(t₂) ≤ E(t₁)`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 10; French, *Vibrations and
Waves*, Ch. 4. -/
theorem damped_energy_antitone (m c ω : ℝ) (hc : 0 ≤ c) (q v a : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hode : ∀ t, m * a t + c * v t + m * ω ^ 2 * q t = 0) :
    Antitone (fun t => harmonicEnergy m ω (q t) (v t)) := by
  apply antitone_of_deriv_nonpos
  · have hqd : Differentiable ℝ q := fun t => (hq t).differentiableAt
    have hvd : Differentiable ℝ v := fun t => (hv t).differentiableAt
    have hq2 : Differentiable ℝ (fun t => q t ^ 2) := by
      have := hqd.mul hqd
      convert this using 1
      ext s
      simp only [Pi.mul_apply]
      ring
    have hv2 : Differentiable ℝ (fun t => v t ^ 2) := by
      have := hvd.mul hvd
      convert this using 1
      ext s
      simp only [Pi.mul_apply]
      ring
    exact (differentiable_const (m / 2)).mul hv2 |>.add
      ((differentiable_const (m * ω ^ 2 / 2)).mul hq2)
  · intro t
    exact damped_energy_deriv_nonpos m c ω hc q v a hq hv hode t

end DampedOscillator

section Underdamped

/-- **The underdamped position.** For damping below critical (`ω_d² = ω² - γ²` with
`γ = c/(2m)`), the damped harmonic oscillator `m q̈ + c q̇ + m ω² q = 0` has the explicit
solution family

`q(t) = e^{-γ t} (A cos(ω_d t) + B sin(ω_d t))`,

an exponentially decaying sinusoid. Source: Morin, *Introduction to Classical Mechanics*,
Ch. 10 ("Damped Oscillations"); French, *Vibrations and Waves*, Ch. 5. -/
noncomputable def underdampedPosition (γ ω_d A B : ℝ) : ℝ → ℝ :=
  fun t => Real.exp (-γ * t) * (A * Real.cos (ω_d * t) + B * Real.sin (ω_d * t))

/-- **The underdamped velocity.** `q'(t)` for the underdamped solution:
`v(t) = e^{-γ t} ((-γ A + ω_d B) cos(ω_d t) + (-γ B - ω_d A) sin(ω_d t))`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 10; French, *Vibrations and
Waves*, Ch. 5. -/
noncomputable def underdampedVelocity (γ ω_d A B : ℝ) : ℝ → ℝ :=
  fun t => Real.exp (-γ * t) * ((-γ * A + ω_d * B) * Real.cos (ω_d * t)
    + (-γ * B - ω_d * A) * Real.sin (ω_d * t))

/-- **The underdamped acceleration.** `v'(t)` for the underdamped solution:
`a(t) = e^{-γ t} (K' cos(ω_d t) + L' sin(ω_d t))` with `K = -γA + ω_d B`,
`L = -γB - ω_d A`, `K' = (γ² - ω_d²)A - 2γω_d B`, `L' = (γ² - ω_d²)B + 2γω_d A`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 10; French, *Vibrations and
Waves*, Ch. 5. -/
noncomputable def underdampedAcceleration (γ ω_d A B : ℝ) : ℝ → ℝ :=
  fun t => Real.exp (-γ * t) * (((γ ^ 2 - ω_d ^ 2) * A - 2 * γ * ω_d * B) * Real.cos (ω_d * t)
    + ((γ ^ 2 - ω_d ^ 2) * B + 2 * γ * ω_d * A) * Real.sin (ω_d * t))

/-- Derivative of `s ↦ cos(ω_d s)`. Auxiliary for the underdamped solution. -/
lemma hasDerivAt_cos_mul (ω_d t : ℝ) :
    HasDerivAt (fun s => Real.cos (ω_d * s)) (-Real.sin (ω_d * t) * ω_d) t := by
  have := ((hasDerivAt_id t).const_mul ω_d).cos
  convert this using 1
  · ext u; simp only [id]
  · simp only [id]; ring

/-- Derivative of `s ↦ sin(ω_d s)`. Auxiliary for the underdamped solution. -/
lemma hasDerivAt_sin_mul (ω_d t : ℝ) :
    HasDerivAt (fun s => Real.sin (ω_d * s)) (Real.cos (ω_d * t) * ω_d) t := by
  have := ((hasDerivAt_id t).const_mul ω_d).sin
  convert this using 1
  · ext u; simp only [id]
  · simp only [id]; ring

/-- Derivative of `s ↦ e^{-γ s}`. Auxiliary for the underdamped solution. -/
lemma hasDerivAt_exp_neg_mul (γ t : ℝ) :
    HasDerivAt (Real.exp ∘ fun s => -γ * s) (Real.exp (-γ * t) * -γ) t :=
  HasDerivAt.comp t (Real.hasDerivAt_exp (-γ * t)) (by
    have := (hasDerivAt_id t).const_mul (-γ)
    convert this using 1
    · ext u; simp only [id]
    · ring)

/-- **The explicit underdamped solution of the damped harmonic oscillator.** For
`γ, ω_d, A, B` with `c = 2mγ` and `ω_d² = ω² - γ²` (underdamped regime), the function
`q(t) = e^{-γ t}(A cos(ω_d t) + B sin(ω_d t))` has velocity
`v(t) = e^{-γ t}((-γA + ω_d B)cos(ω_d t) + (-γB - ω_d A)sin(ω_d t))` and acceleration
`a(t)` (`underdampedAcceleration`) satisfying the damped equation of motion

`m a(t) + c v(t) + m ω² q(t) = 0`

at every time `t`. Source: Morin, *Introduction to Classical Mechanics*, Ch. 10
("Damped Oscillations"); French, *Vibrations and Waves*, Ch. 5. -/
theorem underdamped_solution (m c ω γ ω_d A B : ℝ) (hγ : 2 * m * γ = c)
    (hωd : ω_d ^ 2 = ω ^ 2 - γ ^ 2) :
    ∀ t, HasDerivAt (underdampedPosition γ ω_d A B) (underdampedVelocity γ ω_d A B t) t
      ∧ HasDerivAt (underdampedVelocity γ ω_d A B) (underdampedAcceleration γ ω_d A B t) t
      ∧ m * underdampedAcceleration γ ω_d A B t + c * underdampedVelocity γ ω_d A B t
        + m * ω ^ 2 * underdampedPosition γ ω_d A B t = 0 := by
  intro t
  have hexp := hasDerivAt_exp_neg_mul γ t
  -- position: q' = v
  have htrig1 : HasDerivAt (fun s => A * Real.cos (ω_d * s) + B * Real.sin (ω_d * s))
      (A * (-Real.sin (ω_d * t) * ω_d) + B * (Real.cos (ω_d * t) * ω_d)) t := by
    have := ((hasDerivAt_cos_mul ω_d t).const_mul A).add
      ((hasDerivAt_sin_mul ω_d t).const_mul B)
    convert this using 1
  have hq : HasDerivAt (underdampedPosition γ ω_d A B) (underdampedVelocity γ ω_d A B t) t := by
    have := hexp.mul htrig1
    convert this using 1
    · ext s; simp only [underdampedPosition, Pi.mul_apply, Function.comp_apply]
    · simp only [underdampedVelocity, Function.comp_apply]
      ring
  -- velocity: v' = a
  have htrig2 : HasDerivAt (fun s => (-γ * A + ω_d * B) * Real.cos (ω_d * s)
      + (-γ * B - ω_d * A) * Real.sin (ω_d * s))
      ((-γ * A + ω_d * B) * (-Real.sin (ω_d * t) * ω_d)
        + (-γ * B - ω_d * A) * (Real.cos (ω_d * t) * ω_d)) t := by
    have := ((hasDerivAt_cos_mul ω_d t).const_mul (-γ * A + ω_d * B)).add
      ((hasDerivAt_sin_mul ω_d t).const_mul (-γ * B - ω_d * A))
    convert this using 1
  have hv : HasDerivAt (underdampedVelocity γ ω_d A B) (underdampedAcceleration γ ω_d A B t) t := by
    have := hexp.mul htrig2
    convert this using 1
    · ext s; simp only [underdampedVelocity, Pi.mul_apply, Function.comp_apply]
    · simp only [underdampedAcceleration, Function.comp_apply]
      ring
  -- the equation of motion: coefficients of cos and sin vanish
  have hcos : m * ((γ ^ 2 - ω_d ^ 2) * A - 2 * γ * ω_d * B) + c * (-γ * A + ω_d * B)
      + m * ω ^ 2 * A = 0 := by
    rw [← hγ, hωd]
    ring
  have hsin : m * ((γ ^ 2 - ω_d ^ 2) * B + 2 * γ * ω_d * A) + c * (-γ * B - ω_d * A)
      + m * ω ^ 2 * B = 0 := by
    rw [← hγ, hωd]
    ring
  have hode : m * underdampedAcceleration γ ω_d A B t + c * underdampedVelocity γ ω_d A B t
      + m * ω ^ 2 * underdampedPosition γ ω_d A B t = 0 := by
    have hkey : m * underdampedAcceleration γ ω_d A B t
        + c * underdampedVelocity γ ω_d A B t + m * ω ^ 2 * underdampedPosition γ ω_d A B t
        = Real.exp (-γ * t) *
          ((m * ((γ ^ 2 - ω_d ^ 2) * A - 2 * γ * ω_d * B) + c * (-γ * A + ω_d * B)
              + m * ω ^ 2 * A) * Real.cos (ω_d * t)
            + (m * ((γ ^ 2 - ω_d ^ 2) * B + 2 * γ * ω_d * A) + c * (-γ * B - ω_d * A)
              + m * ω ^ 2 * B) * Real.sin (ω_d * t)) := by
      simp only [underdampedPosition, underdampedVelocity, underdampedAcceleration]
      ring
    rw [hkey, hcos, hsin]
    ring
  exact ⟨hq, hv, hode⟩

end Underdamped

section PendulumSmallAngle

/-- **The linearized pendulum equation is a harmonic oscillator.** The simple-pendulum
equation in the small-angle approximation,

`θ̈ = -(g/L) θ`

(angle `θ`, gravitational acceleration `g`, pendulum length `L`; obtained from
`mL²θ̈ = -mgL sin θ` by `sin θ ≈ θ`), is the harmonic-oscillator equation
`θ̈ = -ω²θ` with angular frequency `ω = √(g/L)`. The sinusoid
`θ(t) = A cos(√(g/L) t + φ)` solves it.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 10 ("Damped Oscillations" /
oscillations); Goldstein, *Classical Mechanics*, §3.5 (oscillations). -/
theorem pendulum_small_angle_ode (g L A φ : ℝ) (hg : 0 < g) (hL : 0 < L) (t : ℝ) :
    deriv (deriv (harmonicPosition A (Real.sqrt (g / L)) φ)) t
      = -(g / L) * harmonicPosition A (Real.sqrt (g / L)) φ t := by
  rw [harmonic_oscillator_ode A (Real.sqrt (g / L)) φ t]
  rw [show (Real.sqrt (g / L)) ^ 2 = g / L from
    Real.sq_sqrt (div_nonneg (le_of_lt hg) (le_of_lt hL))]

/-- **The period of a simple pendulum in the small-angle approximation.** The linearized
pendulum `θ̈ = -(g/L)θ` has sinusoidal solutions `θ(t) = A cos(ω t + φ)` with
`ω = √(g/L)`, and the period is

`T = 2π√(L/g)`:  `θ(t + T) = θ(t)`.

(The exact pendulum period is larger and involves an elliptic integral; this is the
leading small-angle term, independent of amplitude.)
Source: Morin, *Introduction to Classical Mechanics*, Ch. 10; Goldstein, *Classical
Mechanics*, §3.5. -/
theorem pendulum_small_period (g L A φ t : ℝ) (hg : 0 < g) (hL : 0 < L) :
    harmonicPosition A (Real.sqrt (g / L)) φ (t + 2 * Real.pi * Real.sqrt (L / g))
      = harmonicPosition A (Real.sqrt (g / L)) φ t := by
  have h1 : Real.sqrt (g / L) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (div_pos hg hL))
  have h2 : Real.sqrt (L / g) * Real.sqrt (g / L) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg (le_of_lt hL) (le_of_lt hg))]
    rw [show (L / g) * (g / L) = 1 by field_simp [hg.ne', hL.ne'], Real.sqrt_one]
  have hsqrt : 2 * Real.pi * Real.sqrt (L / g) = 2 * Real.pi / Real.sqrt (g / L) := by
    rw [eq_div_iff h1, mul_assoc, h2, mul_one]
  rw [hsqrt]
  exact harmonic_oscillator_period A (Real.sqrt (g / L)) φ t h1

end PendulumSmallAngle

section CoupledOscillators

/-- **Symmetric normal mode of the coupled oscillator.** Two equal masses `m` connected by
three springs (wall–mass–mass–wall, spring constant `k`), with equations of motion

`m ẍ₁ = -2k x₁ + k x₂`,  `m ẍ₂ = k x₁ - 2k x₂`,

have the symmetric normal mode `x₁(t) = x₂(t) = A cos(ω₁ t + φ)` with `ω₁² = k/m` (the
middle spring is unstretched): both equations reduce to `m ẍ = -k x`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 10 (coupled oscillators);
French, *Vibrations and Waves*, Ch. 6. -/
theorem coupled_oscillator_symmetric_mode (m k A φ : ℝ) (hm : 0 < m) (hk : 0 < k) (t : ℝ) :
    let ω := Real.sqrt (k / m)
    m * deriv (deriv (harmonicPosition A ω φ)) t
      = -2 * k * harmonicPosition A ω φ t + k * harmonicPosition A ω φ t
    ∧ m * deriv (deriv (harmonicPosition A ω φ)) t
      = k * harmonicPosition A ω φ t - 2 * k * harmonicPosition A ω φ t := by
  intro ω
  have hode := harmonic_oscillator_ode A ω φ t
  have hω : ω ^ 2 = k / m := Real.sq_sqrt (div_nonneg (le_of_lt hk) (le_of_lt hm))
  have hkey : m * deriv (deriv (harmonicPosition A ω φ)) t = -k * harmonicPosition A ω φ t := by
    rw [hode, hω]
    field_simp [hm.ne']
  constructor <;> linarith [hkey]

/-- **Antisymmetric normal mode of the coupled oscillator.** The mode
`x₁(t) = A cos(ω₂ t + φ)`, `x₂(t) = -A cos(ω₂ t + φ)` with `ω₂² = 3k/m` solves the coupled
equations of motion: the middle spring stretches by `2x₁`, giving `m ẍ₁ = -3k x₁`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 10; French, *Vibrations and
Waves*, Ch. 6. -/
theorem coupled_oscillator_antisymmetric_mode (m k A φ : ℝ) (hm : 0 < m) (hk : 0 < k) (t : ℝ) :
    let ω := Real.sqrt (3 * k / m)
    m * deriv (deriv (harmonicPosition A ω φ)) t
      = -2 * k * harmonicPosition A ω φ t + k * (-harmonicPosition A ω φ t)
    ∧ m * deriv (deriv (fun s => -harmonicPosition A ω φ s)) t
      = k * harmonicPosition A ω φ t - 2 * k * (-harmonicPosition A ω φ t) := by
  intro ω
  have hode := harmonic_oscillator_ode A ω φ t
  have hω : ω ^ 2 = 3 * k / m :=
    Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hm))
  have hkey : m * deriv (deriv (harmonicPosition A ω φ)) t = -3 * k * harmonicPosition A ω φ t := by
    rw [hode, hω]
    field_simp [hm.ne']
  have hneg : deriv (deriv (fun s => -harmonicPosition A ω φ s)) t
      = -deriv (deriv (harmonicPosition A ω φ)) t := by
    simp
  constructor
  · linarith [hkey]
  · rw [hneg]
    linarith [hkey]

/-- **General solution of the coupled oscillator.** Every superposition of the two normal
modes,

`x₁(t) = A₁ cos(ω₁ t + φ₁) + A₂ cos(ω₂ t + φ₂)`,
`x₂(t) = A₁ cos(ω₁ t + φ₁) - A₂ cos(ω₂ t + φ₂)`,

with `ω₁² = k/m` and `ω₂² = 3k/m`, solves the coupled equations of motion (linearity: the
symmetric mode contributes `-k x` and the antisymmetric mode `-3k x` per mass).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 10; French, *Vibrations and
Waves*, Ch. 6. -/
theorem coupled_oscillator_general_solution (m k A₁ A₂ φ₁ φ₂ : ℝ)
    (hm : 0 < m) (hk : 0 < k) (t : ℝ) :
    let ω₁ := Real.sqrt (k / m)
    let ω₂ := Real.sqrt (3 * k / m)
    let u := harmonicPosition A₁ ω₁ φ₁
    let v := harmonicPosition A₂ ω₂ φ₂
    let x₁ := fun s => u s + v s
    let x₂ := fun s => u s - v s
    m * deriv (deriv x₁) t = -2 * k * x₁ t + k * x₂ t
      ∧ m * deriv (deriv x₂) t = k * x₁ t - 2 * k * x₂ t := by
  intro ω₁ ω₂ u v x₁ x₂
  have hode1 := harmonic_oscillator_ode A₁ ω₁ φ₁ t
  have hode2 := harmonic_oscillator_ode A₂ ω₂ φ₂ t
  have hω1 : ω₁ ^ 2 = k / m := Real.sq_sqrt (div_nonneg (le_of_lt hk) (le_of_lt hm))
  have hω2 : ω₂ ^ 2 = 3 * k / m :=
    Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hm))
  have hmu : m * deriv (deriv u) t = -k * u t := by
    simp only [u]
    rw [hode1, hω1]
    field_simp [hm.ne']
  have hmv : m * deriv (deriv v) t = -3 * k * v t := by
    simp only [v]
    rw [hode2, hω2]
    field_simp [hm.ne']
  have hu : Differentiable ℝ u := by unfold u harmonicPosition; fun_prop
  have hv : Differentiable ℝ v := by unfold v harmonicPosition; fun_prop
  have hdu : Differentiable ℝ (deriv u) := by
    have hc2 : ContDiff ℝ 2 u := by unfold u harmonicPosition; fun_prop
    exact (hc2.deriv' (n := 1)).differentiable (by simp)
  have hdv : Differentiable ℝ (deriv v) := by
    have hc2 : ContDiff ℝ 2 v := by unfold v harmonicPosition; fun_prop
    exact (hc2.deriv' (n := 1)).differentiable (by simp)
  have hd1 : deriv (deriv x₁) t = deriv (deriv u) t + deriv (deriv v) t := by
    have h1 : deriv x₁ = deriv u + deriv v := by
      funext s
      show deriv (u + v) s = (deriv u + deriv v) s
      rw [deriv_add (hu.differentiableAt) (hv.differentiableAt)]
      simp only [Pi.add_apply]
    rw [h1, deriv_add hdu.differentiableAt hdv.differentiableAt]
  have hd2 : deriv (deriv x₂) t = deriv (deriv u) t - deriv (deriv v) t := by
    have h1 : deriv x₂ = deriv u - deriv v := by
      funext s
      show deriv (u - v) s = (deriv u - deriv v) s
      rw [deriv_sub (hu.differentiableAt) (hv.differentiableAt)]
      simp only [Pi.sub_apply]
    rw [h1, deriv_sub hdu.differentiableAt hdv.differentiableAt]
  constructor
  · rw [hd1]
    have hgoal : m * (deriv (deriv u) t + deriv (deriv v) t)
        = -2 * k * (u t + v t) + k * (u t - v t) := by
      have hexpand : m * (deriv (deriv u) t + deriv (deriv v) t)
          = m * deriv (deriv u) t + m * deriv (deriv v) t := by ring
      rw [hexpand, hmu, hmv]
      ring
    have hrhs : -2 * k * (u t + v t) + k * (u t - v t) = -2 * k * x₁ t + k * x₂ t := by
      simp only [x₁, x₂]
    rw [hgoal, hrhs]
  · rw [hd2]
    have hgoal : m * (deriv (deriv u) t - deriv (deriv v) t)
        = k * (u t + v t) - 2 * k * (u t - v t) := by
      have hexpand : m * (deriv (deriv u) t - deriv (deriv v) t)
          = m * deriv (deriv u) t - m * deriv (deriv v) t := by ring
      rw [hexpand, hmu, hmv]
      ring
    have hrhs : k * (u t + v t) - 2 * k * (u t - v t) = k * x₁ t - 2 * k * x₂ t := by
      simp only [x₁, x₂]
    rw [hgoal, hrhs]

end CoupledOscillators

section ForcedOscillator

/-- **Particular solution of the forced undamped oscillator away from resonance.** For the
forced equation

`m ẍ + k x = F₀ cos(Ω t)`,  with `ω² = k/m` and driving frequency away from resonance
(`Ω² ≠ ω² = k/m`),

the particular solution is

`x_p(t) = (F₀ / (m (k/m - Ω²))) cos(Ω t) = (F₀ / (k - m Ω²)) cos(Ω t)`,

verified by `m ẍ_p + k x_p = (k - mΩ²) x_p/A_p · A_p cos(Ωt) = F₀ cos(Ωt)`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 10; French, *Vibrations and
Waves*, Ch. 6–7. -/
theorem forced_oscillator_particular_solution (m k F₀ Ω : ℝ) (hm : 0 < m)
    (hΩ : Ω ^ 2 ≠ k / m) (t : ℝ) :
    m * deriv (deriv (harmonicPosition (F₀ / (k - m * Ω ^ 2)) Ω 0)) t
      + k * harmonicPosition (F₀ / (k - m * Ω ^ 2)) Ω 0 t
      = F₀ * Real.cos (Ω * t) := by
  have hne2 : k - m * Ω ^ 2 ≠ 0 := by
    have h1 : k - m * Ω ^ 2 = m * (k / m - Ω ^ 2) := by field_simp [hm.ne']
    rw [h1]
    have hne : k / m - Ω ^ 2 ≠ 0 := by
      intro h
      apply hΩ
      linarith
    exact mul_ne_zero hm.ne' hne
  have hode := harmonic_oscillator_ode (F₀ / (k - m * Ω ^ 2)) Ω 0 t
  rw [hode]
  simp only [harmonicPosition, add_zero]
  field_simp [hne2]
  ring

/-- **Amplitude formula for the forced undamped oscillator.** The particular solution
away from resonance, `x_p(t) = A cos(Ω t)` with `A = F₀ / (m(k/m - Ω²)) = F₀/(k - mΩ²)`,
has amplitude `|A| = |F₀|/|k - mΩ²|`: the displacement satisfies `|x_p(t)| ≤ |A|` for all
t, with equality attained at `t = 0` (where `cos(Ω·0) = 1`). The amplitude blows up as
`Ω → ω` — resonance. Source: Morin, *Introduction to Classical Mechanics*, Ch. 10;
French, *Vibrations and Waves*, Ch. 6–7. -/
theorem forced_oscillator_amplitude (m k F₀ Ω : ℝ) :
    let A := F₀ / (k - m * Ω ^ 2)
    let xp := harmonicPosition A Ω 0
    (∀ t, |xp t| ≤ |A|) ∧ ∃ t₀, |xp t₀| = |A| := by
  intro A xp
  constructor
  · intro t
    simp only [xp, harmonicPosition, add_zero]
    calc |A * Real.cos (Ω * t)| = |A| * |Real.cos (Ω * t)| := abs_mul A _
      _ ≤ |A| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg A)
      _ = |A| := mul_one _
  · refine ⟨0, ?_⟩
    simp only [xp, harmonicPosition]
    have h0 : Ω * 0 + 0 = 0 := by ring
    rw [h0, Real.cos_zero, mul_one]

end ForcedOscillator

section AdiabaticInvariant

/-- **Adiabatic invariant of the harmonic oscillator: the action `E/ω`.** For a harmonic
oscillator of mass `m` and constant frequency `ω ≠ 0`, the action variable

`J = E/ω = ½ m A² ω`

is constant along the motion (E the mechanical energy, `A` the amplitude). When `ω`
varies slowly — adiabatically — `J` is the adiabatic invariant of the oscillator; for
constant `ω` it is exactly conserved (it is `E/ω` with `E` conserved and `ω` fixed).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 10; Goldstein, *Classical
Mechanics*, Ch. 6; Landau & Lifshitz, *Mechanics*, §23–24 (adiabatic invariant). -/
theorem adiabatic_action_oscillator (m A ω φ : ℝ) (hω : ω ≠ 0) :
    ∀ t, harmonicEnergy m ω (harmonicPosition A ω φ t) (harmonicVelocity A ω φ t) / ω
      = m * A ^ 2 * ω / 2 := by
  intro t
  have hE : harmonicEnergy m ω (harmonicPosition A ω φ t) (harmonicVelocity A ω φ t)
      = m * ω ^ 2 / 2 * A ^ 2 := by
    simp only [harmonicEnergy, harmonicPosition, harmonicVelocity]
    calc m / 2 * (-A * ω * Real.sin (ω * t + φ)) ^ 2
          + m * ω ^ 2 / 2 * (A * Real.cos (ω * t + φ)) ^ 2
        = m * ω ^ 2 / 2 * A ^ 2
          * (Real.sin (ω * t + φ) ^ 2 + Real.cos (ω * t + φ) ^ 2) := by ring
      _ = m * ω ^ 2 / 2 * A ^ 2 := by
          rw [Real.sin_sq_add_cos_sq]
          ring
  rw [hE]
  field_simp [hω]

/-- **Phase-space area of a harmonic oscillator orbit: `Area = 2πE/ω`.** The area enclosed
by one phase-space orbit of the harmonic oscillator (the ellipse `x²/A² + p²/(mAω)² = 1`
in position–momentum space) equals

`Area = ∮ p dq = ∫₀ᵀ m ẋ² dt = 2π E / ω`,  with `E = ½ m A² ω²` and `T = 2π/ω`,

i.e. the action is `J = Area/(2π) = E/ω` (`adiabatic_action_oscillator`). Here the integral
is written with `ẋ = -Aω sin(ωt+φ)`, so `m ẋ² = m(Aω)² sin²(ωt+φ)`.
Source: Landau & Lifshitz, *Mechanics*, §23–24 (adiabatic invariant, action variables);
Goldstein, *Classical Mechanics*, Ch. 6. -/
theorem phase_space_area_oscillator (m A ω φ : ℝ) (hω : ω ≠ 0) :
    ∫ t in (0)..(2 * Real.pi / ω), m * (A * ω) ^ 2 * Real.sin (ω * t + φ) ^ 2
      = 2 * Real.pi * (m * A ^ 2 * ω ^ 2 / 2) / ω := by
  -- the sin² integral over one full period: ∫₀ᵀ sin²(ωt+φ) dt = π/ω
  have hsin : ∫ t in (0)..(2 * Real.pi / ω), Real.sin (ω * t + φ) ^ 2 = Real.pi / ω := by
    rw [intervalIntegral.integral_comp_mul_add (fun u => Real.sin u ^ 2) hω φ]
    have hT : ω * (2 * Real.pi / ω) + φ = 2 * Real.pi + φ := by field_simp [hω]
    have h0 : ω * (0 : ℝ) + φ = φ := by ring
    rw [h0, hT, integral_sin_sq]
    have hper : Real.sin (2 * Real.pi + φ) = Real.sin φ := by
      rw [add_comm]; exact Real.sin_periodic φ
    have hperc : Real.cos (2 * Real.pi + φ) = Real.cos φ := by
      rw [add_comm]; exact Real.cos_periodic φ
    rw [hper, hperc]
    simp [smul_eq_mul]
    field_simp [hω]
  -- pull out the constant m(Aω)²
  have hconst : ∫ t in (0)..(2 * Real.pi / ω), m * (A * ω) ^ 2 * Real.sin (ω * t + φ) ^ 2
      = m * (A * ω) ^ 2 * ∫ t in (0)..(2 * Real.pi / ω), Real.sin (ω * t + φ) ^ 2 := by
    rw [show (fun t => m * (A * ω) ^ 2 * Real.sin (ω * t + φ) ^ 2)
        = (fun t => (m * (A * ω) ^ 2) * Real.sin (ω * t + φ) ^ 2) from rfl,
      intervalIntegral.integral_const_mul]
  rw [hconst, hsin]
  field_simp [hω]

end AdiabaticInvariant

end PhysicsLib.ClassicalMechanics