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

end PhysicsLib.ClassicalMechanics