import Mathlib
import PhysicsLib.ClassicalMechanics.AngularMomentum
import PhysicsLib.ClassicalMechanics.Binet
import PhysicsLib.ClassicalMechanics.HarmonicOscillator

/-!
# Kepler's laws: the second law and circular inverse-square orbits

This file proves two parts of the Kepler problem for planar motion.

**Kepler's second law (equal areas).** For planar motion under a central force
`m a = f(t) x` with nonzero mass, the areal velocity
`α = ½ (x₁ v₂ - x₂ v₁) = L / (2m)` (half the angular momentum per unit mass) is constant,
and the area swept out by the radius vector between times `t₁` and `t₂` — the integral of
the areal velocity — equals `α (t₂ - t₁)`: equal time intervals sweep equal areas.

**Circular orbits and the third law.** For the inverse-square force of strength `k`,
circular orbits `x(t) = R (cos ωt, sin ωt)` exist exactly when `m ω² R³ = k`, and then the
period `T = 2π/ω` obeys `T² k = 4π² m R³` (Kepler's third law, harmonic law `T² ∝ R³`).
Since `‖x(t)‖ = R` on such an orbit, the force `F(x) = -k x / ‖x‖³` restricts to
`F(x(t)) = (-k/R³) x(t)`, so these are the circular solutions of the inverse-square problem.
The full first law (all orbits are conic sections) is left open — see TODO.md.

Source: David Morin, *Introduction to Classical Mechanics*, Chapter 9: "Central-Force
Dynamics" (Kepler's laws, reduced radial motion, circular orbits).
-/

namespace PhysicsLib.ClassicalMechanics

open Real MeasureTheory intervalIntegral

/-- **Areal velocity** of planar motion: the rate at which the radius vector sweeps out
area, `dA/dt = ½ (x₁ v₂ - x₂ v₁) = L / (2m)` for angular momentum `L = m (x₁ v₂ - x₂ v₁)`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9 ("Central-Force Dynamics"). -/
noncomputable def arealVelocity2D (x₁ x₂ v₁ v₂ : ℝ) : ℝ := (x₁ * v₂ - x₂ * v₁) / 2

section SecondLaw

/-- **Kepler's second law, differential form: the areal velocity is constant.** Planar
motion under a central force `m a₁ = f(t) x₁`, `m a₂ = f(t) x₂` with nonzero mass sweeps
area at a constant rate: `d/dt ½(x₁ v₂ - x₂ v₁) = 0`. Source: Morin, *Introduction to
Classical Mechanics*, Ch. 9. -/
theorem kepler_areal_velocity_constant (m : ℝ) (f : ℝ → ℝ)
    (x₁ x₂ v₁ v₂ a₁ a₂ : ℝ → ℝ) (hm : m ≠ 0)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hcentral : ∀ t, m * a₁ t = f t * x₁ t ∧ m * a₂ t = f t * x₂ t) :
    ∀ t₁ t₂, arealVelocity2D (x₁ t₁) (x₂ t₁) (v₁ t₁) (v₂ t₁)
      = arealVelocity2D (x₁ t₂) (x₂ t₂) (v₁ t₂) (v₂ t₂) := by
  intro t₁ t₂
  have hα : ∀ t, HasDerivAt (fun s => arealVelocity2D (x₁ s) (x₂ s) (v₁ s) (v₂ s)) 0 t := by
    intro t
    have h0 := ((hx₁ t).mul (hv₂ t) |>.sub ((hx₂ t).mul (hv₁ t))).div_const 2
    have hz : (v₁ t * v₂ t + x₁ t * a₂ t - (v₂ t * v₁ t + x₂ t * a₁ t)) / 2 = 0 := by
      have hc := hcentral t
      have h1 : m * (x₁ t * a₂ t - x₂ t * a₁ t) = 0 := by
        calc m * (x₁ t * a₂ t - x₂ t * a₁ t)
            = x₁ t * (m * a₂ t) - x₂ t * (m * a₁ t) := by ring
          _ = x₁ t * (f t * x₂ t) - x₂ t * (f t * x₁ t) := by rw [hc.2, hc.1]
          _ = 0 := by ring
      have h2 : x₁ t * a₂ t - x₂ t * a₁ t = 0 := (mul_eq_zero.mp h1).resolve_left hm
      have h3 : v₁ t * v₂ t + x₁ t * a₂ t - (v₂ t * v₁ t + x₂ t * a₁ t)
          = x₁ t * a₂ t - x₂ t * a₁ t := by ring
      rw [h3, h2]
      ring
    convert h0 using 1
    · ext s; simp [arealVelocity2D]
    · rw [hz]
  exact is_const_of_deriv_eq_zero (fun t => (hα t).differentiableAt) (fun t => (hα t).deriv) t₁ t₂

/-- **The areal velocity is half the angular momentum per unit mass**:
`½(x₁ v₂ - x₂ v₁) = L / (2m)` for `L = m(x₁ v₂ - x₂ v₁)` and `m ≠ 0`. Source: Morin,
*Introduction to Classical Mechanics*, Ch. 9. -/
theorem arealVelocity2D_eq_angularMomentum (m : ℝ) (hm : m ≠ 0) (x₁ x₂ v₁ v₂ : ℝ) :
    arealVelocity2D x₁ x₂ v₁ v₂ = angularMomentum2D m x₁ x₂ v₁ v₂ / (2 * m) := by
  simp only [arealVelocity2D, angularMomentum2D]
  field_simp

/-- **Kepler's second law (equal areas).** For planar motion under a central force with
nonzero mass, the area swept out by the radius vector between times `t₁` and `t₂` (the
integral of the areal velocity) is proportional to the elapsed time:
`∫ s in t₁..t₂, α(s) ds = α(t₁) (t₂ - t₁)` with constant `α = L/(2m)`. Equal time
intervals sweep equal areas. Source: Morin, *Introduction to Classical Mechanics*,
Ch. 9 ("Central-Force Dynamics"). -/
theorem kepler_second_law (m : ℝ) (f : ℝ → ℝ)
    (x₁ x₂ v₁ v₂ a₁ a₂ : ℝ → ℝ) (hm : m ≠ 0)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hcentral : ∀ t, m * a₁ t = f t * x₁ t ∧ m * a₂ t = f t * x₂ t)
    (t₁ t₂ : ℝ) :
    ∫ s in t₁..t₂, arealVelocity2D (x₁ s) (x₂ s) (v₁ s) (v₂ s)
      = arealVelocity2D (x₁ t₁) (x₂ t₁) (v₁ t₁) (v₂ t₁) * (t₂ - t₁) := by
  have hconst : ∀ t, arealVelocity2D (x₁ t) (x₂ t) (v₁ t) (v₂ t)
      = arealVelocity2D (x₁ t₁) (x₂ t₁) (v₁ t₁) (v₂ t₁) :=
    fun t => kepler_areal_velocity_constant m f x₁ x₂ v₁ v₂ a₁ a₂ hm hx₁ hx₂ hv₁ hv₂ hcentral t t₁
  rw [funext hconst, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

end SecondLaw

section CircularOrbits

/-- First position component of a circular orbit of radius `R` and angular velocity `ω`:
`x₁(t) = R cos(ωt)`. Source: Morin, *Introduction to Classical Mechanics*, Ch. 9. -/
noncomputable def circularOrbitX1 (R ω : ℝ) : ℝ → ℝ := fun t => R * Real.cos (ω * t)

/-- Second position component of a circular orbit: `x₂(t) = R sin(ωt)`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9. -/
noncomputable def circularOrbitX2 (R ω : ℝ) : ℝ → ℝ := fun t => R * Real.sin (ω * t)

/-- First velocity component of a circular orbit: `v₁(t) = -R ω sin(ωt)`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9. -/
noncomputable def circularOrbitV1 (R ω : ℝ) : ℝ → ℝ := fun t => -R * ω * Real.sin (ω * t)

/-- Second velocity component of a circular orbit: `v₂(t) = R ω cos(ωt)`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9. -/
noncomputable def circularOrbitV2 (R ω : ℝ) : ℝ → ℝ := fun t => R * ω * Real.cos (ω * t)

theorem circularOrbitX1_hasDerivAt (R ω t : ℝ) :
    HasDerivAt (circularOrbitX1 R ω) (circularOrbitV1 R ω t) t := by
  convert harmonic_oscillator_velocity R ω 0 t using 1
  · ext s; simp [harmonicPosition, circularOrbitX1]
  · simp [harmonicVelocity, circularOrbitV1]

theorem circularOrbitX2_hasDerivAt (R ω t : ℝ) :
    HasDerivAt (circularOrbitX2 R ω) (circularOrbitV2 R ω t) t := by
  have h1 : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    have := (hasDerivAt_id (x := t)).const_mul ω
    convert this using 1
    · ext s; simp
    · ring
  convert h1.sin.const_mul R using 1
  · ext s; simp [circularOrbitX2]
  · simp [circularOrbitV2]; ring

theorem circularOrbitV1_hasDerivAt (R ω t : ℝ) :
    HasDerivAt (circularOrbitV1 R ω) (-ω ^ 2 * circularOrbitX1 R ω t) t := by
  convert harmonic_oscillator_acceleration R ω 0 t using 1
  · ext s; simp [harmonicVelocity, circularOrbitV1]
  · simp [harmonicPosition, circularOrbitX1]

theorem circularOrbitV2_hasDerivAt (R ω t : ℝ) :
    HasDerivAt (circularOrbitV2 R ω) (-ω ^ 2 * circularOrbitX2 R ω t) t := by
  have h1 : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    have := (hasDerivAt_id (x := t)).const_mul ω
    convert this using 1
    · ext s; simp
    · ring
  convert h1.cos.const_mul (R * ω) using 1
  · ext s; simp [circularOrbitV2]
  · simp [circularOrbitX2]; ring

/-- **The orbit is a circle of radius `R`**: `x₁(t)² + x₂(t)² = R²` for all `t`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9. -/
theorem circular_orbit_radius (R ω t : ℝ) :
    circularOrbitX1 R ω t ^ 2 + circularOrbitX2 R ω t ^ 2 = R ^ 2 := by
  calc circularOrbitX1 R ω t ^ 2 + circularOrbitX2 R ω t ^ 2
      = R ^ 2 * (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) := by
        simp only [circularOrbitX1, circularOrbitX2]
        ring
    _ = R ^ 2 := by rw [add_comm, Real.sin_sq_add_cos_sq]; ring

private theorem omega_ne_zero_of_force_law (R m ω k : ℝ) (_hm : 0 < m) (hk : 0 < k)
    (hω : m * ω ^ 2 * R ^ 3 = k) : ω ≠ 0 := by
  intro h
  rw [h] at hω
  simp at hω
  linarith

/-- **Circular orbits satisfy Newton's law for the inverse-square force.** If the mass `m`,
radius `R` and strength `k` are positive and `m ω² R³ = k`, then the circular orbit
`x(t) = R (cos ωt, sin ωt)` with accelerations `a_i = -ω² x_i` obeys
`m a_i = (-k / R³) x_i`. Since `‖x(t)‖ = R` on the orbit (`circular_orbit_radius`), this
is Newton's law `m a = F` for the inverse-square central force
`F(x) = -k x / ‖x‖³` restricted to the orbit. Source: Morin, *Introduction to Classical
Mechanics*, Ch. 9. -/
theorem circular_orbit_force_law (R m ω k : ℝ) (hR : 0 < R) (_hm : 0 < m) (_hk : 0 < k)
    (hω : m * ω ^ 2 * R ^ 3 = k) :
    ∀ t, m * (-ω ^ 2 * circularOrbitX1 R ω t) = (-k / R ^ 3) * circularOrbitX1 R ω t
      ∧ m * (-ω ^ 2 * circularOrbitX2 R ω t) = (-k / R ^ 3) * circularOrbitX2 R ω t := by
  have hkey : m * ω ^ 2 = k / R ^ 3 := by
    rw [eq_div_iff (ne_of_gt (pow_pos hR 3))]
    exact hω
  intro t
  constructor
  · calc m * (-ω ^ 2 * circularOrbitX1 R ω t)
        = -(m * ω ^ 2) * circularOrbitX1 R ω t := by ring
      _ = -(k / R ^ 3) * circularOrbitX1 R ω t := by rw [hkey]
      _ = (-k / R ^ 3) * circularOrbitX1 R ω t := by ring
  · calc m * (-ω ^ 2 * circularOrbitX2 R ω t)
        = -(m * ω ^ 2) * circularOrbitX2 R ω t := by ring
      _ = -(k / R ^ 3) * circularOrbitX2 R ω t := by rw [hkey]
      _ = (-k / R ^ 3) * circularOrbitX2 R ω t := by ring

/-- **Periodicity of the circular orbit**: the orbit has period `2π/ω` in both components.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9. -/
theorem circular_orbit_periodic (R m ω k : ℝ) (_hR : 0 < R) (hm : 0 < m) (hk : 0 < k)
    (hω : m * ω ^ 2 * R ^ 3 = k) (t : ℝ) :
    circularOrbitX1 R ω (t + 2 * π / ω) = circularOrbitX1 R ω t
      ∧ circularOrbitX2 R ω (t + 2 * π / ω) = circularOrbitX2 R ω t := by
  have hω2 : ω ≠ 0 := omega_ne_zero_of_force_law R m ω k hm hk hω
  have h1 : ω * (t + 2 * π / ω) = ω * t + 2 * π := by field_simp
  constructor
  · simp only [circularOrbitX1]; rw [h1, Real.cos_add_two_pi]
  · simp only [circularOrbitX2]; rw [h1, Real.sin_add_two_pi]

/-- **Kepler's third law for circular orbits (harmonic law).** For a circular orbit of an
inverse-square force of strength `k` around mass `m` at radius `R`, the period
`T = 2π/ω` satisfies `T² k = 4π² m R³`, i.e. `T² = (4π²/k) m R³`: the square of the period
is proportional to the cube of the radius. Source: Morin, *Introduction to Classical
Mechanics*, Ch. 9. -/
theorem circular_orbit_kepler_third_law (R m ω k : ℝ) (hR : 0 < R) (hm : 0 < m) (hk : 0 < k)
    (hω : m * ω ^ 2 * R ^ 3 = k) :
    (2 * π / ω) ^ 2 * k = 4 * π ^ 2 * m * R ^ 3 := by
  have hω2 : ω ≠ 0 := omega_ne_zero_of_force_law R m ω k hm hk hω
  rw [← hω]
  field_simp
  ring

end CircularOrbits

section BinetFromNewton

/-- **Radial velocity of a planar trajectory.** If `r` is the radial distance of the
trajectory `(x₁, x₂)` (`r² = x₁² + x₂²`, `r > 0`) with radial velocity `vr`, then
`vr = (x₁ v₁ + x₂ v₂) / r`, the radial projection of the velocity.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9 ("Central-Force Dynamics"). -/
theorem radial_velocity_eq (x₁ x₂ v₁ v₂ r vr : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hr : ∀ t, HasDerivAt r (vr t) t)
    (hr2 : ∀ t, r t ^ 2 = x₁ t ^ 2 + x₂ t ^ 2) (hrpos : ∀ t, 0 < r t) (t : ℝ) :
    vr t = (x₁ t * v₁ t + x₂ t * v₂ t) / r t := by
  have hL : HasDerivAt (fun s => r s ^ 2) (2 * r t * vr t) t := by
    have h : (fun s => r s ^ 2) = (fun s => r s * r s) := by funext s; ring
    rw [h]
    convert (hr t).mul (hr t) using 1
    ring
  have hR : HasDerivAt (fun s => r s ^ 2) (2 * (x₁ t * v₁ t + x₂ t * v₂ t)) t := by
    have h : (fun s => r s ^ 2) = (fun s => x₁ s * x₁ s + x₂ s * x₂ s) := by
      funext s
      rw [hr2 s]
      ring
    rw [h]
    convert ((hx₁ t).mul (hx₁ t)).add ((hx₂ t).mul (hx₂ t)) using 1
    ring
  have heq : 2 * r t * vr t = 2 * (x₁ t * v₁ t + x₂ t * v₂ t) := hL.unique hR
  rw [eq_div_iff (ne_of_gt (hrpos t))]
  linarith

/-- **The radial (orbit) equation derived from Newton's law.** Planar motion under the
attractive inverse-square force `F = -(k/r³) x` (Newton: `m a₁ = -(k/r³) x₁`,
`m a₂ = -(k/r³) x₂`), with radial distance `r > 0` (`r² = x₁² + x₂²`), radial velocity `vr`,
and specific angular momentum `h = x₁ v₂ - x₂ v₁` (constant), satisfies the radial
equation

`r r̈ = h²/r² - k/(m r)`

(the `h²/r²` term is the centrifugal barrier from the conserved angular momentum, obtained
from the Lagrange identity `v₁² + v₂² - vr² = h²/r²`).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9 ("Central-Force Dynamics");
Goldstein, *Classical Mechanics*, §3.7. -/
theorem kepler_radial_equation (m k h : ℝ) (hm : 0 < m)
    (x₁ x₂ v₁ v₂ a₁ a₂ r vr : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hr : ∀ t, HasDerivAt r (vr t) t)
    (hr2 : ∀ t, r t ^ 2 = x₁ t ^ 2 + x₂ t ^ 2) (hrpos : ∀ t, 0 < r t)
    (hnewton : ∀ t, m * a₁ t = -(k / r t ^ 3) * x₁ t ∧
      m * a₂ t = -(k / r t ^ 3) * x₂ t)
    (hh : ∀ t, x₁ t * v₂ t - x₂ t * v₁ t = h) :
    ∀ t, r t * deriv vr t = h ^ 2 / r t ^ 2 - k / (m * r t) := by
  have hx1d : Differentiable ℝ x₁ := fun s => (hx₁ s).differentiableAt
  have hx2d : Differentiable ℝ x₂ := fun s => (hx₂ s).differentiableAt
  have hv1d : Differentiable ℝ v₁ := fun s => (hv₁ s).differentiableAt
  have hv2d : Differentiable ℝ v₂ := fun s => (hv₂ s).differentiableAt
  have hr1d : Differentiable ℝ r := fun s => (hr s).differentiableAt
  have hvr : Differentiable ℝ vr := by
    have hvrfun : vr = fun s => (x₁ s * v₁ s + x₂ s * v₂ s) / r s :=
      funext fun s => radial_velocity_eq x₁ x₂ v₁ v₂ r vr hx₁ hx₂ hr hr2 hrpos s
    rw [hvrfun]
    exact ((hx1d.mul hv1d).add (hx2d.mul hv2d)).div hr1d (fun s => ne_of_gt (hrpos s))
  intro t
  have hrne : r t ≠ 0 := ne_of_gt (hrpos t)
  -- r · vr = x₁ v₁ + x₂ v₂, differentiated
  have hrvr : ∀ s, r s * vr s = x₁ s * v₁ s + x₂ s * v₂ s := by
    intro s
    have := radial_velocity_eq x₁ x₂ v₁ v₂ r vr hx₁ hx₂ hr hr2 hrpos s
    rw [this]
    field_simp [ne_of_gt (hrpos s)]
  have hL : HasDerivAt (fun s => r s * vr s) (vr t * vr t + r t * deriv vr t) t :=
    (hr t).mul ((hvr t).hasDerivAt)
  have hR : HasDerivAt (fun s => r s * vr s)
      ((v₁ t ^ 2 + x₁ t * a₁ t) + (v₂ t ^ 2 + x₂ t * a₂ t)) t := by
    have heq : (fun s => r s * vr s) = (fun s => x₁ s * v₁ s + x₂ s * v₂ s) :=
      funext hrvr
    rw [heq]
    convert ((hx₁ t).mul (hv₁ t)).add ((hx₂ t).mul (hv₂ t)) using 1
    ring
  have heq2 : vr t * vr t + r t * deriv vr t
      = (v₁ t ^ 2 + x₁ t * a₁ t) + (v₂ t ^ 2 + x₂ t * a₂ t) := hL.unique hR
  -- Lagrange identity: v₁² + v₂² - vr² = h²/r²
  have hlag : v₁ t ^ 2 + v₂ t ^ 2 - vr t ^ 2 = h ^ 2 / r t ^ 2 := by
    have hvr' : vr t = (x₁ t * v₁ t + x₂ t * v₂ t) / r t :=
      radial_velocity_eq x₁ x₂ v₁ v₂ r vr hx₁ hx₂ hr hr2 hrpos t
    rw [hvr']
    field_simp [hrne]
    rw [hr2 t, ← hh t]
    ring
  -- Newton's law in the radial direction: x₁ a₁ + x₂ a₂ = -k/(m r)
  have hnew : x₁ t * a₁ t + x₂ t * a₂ t = -k / (m * r t) := by
    have h1 := (hnewton t).1
    have h2 := (hnewton t).2
    calc x₁ t * a₁ t + x₂ t * a₂ t
        = (x₁ t * (m * a₁ t) + x₂ t * (m * a₂ t)) / m := by
          field_simp [hm.ne']
      _ = (x₁ t * (-(k / r t ^ 3) * x₁ t) + x₂ t * (-(k / r t ^ 3) * x₂ t)) / m := by
          rw [h1, h2]
      _ = -(k / r t ^ 3) * (x₁ t ^ 2 + x₂ t ^ 2) / m := by ring
      _ = -(k / r t ^ 3) * r t ^ 2 / m := by rw [hr2 t]
      _ = -k / (m * r t) := by
          field_simp [hrne, hm.ne']
  -- assemble
  have h3 : r t * deriv vr t
      = (v₁ t ^ 2 + v₂ t ^ 2 - vr t ^ 2) + (x₁ t * a₁ t + x₂ t * a₂ t) := by
    linarith [heq2]
  rw [h3, hlag, hnew]
  ring

/-- **Binet's equation derived from Newton's law (time-domain form).** For planar motion
under the attractive inverse-square force with specific angular momentum `h ≠ 0`, the
function `u = 1/r` of the polar radius satisfies Binet's equation. Along the trajectory the
polar-angle derivative is `d/dθ = (r²/h) d/dt` (since `dθ/dt = h/r²`), so Binet's equation
`d²u/dθ² + u = k/(m h²) = m k / L²` (with total angular momentum `L = m h`) reads

`(r²/h) d/dt [(r²/h) d/dt (1/r)] + 1/r = k/(m h²)`.

Combined with `binet_solution_is_conic`, the orbit `u(θ)` is a conic section (Kepler's
first law). Source: Morin, *Introduction to Classical Mechanics*, Ch. 9
("Central-Force Dynamics"); Goldstein, *Classical Mechanics*, §3.7. -/
theorem binet_equation_from_newton (m k h : ℝ) (hm : 0 < m) (hh0 : h ≠ 0)
    (x₁ x₂ v₁ v₂ a₁ a₂ r vr : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hr : ∀ t, HasDerivAt r (vr t) t)
    (hr2 : ∀ t, r t ^ 2 = x₁ t ^ 2 + x₂ t ^ 2) (hrpos : ∀ t, 0 < r t)
    (hnewton : ∀ t, m * a₁ t = -(k / r t ^ 3) * x₁ t ∧
      m * a₂ t = -(k / r t ^ 3) * x₂ t)
    (hh : ∀ t, x₁ t * v₂ t - x₂ t * v₁ t = h) :
    ∀ t, (r t ^ 2 / h) * deriv (fun s => (r s ^ 2 / h) * deriv (fun s => 1 / r s) s) t
        + 1 / r t = k / (m * h ^ 2) := by
  have hx1d : Differentiable ℝ x₁ := fun s => (hx₁ s).differentiableAt
  have hx2d : Differentiable ℝ x₂ := fun s => (hx₂ s).differentiableAt
  have hv1d : Differentiable ℝ v₁ := fun s => (hv₁ s).differentiableAt
  have hv2d : Differentiable ℝ v₂ := fun s => (hv₂ s).differentiableAt
  have hr1d : Differentiable ℝ r := fun s => (hr s).differentiableAt
  have hvr : Differentiable ℝ vr := by
    have hvrfun : vr = fun s => (x₁ s * v₁ s + x₂ s * v₂ s) / r s :=
      funext fun s => radial_velocity_eq x₁ x₂ v₁ v₂ r vr hx₁ hx₂ hr hr2 hrpos s
    rw [hvrfun]
    exact ((hx1d.mul hv1d).add (hx2d.mul hv2d)).div hr1d (fun s => ne_of_gt (hrpos s))
  intro t
  have hrne : r t ≠ 0 := ne_of_gt (hrpos t)
  -- u = 1/r has derivative -vr/r²
  have hu : ∀ s, HasDerivAt (fun s => 1 / r s) (-vr s / r s ^ 2) s := by
    intro s
    have := (hr s).inv (ne_of_gt (hrpos s))
    convert this using 1
    · ext s; simp [one_div]
  -- the θ-derivative of u along the orbit: D_θ u = (r²/h) u' = -vr/h
  have hDu : (fun s => (r s ^ 2 / h) * deriv (fun s => 1 / r s) s) = (fun s => -vr s / h) := by
    funext s
    rw [(hu s).deriv]
    field_simp [ne_of_gt (hrpos s), hh0]
  rw [hDu]
  -- deriv of D_θ u: -r̈/h
  have hD2 : deriv (fun s => -vr s / h) t = -deriv vr t / h :=
    (((hvr t).hasDerivAt.neg).div_const h).deriv
  rw [hD2]
  -- substitute the radial equation
  have hrad : r t * deriv vr t = h ^ 2 / r t ^ 2 - k / (m * r t) :=
    kepler_radial_equation m k h hm x₁ x₂ v₁ v₂ a₁ a₂ r vr
      hx₁ hx₂ hv₁ hv₂ hr hr2 hrpos hnewton hh t
  have hsub : deriv vr t = (h ^ 2 / r t ^ 2 - k / (m * r t)) / r t := by
    rw [eq_div_iff hrne]
    linarith
  rw [hsub]
  field_simp [hrne, hh0, hm.ne']
  ring

end BinetFromNewton

section LaplaceRungeLenz

/-- **First component of the planar Laplace-Runge-Lenz vector, differentiated.** For planar
inverse-square motion with constant specific angular momentum `h = x₁v₂ - x₂v₁`, the first
component of the Laplace-Runge-Lenz (LRL) vector,

`A₁ = h v₂ - (k/m) x₁/r`,

has derivative `h a₂ - (k/m)(v₁r - x₁vr)/r²`. (The LRL vector lies in the plane of the
orbit for planar motion; this is its planar form.)
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9 ("Central-Force Dynamics");
Goldstein, *Classical Mechanics*, §3.7. -/
theorem lrl1_hasDerivAt (m k h : ℝ)
    (x₁ v₁ v₂ a₂ r vr : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hr : ∀ t, HasDerivAt r (vr t) t) (hrpos : ∀ t, 0 < r t) (t : ℝ) :
    HasDerivAt (fun t => h * v₂ t - (k / m) * (x₁ t / r t))
      (h * a₂ t - (k / m) * ((v₁ t * r t - x₁ t * vr t) / r t ^ 2)) t := by
  have h1 : HasDerivAt (fun t => h * v₂ t) (h * a₂ t) t := by
    have := (hasDerivAt_const t h).mul (hv₂ t)
    convert this using 1
    ring
  exact h1.sub (((hx₁ t).div (hr t) (ne_of_gt (hrpos t))).const_mul (k / m))

/-- **Second component of the planar Laplace-Runge-Lenz vector, differentiated.** For planar
inverse-square motion, `A₂ = -h v₁ - (k/m) x₂/r` has derivative
`-h a₁ - (k/m)(v₂r - x₂vr)/r²`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein, *Classical
Mechanics*, §3.7. -/
theorem lrl2_hasDerivAt (m k h : ℝ)
    (x₂ v₁ v₂ a₁ r vr : ℝ → ℝ)
    (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t) (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t)
    (hr : ∀ t, HasDerivAt r (vr t) t) (hrpos : ∀ t, 0 < r t) (t : ℝ) :
    HasDerivAt (fun t => -h * v₁ t - (k / m) * (x₂ t / r t))
      (-h * a₁ t - (k / m) * ((v₂ t * r t - x₂ t * vr t) / r t ^ 2)) t := by
  have h1 : HasDerivAt (fun t => -h * v₁ t) (-h * a₁ t) t := by
    have := (hasDerivAt_const t (-h)).mul (hv₁ t)
    convert this using 1
    ring
  exact h1.sub (((hx₂ t).div (hr t) (ne_of_gt (hrpos t))).const_mul (k / m))

/-- **The first LRL component is stationary on inverse-square orbits.** For planar motion
under the attractive inverse-square force with constant specific angular momentum `h`, the
first component `A₁ = h v₂ - (k/m) x₁/r` of the Laplace-Runge-Lenz vector has vanishing
derivative: the cancellations `h a₂ - (k/m)(v₁r² - x₁(x·v))/r³ = 0` combine Newton's law
(`m a₂ = -(k/r³)x₂`), the radial-velocity identity `vr = (x·v)/r`, and the Lagrange
cancellation `x₁(x·v) - h x₂ - v₁ r² = 0` (using `r² = x₁² + x₂²` and
`h = x₁v₂ - x₂v₁`).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein, *Classical
Mechanics*, §3.7. -/
theorem lrl1_deriv_eq_zero (m k h : ℝ) (hm : 0 < m)
    (x₁ x₂ v₁ v₂ a₁ a₂ r vr : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hr : ∀ t, HasDerivAt r (vr t) t)
    (hr2 : ∀ t, r t ^ 2 = x₁ t ^ 2 + x₂ t ^ 2) (hrpos : ∀ t, 0 < r t)
    (hnewton : ∀ t, m * a₁ t = -(k / r t ^ 3) * x₁ t ∧
      m * a₂ t = -(k / r t ^ 3) * x₂ t)
    (hh : ∀ t, x₁ t * v₂ t - x₂ t * v₁ t = h) :
    ∀ t, deriv (fun t => h * v₂ t - (k / m) * (x₁ t / r t)) t = 0 := by
  intro t
  have hrne : r t ≠ 0 := ne_of_gt (hrpos t)
  rw [(lrl1_hasDerivAt m k h x₁ v₁ v₂ a₂ r vr hx₁ hv₂ hr hrpos t).deriv]
  have ha2 : a₂ t = -(k / (m * r t ^ 3)) * x₂ t := by
    calc a₂ t = (m * a₂ t) / m := by field_simp [hm.ne']
      _ = (-(k / r t ^ 3) * x₂ t) / m := by rw [(hnewton t).2]
      _ = -(k / (m * r t ^ 3)) * x₂ t := by field_simp [hm.ne', hrne]
  have hvr' : vr t = (x₁ t * v₁ t + x₂ t * v₂ t) / r t :=
    radial_velocity_eq x₁ x₂ v₁ v₂ r vr hx₁ hx₂ hr hr2 hrpos t
  have hval : h * a₂ t - (k / m) * ((v₁ t * r t - x₁ t * vr t) / r t ^ 2)
      = (k / (m * r t ^ 3)) *
        (-h * x₂ t - v₁ t * r t ^ 2 + x₁ t * (x₁ t * v₁ t + x₂ t * v₂ t)) := by
    rw [ha2, hvr']
    field_simp [hrne, hm.ne']
    ring
  have hcancel : -h * x₂ t - v₁ t * r t ^ 2 + x₁ t * (x₁ t * v₁ t + x₂ t * v₂ t) = 0 := by
    rw [← hh t, hr2 t]
    ring
  rw [hval, hcancel]
  ring

/-- **The second LRL component is stationary on inverse-square orbits.** For planar motion
under the attractive inverse-square force with constant specific angular momentum `h`, the
second component `A₂ = -h v₁ - (k/m) x₂/r` of the Laplace-Runge-Lenz vector has vanishing
derivative (cancellation `h x₁ - v₂ r² + x₂(x·v) = 0`).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein, *Classical
Mechanics*, §3.7. -/
theorem lrl2_deriv_eq_zero (m k h : ℝ) (hm : 0 < m)
    (x₁ x₂ v₁ v₂ a₁ a₂ r vr : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t)
    (hr : ∀ t, HasDerivAt r (vr t) t)
    (hr2 : ∀ t, r t ^ 2 = x₁ t ^ 2 + x₂ t ^ 2) (hrpos : ∀ t, 0 < r t)
    (hnewton : ∀ t, m * a₁ t = -(k / r t ^ 3) * x₁ t ∧
      m * a₂ t = -(k / r t ^ 3) * x₂ t)
    (hh : ∀ t, x₁ t * v₂ t - x₂ t * v₁ t = h) :
    ∀ t, deriv (fun t => -h * v₁ t - (k / m) * (x₂ t / r t)) t = 0 := by
  intro t
  have hrne : r t ≠ 0 := ne_of_gt (hrpos t)
  rw [(lrl2_hasDerivAt m k h x₂ v₁ v₂ a₁ r vr hx₂ hv₁ hr hrpos t).deriv]
  have ha1 : a₁ t = -(k / (m * r t ^ 3)) * x₁ t := by
    calc a₁ t = (m * a₁ t) / m := by field_simp [hm.ne']
      _ = (-(k / r t ^ 3) * x₁ t) / m := by rw [(hnewton t).1]
      _ = -(k / (m * r t ^ 3)) * x₁ t := by field_simp [hm.ne', hrne]
  have hvr' : vr t = (x₁ t * v₁ t + x₂ t * v₂ t) / r t :=
    radial_velocity_eq x₁ x₂ v₁ v₂ r vr hx₁ hx₂ hr hr2 hrpos t
  have hval : -h * a₁ t - (k / m) * ((v₂ t * r t - x₂ t * vr t) / r t ^ 2)
      = (k / (m * r t ^ 3)) *
        (h * x₁ t - v₂ t * r t ^ 2 + x₂ t * (x₁ t * v₁ t + x₂ t * v₂ t)) := by
    rw [ha1, hvr']
    field_simp [hrne, hm.ne']
    ring
  have hcancel : h * x₁ t - v₂ t * r t ^ 2 + x₂ t * (x₁ t * v₁ t + x₂ t * v₂ t) = 0 := by
    rw [← hh t, hr2 t]
    ring
  rw [hval, hcancel]
  ring

/-- **The Laplace-Runge-Lenz vector is conserved for the inverse-square force.** For planar
motion under the attractive inverse-square force, both components of the LRL vector
`A = (h v₂ - (k/m) x₁/r, -h v₁ - (k/m) x₂/r)` take the same value at any two times: the
LRL vector is a constant of the motion (its direction fixes the orientation of the orbit's
major axis; its magnitude is `k` for the Kepler problem).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein, *Classical
Mechanics*, §3.7. -/
theorem lrl_conserved (m k h : ℝ) (hm : 0 < m)
    (x₁ x₂ v₁ v₂ a₁ a₂ r vr : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hr : ∀ t, HasDerivAt r (vr t) t)
    (hr2 : ∀ t, r t ^ 2 = x₁ t ^ 2 + x₂ t ^ 2) (hrpos : ∀ t, 0 < r t)
    (hnewton : ∀ t, m * a₁ t = -(k / r t ^ 3) * x₁ t ∧
      m * a₂ t = -(k / r t ^ 3) * x₂ t)
    (hh : ∀ t, x₁ t * v₂ t - x₂ t * v₁ t = h) :
    ∀ t₁ t₂, h * v₂ t₁ - (k / m) * (x₁ t₁ / r t₁)
        = h * v₂ t₂ - (k / m) * (x₁ t₂ / r t₂)
      ∧ -h * v₁ t₁ - (k / m) * (x₂ t₁ / r t₁)
        = -h * v₁ t₂ - (k / m) * (x₂ t₂ / r t₂) := by
  intro t₁ t₂
  constructor
  · exact is_const_of_deriv_eq_zero
      (fun t => (lrl1_hasDerivAt m k h x₁ v₁ v₂ a₂ r vr hx₁ hv₂ hr hrpos t).differentiableAt)
      (fun t => lrl1_deriv_eq_zero m k h hm x₁ x₂ v₁ v₂ a₁ a₂ r vr
        hx₁ hx₂ hv₂ hr hr2 hrpos hnewton hh t) t₁ t₂
  · exact is_const_of_deriv_eq_zero
      (fun t => (lrl2_hasDerivAt m k h x₂ v₁ v₂ a₁ r vr hx₂ hv₁ hr hrpos t).differentiableAt)
      (fun t => lrl2_deriv_eq_zero m k h hm x₁ x₂ v₁ v₂ a₁ a₂ r vr
        hx₁ hx₂ hv₁ hr hr2 hrpos hnewton hh t) t₁ t₂

end LaplaceRungeLenz
section LaplaceRungeLenz3D

/-- **Radial velocity of a 3D trajectory.** If `r` is the radial distance of the trajectory
`(x₁, x₂, x₃)` (`r² = x₁² + x₂² + x₃²`, `r > 0`) with radial velocity `vr`, then
`vr = (x₁ v₁ + x₂ v₂ + x₃ v₃) / r`. Auxiliary for the 3D Laplace-Runge-Lenz vector.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9. -/
theorem radial_velocity_eq_3d (x₁ x₂ x₃ v₁ v₂ v₃ r vr : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hx₃ : ∀ t, HasDerivAt x₃ (v₃ t) t)
    (hr : ∀ t, HasDerivAt r (vr t) t)
    (hr2 : ∀ t, r t ^ 2 = x₁ t ^ 2 + x₂ t ^ 2 + x₃ t ^ 2) (hrpos : ∀ t, 0 < r t) (t : ℝ) :
    vr t = (x₁ t * v₁ t + x₂ t * v₂ t + x₃ t * v₃ t) / r t := by
  have hL : HasDerivAt (fun s => r s ^ 2) (2 * r t * vr t) t := by
    have h : (fun s => r s ^ 2) = (fun s => r s * r s) := by funext s; ring
    rw [h]
    convert (hr t).mul (hr t) using 1
    ring
  have hR : HasDerivAt (fun s => r s ^ 2)
      (2 * (x₁ t * v₁ t + x₂ t * v₂ t + x₃ t * v₃ t)) t := by
    have h : (fun s => r s ^ 2)
        = (fun s => x₁ s * x₁ s + x₂ s * x₂ s + x₃ s * x₃ s) := by
      funext s
      rw [hr2 s]
      ring
    rw [h]
    convert (((hx₁ t).mul (hx₁ t)).add ((hx₂ t).mul (hx₂ t))).add
      ((hx₃ t).mul (hx₃ t)) using 1
    ring
  have heq : 2 * r t * vr t
      = 2 * (x₁ t * v₁ t + x₂ t * v₂ t + x₃ t * v₃ t) := hL.unique hR
  rw [eq_div_iff (ne_of_gt (hrpos t))]
  linarith

set_option linter.unusedVariables false in
/-- **First component of the 3D Laplace-Runge-Lenz vector is stationary.** For 3D motion
under the attractive inverse-square force with constant specific angular momentum
`h = x × v` (components `h₁ = x₂v₃ - x₃v₂`, `h₂ = x₃v₁ - x₁v₃`, `h₃ = x₁v₂ - x₂v₁`), the
first component of the LRL vector `A = v × h - (k/m) x/r`,

`A₁ = v₂ h₃ - v₃ h₂ - (k/m) x₁/r`,

has vanishing derivative (Newton's law + the BAC-CAB component identity
`x₂h₃ - x₃h₂ = x₁(x·v) - v₁r²`). This is the componentwise form of the 3D vector
Laplace-Runge-Lenz vector. Source: Morin, *Introduction to Classical Mechanics*, Ch. 9;
Goldstein, *Classical Mechanics*, §3.7. -/
theorem lrl3_component1_deriv_eq_zero (m k : ℝ) (hm : 0 < m) (h₁ h₂ h₃ : ℝ)
    (x₁ x₂ x₃ v₁ v₂ v₃ a₁ a₂ a₃ r vr : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hx₃ : ∀ t, HasDerivAt x₃ (v₃ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hv₃ : ∀ t, HasDerivAt v₃ (a₃ t) t)
    (hr : ∀ t, HasDerivAt r (vr t) t)
    (hr2 : ∀ t, r t ^ 2 = x₁ t ^ 2 + x₂ t ^ 2 + x₃ t ^ 2) (hrpos : ∀ t, 0 < r t)
    (hnewton : ∀ t, m * a₁ t = -(k / r t ^ 3) * x₁ t ∧
      m * a₂ t = -(k / r t ^ 3) * x₂ t ∧ m * a₃ t = -(k / r t ^ 3) * x₃ t)
    (hh1 : ∀ t, x₂ t * v₃ t - x₃ t * v₂ t = h₁)
    (hh2 : ∀ t, x₃ t * v₁ t - x₁ t * v₃ t = h₂)
    (hh3 : ∀ t, x₁ t * v₂ t - x₂ t * v₁ t = h₃) :
    ∀ t, deriv (fun t => v₂ t * h₃ - v₃ t * h₂ - (k / m) * (x₁ t / r t)) t = 0 := by
  intro t
  have hrne : r t ≠ 0 := ne_of_gt (hrpos t)
  have h1 : HasDerivAt (fun t => v₂ t * h₃ - v₃ t * h₂) (a₂ t * h₃ - a₃ t * h₂) t := by
    have := (hv₂ t).const_mul h₃ |>.sub ((hv₃ t).const_mul h₂)
    convert this using 1
    · ext s; simp only [Pi.sub_apply]; ring
    · ring
  have h2 : HasDerivAt (fun t => x₁ t / r t) ((v₁ t * r t - x₁ t * vr t) / r t ^ 2) t :=
    (hx₁ t).div (hr t) hrne
  have hA : HasDerivAt (fun t => v₂ t * h₃ - v₃ t * h₂ - (k / m) * (x₁ t / r t))
      (a₂ t * h₃ - a₃ t * h₂ - (k / m) * ((v₁ t * r t - x₁ t * vr t) / r t ^ 2)) t :=
    h1.sub (h2.const_mul (k / m))
  rw [hA.deriv]
  have ha2 : a₂ t = -(k / (m * r t ^ 3)) * x₂ t := by
    calc a₂ t = (m * a₂ t) / m := by field_simp [hm.ne']
      _ = (-(k / r t ^ 3) * x₂ t) / m := by rw [(hnewton t).2.1]
      _ = -(k / (m * r t ^ 3)) * x₂ t := by field_simp [hm.ne', hrne]
  have ha3 : a₃ t = -(k / (m * r t ^ 3)) * x₃ t := by
    calc a₃ t = (m * a₃ t) / m := by field_simp [hm.ne']
      _ = (-(k / r t ^ 3) * x₃ t) / m := by rw [(hnewton t).2.2]
      _ = -(k / (m * r t ^ 3)) * x₃ t := by field_simp [hm.ne', hrne]
  have hvr : vr t = (x₁ t * v₁ t + x₂ t * v₂ t + x₃ t * v₃ t) / r t :=
    radial_velocity_eq_3d x₁ x₂ x₃ v₁ v₂ v₃ r vr hx₁ hx₂ hx₃ hr hr2 hrpos t
  have hval : a₂ t * h₃ - a₃ t * h₂ - (k / m) * ((v₁ t * r t - x₁ t * vr t) / r t ^ 2)
      = (k / (m * r t ^ 3)) *
        (x₁ t * (x₁ t * v₁ t + x₂ t * v₂ t + x₃ t * v₃ t) - v₁ t * r t ^ 2
          - x₂ t * h₃ + x₃ t * h₂) := by
    rw [ha2, ha3, hvr]
    field_simp [hrne, hm.ne']
    ring
  have hcancel : x₁ t * (x₁ t * v₁ t + x₂ t * v₂ t + x₃ t * v₃ t) - v₁ t * r t ^ 2
      - x₂ t * h₃ + x₃ t * h₂ = 0 := by
    rw [← hh3 t, ← hh2 t, hr2 t]
    ring
  rw [hval, hcancel]
  ring

set_option linter.unusedVariables false in
/-- **Second component of the 3D LRL vector is stationary.** `A₂ = v₃ h₁ - v₁ h₃ -
(k/m) x₂/r` has vanishing derivative (cancellation `x₂(x·v) - v₂r² - x₃h₁ + x₁h₃ = 0`).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein, *Classical
Mechanics*, §3.7. -/
theorem lrl3_component2_deriv_eq_zero (m k : ℝ) (hm : 0 < m) (h₁ h₂ h₃ : ℝ)
    (x₁ x₂ x₃ v₁ v₂ v₃ a₁ a₂ a₃ r vr : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hx₃ : ∀ t, HasDerivAt x₃ (v₃ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hv₃ : ∀ t, HasDerivAt v₃ (a₃ t) t)
    (hr : ∀ t, HasDerivAt r (vr t) t)
    (hr2 : ∀ t, r t ^ 2 = x₁ t ^ 2 + x₂ t ^ 2 + x₃ t ^ 2) (hrpos : ∀ t, 0 < r t)
    (hnewton : ∀ t, m * a₁ t = -(k / r t ^ 3) * x₁ t ∧
      m * a₂ t = -(k / r t ^ 3) * x₂ t ∧ m * a₃ t = -(k / r t ^ 3) * x₃ t)
    (hh1 : ∀ t, x₂ t * v₃ t - x₃ t * v₂ t = h₁)
    (hh2 : ∀ t, x₃ t * v₁ t - x₁ t * v₃ t = h₂)
    (hh3 : ∀ t, x₁ t * v₂ t - x₂ t * v₁ t = h₃) :
    ∀ t, deriv (fun t => v₃ t * h₁ - v₁ t * h₃ - (k / m) * (x₂ t / r t)) t = 0 := by
  intro t
  have hrne : r t ≠ 0 := ne_of_gt (hrpos t)
  have h1 : HasDerivAt (fun t => v₃ t * h₁ - v₁ t * h₃) (a₃ t * h₁ - a₁ t * h₃) t := by
    have := (hv₃ t).const_mul h₁ |>.sub ((hv₁ t).const_mul h₃)
    convert this using 1
    · ext s; simp only [Pi.sub_apply]; ring
    · ring
  have h2 : HasDerivAt (fun t => x₂ t / r t) ((v₂ t * r t - x₂ t * vr t) / r t ^ 2) t :=
    (hx₂ t).div (hr t) hrne
  have hA : HasDerivAt (fun t => v₃ t * h₁ - v₁ t * h₃ - (k / m) * (x₂ t / r t))
      (a₃ t * h₁ - a₁ t * h₃ - (k / m) * ((v₂ t * r t - x₂ t * vr t) / r t ^ 2)) t :=
    h1.sub (h2.const_mul (k / m))
  rw [hA.deriv]
  have ha1 : a₁ t = -(k / (m * r t ^ 3)) * x₁ t := by
    calc a₁ t = (m * a₁ t) / m := by field_simp [hm.ne']
      _ = (-(k / r t ^ 3) * x₁ t) / m := by rw [(hnewton t).1]
      _ = -(k / (m * r t ^ 3)) * x₁ t := by field_simp [hm.ne', hrne]
  have ha3 : a₃ t = -(k / (m * r t ^ 3)) * x₃ t := by
    calc a₃ t = (m * a₃ t) / m := by field_simp [hm.ne']
      _ = (-(k / r t ^ 3) * x₃ t) / m := by rw [(hnewton t).2.2]
      _ = -(k / (m * r t ^ 3)) * x₃ t := by field_simp [hm.ne', hrne]
  have hvr : vr t = (x₁ t * v₁ t + x₂ t * v₂ t + x₃ t * v₃ t) / r t :=
    radial_velocity_eq_3d x₁ x₂ x₃ v₁ v₂ v₃ r vr hx₁ hx₂ hx₃ hr hr2 hrpos t
  have hval : a₃ t * h₁ - a₁ t * h₃ - (k / m) * ((v₂ t * r t - x₂ t * vr t) / r t ^ 2)
      = (k / (m * r t ^ 3)) *
        (x₂ t * (x₁ t * v₁ t + x₂ t * v₂ t + x₃ t * v₃ t) - v₂ t * r t ^ 2
          - x₃ t * h₁ + x₁ t * h₃) := by
    rw [ha3, ha1, hvr]
    field_simp [hrne, hm.ne']
    ring
  have hcancel : x₂ t * (x₁ t * v₁ t + x₂ t * v₂ t + x₃ t * v₃ t) - v₂ t * r t ^ 2
      - x₃ t * h₁ + x₁ t * h₃ = 0 := by
    rw [← hh1 t, ← hh3 t, hr2 t]
    ring
  rw [hval, hcancel]
  ring

set_option linter.unusedVariables false in
/-- **Third component of the 3D LRL vector is stationary.** `A₃ = v₁ h₂ - v₂ h₁ -
(k/m) x₃/r` has vanishing derivative (cancellation `x₃(x·v) - v₃r² - x₁h₂ + x₂h₁ = 0`).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein, *Classical
Mechanics*, §3.7. -/
theorem lrl3_component3_deriv_eq_zero (m k : ℝ) (hm : 0 < m) (h₁ h₂ h₃ : ℝ)
    (x₁ x₂ x₃ v₁ v₂ v₃ a₁ a₂ a₃ r vr : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hx₃ : ∀ t, HasDerivAt x₃ (v₃ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hv₃ : ∀ t, HasDerivAt v₃ (a₃ t) t)
    (hr : ∀ t, HasDerivAt r (vr t) t)
    (hr2 : ∀ t, r t ^ 2 = x₁ t ^ 2 + x₂ t ^ 2 + x₃ t ^ 2) (hrpos : ∀ t, 0 < r t)
    (hnewton : ∀ t, m * a₁ t = -(k / r t ^ 3) * x₁ t ∧
      m * a₂ t = -(k / r t ^ 3) * x₂ t ∧ m * a₃ t = -(k / r t ^ 3) * x₃ t)
    (hh1 : ∀ t, x₂ t * v₃ t - x₃ t * v₂ t = h₁)
    (hh2 : ∀ t, x₃ t * v₁ t - x₁ t * v₃ t = h₂)
    (hh3 : ∀ t, x₁ t * v₂ t - x₂ t * v₁ t = h₃) :
    ∀ t, deriv (fun t => v₁ t * h₂ - v₂ t * h₁ - (k / m) * (x₃ t / r t)) t = 0 := by
  intro t
  have hrne : r t ≠ 0 := ne_of_gt (hrpos t)
  have h1 : HasDerivAt (fun t => v₁ t * h₂ - v₂ t * h₁) (a₁ t * h₂ - a₂ t * h₁) t := by
    have := (hv₁ t).const_mul h₂ |>.sub ((hv₂ t).const_mul h₁)
    convert this using 1
    · ext s; simp only [Pi.sub_apply]; ring
    · ring
  have h2 : HasDerivAt (fun t => x₃ t / r t) ((v₃ t * r t - x₃ t * vr t) / r t ^ 2) t :=
    (hx₃ t).div (hr t) hrne
  have hA : HasDerivAt (fun t => v₁ t * h₂ - v₂ t * h₁ - (k / m) * (x₃ t / r t))
      (a₁ t * h₂ - a₂ t * h₁ - (k / m) * ((v₃ t * r t - x₃ t * vr t) / r t ^ 2)) t :=
    h1.sub (h2.const_mul (k / m))
  rw [hA.deriv]
  have ha1 : a₁ t = -(k / (m * r t ^ 3)) * x₁ t := by
    calc a₁ t = (m * a₁ t) / m := by field_simp [hm.ne']
      _ = (-(k / r t ^ 3) * x₁ t) / m := by rw [(hnewton t).1]
      _ = -(k / (m * r t ^ 3)) * x₁ t := by field_simp [hm.ne', hrne]
  have ha2 : a₂ t = -(k / (m * r t ^ 3)) * x₂ t := by
    calc a₂ t = (m * a₂ t) / m := by field_simp [hm.ne']
      _ = (-(k / r t ^ 3) * x₂ t) / m := by rw [(hnewton t).2.1]
      _ = -(k / (m * r t ^ 3)) * x₂ t := by field_simp [hm.ne', hrne]
  have hvr : vr t = (x₁ t * v₁ t + x₂ t * v₂ t + x₃ t * v₃ t) / r t :=
    radial_velocity_eq_3d x₁ x₂ x₃ v₁ v₂ v₃ r vr hx₁ hx₂ hx₃ hr hr2 hrpos t
  have hval : a₁ t * h₂ - a₂ t * h₁ - (k / m) * ((v₃ t * r t - x₃ t * vr t) / r t ^ 2)
      = (k / (m * r t ^ 3)) *
        (x₃ t * (x₁ t * v₁ t + x₂ t * v₂ t + x₃ t * v₃ t) - v₃ t * r t ^ 2
          - x₁ t * h₂ + x₂ t * h₁) := by
    rw [ha1, ha2, hvr]
    field_simp [hrne, hm.ne']
    ring
  have hcancel : x₃ t * (x₁ t * v₁ t + x₂ t * v₂ t + x₃ t * v₃ t) - v₃ t * r t ^ 2
      - x₁ t * h₂ + x₂ t * h₁ = 0 := by
    rw [← hh2 t, ← hh1 t, hr2 t]
    ring
  rw [hval, hcancel]
  ring

/-- **The 3D Laplace-Runge-Lenz vector is conserved for the inverse-square force.** All
three components `A = v × h - (k/m) x/r` of the LRL vector (written componentwise in the
standard basis, with `h = x × v` the constant specific angular momentum) take the same
value at any two times along an inverse-square orbit. Source: Morin, *Introduction to
Classical Mechanics*, Ch. 9; Goldstein, *Classical Mechanics*, §3.7. -/
theorem lrl3_conserved (m k : ℝ) (hm : 0 < m) (h₁ h₂ h₃ : ℝ)
    (x₁ x₂ x₃ v₁ v₂ v₃ a₁ a₂ a₃ r vr : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hx₃ : ∀ t, HasDerivAt x₃ (v₃ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hv₃ : ∀ t, HasDerivAt v₃ (a₃ t) t)
    (hr : ∀ t, HasDerivAt r (vr t) t)
    (hr2 : ∀ t, r t ^ 2 = x₁ t ^ 2 + x₂ t ^ 2 + x₃ t ^ 2) (hrpos : ∀ t, 0 < r t)
    (hnewton : ∀ t, m * a₁ t = -(k / r t ^ 3) * x₁ t ∧
      m * a₂ t = -(k / r t ^ 3) * x₂ t ∧ m * a₃ t = -(k / r t ^ 3) * x₃ t)
    (hh1 : ∀ t, x₂ t * v₃ t - x₃ t * v₂ t = h₁)
    (hh2 : ∀ t, x₃ t * v₁ t - x₁ t * v₃ t = h₂)
    (hh3 : ∀ t, x₁ t * v₂ t - x₂ t * v₁ t = h₃) :
    ∀ t₁ t₂, v₂ t₁ * h₃ - v₃ t₁ * h₂ - (k / m) * (x₁ t₁ / r t₁)
        = v₂ t₂ * h₃ - v₃ t₂ * h₂ - (k / m) * (x₁ t₂ / r t₂)
      ∧ v₃ t₁ * h₁ - v₁ t₁ * h₃ - (k / m) * (x₂ t₁ / r t₁)
        = v₃ t₂ * h₁ - v₁ t₂ * h₃ - (k / m) * (x₂ t₂ / r t₂)
      ∧ v₁ t₁ * h₂ - v₂ t₁ * h₁ - (k / m) * (x₃ t₁ / r t₁)
        = v₁ t₂ * h₂ - v₂ t₂ * h₁ - (k / m) * (x₃ t₂ / r t₂) := by
  intro t₁ t₂
  have hd1 : ∀ t, HasDerivAt (fun t => v₂ t * h₃ - v₃ t * h₂ - (k / m) * (x₁ t / r t))
      (a₂ t * h₃ - a₃ t * h₂ - (k / m) * ((v₁ t * r t - x₁ t * vr t) / r t ^ 2)) t := by
    intro t
    have := (((hv₂ t).const_mul h₃).sub ((hv₃ t).const_mul h₂)).sub
      (((hx₁ t).div (hr t) (ne_of_gt (hrpos t))).const_mul (k / m))
    convert this using 1
    · ext s; simp only [Pi.sub_apply, Pi.div_apply]; ring
    · ring
  have hd2 : ∀ t, HasDerivAt (fun t => v₃ t * h₁ - v₁ t * h₃ - (k / m) * (x₂ t / r t))
      (a₃ t * h₁ - a₁ t * h₃ - (k / m) * ((v₂ t * r t - x₂ t * vr t) / r t ^ 2)) t := by
    intro t
    have := (((hv₃ t).const_mul h₁).sub ((hv₁ t).const_mul h₃)).sub
      (((hx₂ t).div (hr t) (ne_of_gt (hrpos t))).const_mul (k / m))
    convert this using 1
    · ext s; simp only [Pi.sub_apply, Pi.div_apply]; ring
    · ring
  have hd3 : ∀ t, HasDerivAt (fun t => v₁ t * h₂ - v₂ t * h₁ - (k / m) * (x₃ t / r t))
      (a₁ t * h₂ - a₂ t * h₁ - (k / m) * ((v₃ t * r t - x₃ t * vr t) / r t ^ 2)) t := by
    intro t
    have := (((hv₁ t).const_mul h₂).sub ((hv₂ t).const_mul h₁)).sub
      (((hx₃ t).div (hr t) (ne_of_gt (hrpos t))).const_mul (k / m))
    convert this using 1
    · ext s; simp only [Pi.sub_apply, Pi.div_apply]; ring
    · ring
  constructor
  · exact is_const_of_deriv_eq_zero (fun t => (hd1 t).differentiableAt)
      (fun t => lrl3_component1_deriv_eq_zero m k hm h₁ h₂ h₃ x₁ x₂ x₃ v₁ v₂ v₃ a₁ a₂ a₃ r vr
        hx₁ hx₂ hx₃ hv₁ hv₂ hv₃ hr hr2 hrpos hnewton hh1 hh2 hh3 t) t₁ t₂
  · constructor
    · exact is_const_of_deriv_eq_zero (fun t => (hd2 t).differentiableAt)
        (fun t => lrl3_component2_deriv_eq_zero m k hm h₁ h₂ h₃ x₁ x₂ x₃ v₁ v₂ v₃ a₁ a₂ a₃ r vr
          hx₁ hx₂ hx₃ hv₁ hv₂ hv₃ hr hr2 hrpos hnewton hh1 hh2 hh3 t) t₁ t₂
    · exact is_const_of_deriv_eq_zero (fun t => (hd3 t).differentiableAt)
        (fun t => lrl3_component3_deriv_eq_zero m k hm h₁ h₂ h₃ x₁ x₂ x₃ v₁ v₂ v₃ a₁ a₂ a₃ r vr
          hx₁ hx₂ hx₃ hv₁ hv₂ hv₃ hr hr2 hrpos hnewton hh1 hh2 hh3 t) t₁ t₂

end LaplaceRungeLenz3D


section ThirdLawEllipse

/-- **The conic amplitude of an inverse-square orbit is the Binet constant.** If the orbit
function `u(θ) = 1/r(θ)` is the conic section `conicU A B C θ₀` (amplitude `A`, so the
semi-latus rectum is `p = 1/A`) and solves the Binet equation `u'' + u = k/(m h²)` of the
inverse-square problem with specific angular momentum `h`, then `A = k/(m h²)`. Combined
with `conicU_solves_binet` (the conic solves `u'' + u = A`), this identifies the conic's
amplitude with the Binet constant.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein, *Classical
Mechanics*, §3.7. -/
theorem kepler_conic_binet_amplitude (A B C θ₀ k m h : ℝ)
    (hbinet : ∀ θ, deriv (deriv (conicU A B C θ₀)) θ + conicU A B C θ₀ θ = k / (m * h ^ 2)) :
    A = k / (m * h ^ 2) := by
  have h1 := conicU_solves_binet A B C θ₀ 0
  have h2 := hbinet 0
  rw [← h1]
  exact h2

/-- **Orbit relation for an inverse-square conic orbit.** For an elliptical orbit with
semi-latus rectum `p`, semi-major axis `a`, semi-minor axis `b` (ellipse geometry
`b² = a p`, since `p = a(1-e²)` and `b² = a²(1-e²)`) whose Binet constant gives
`p = m h² / k` (i.e. `A = k/(m h²)` with `A = 1/p`), the specific angular momentum
satisfies

`h² = (k/m) b²/a`.

Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein, *Classical
Mechanics*, §3.7. -/
theorem kepler_orbit_relation (m k h p a b : ℝ) (hm : m ≠ 0) (hk : k ≠ 0) (hh : h ≠ 0)
    (ha : 0 < a)
    (hsem : p = m * h ^ 2 / k)
    (hb2 : b ^ 2 = a * p) :
    h ^ 2 = (k / m) * b ^ 2 / a := by
  rw [hb2]
  have h1 : (k / m) * (a * p) / a = (k / m) * p := by field_simp [ha.ne']
  rw [h1, hsem]
  field_simp [hk, hm]

/-- **Kepler's third law for elliptical orbits: `T² ∝ a³`.** For an elliptical orbit around
an attractive inverse-square center with mass parameter `k` (for Newtonian gravity,
`k = G M m`) and orbiting mass `m`, if the orbit has semi-major axis `a`, semi-minor axis
`b`, specific angular momentum `h`, and period `T`, then the areal velocity is `h/2`
(Kepler's second law), so the swept area over one period equals the ellipse area:
`T (h/2) = π a b`; together with the orbit relation `h² = (k/m) b²/a` this gives

`T² = 4π² (m/k) a³`,

i.e. the square of the period is proportional to the cube of the semi-major axis, with
universal constant `4π² m/k` (for gravity: `T² = 4π² a³/(G M)`, independent of the
orbiting mass).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein, *Classical
Mechanics*, §3.7; Newton, *Principia*, Book III, Prop. 4. -/
theorem kepler_third_law_ellipse (m k a b h T : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hh : h ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hareal : T * (h / 2) = Real.pi * a * b)
    (horbit : h ^ 2 = (k / m) * b ^ 2 / a) :
    T ^ 2 = 4 * Real.pi ^ 2 * (m / k) * a ^ 3 := by
  have hT : T = 2 * Real.pi * a * b / h := by
    rw [eq_div_iff hh]
    have h3 : T * h = 2 * (T * (h / 2)) := by ring
    rw [h3, hareal]
    ring
  rw [hT, div_pow, horbit]
  field_simp [hh, hm.ne', hk.ne', ha.ne', hb.ne']
  ring

/-- **The conic orbit relation, derived from the Binet equation and the eccentricity data.**
For a conic-section orbit `u(θ) = conicU A B C θ₀` (semi-latus rectum `p = 1/A`,
eccentricity `e = √(B² + C²)/A` as in `conic_eccentricity_form`) with semi-major axis
`a = p/(1 - e²)` and semi-minor axis satisfying `b² = a p` (ellipse geometry
`b² = a²(1-e²)`), that solves the Binet equation `u'' + u = k/(m h²)` of the
inverse-square problem with specific angular momentum `h`, the orbit relation

`h² = (k/m) b²/a`

follows from the conic data alone (via `kepler_conic_binet_amplitude`: `A = k/(m h²)`,
hence `h² = k/(mA) = (k/m)p = (k/m)b²/a`). This is the relation that
`kepler_third_law_ellipse` takes as a hypothesis.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein, *Classical
Mechanics*, §3.7. -/
theorem kepler_orbit_relation_from_conic (m k h A B C θ₀ p e a b : ℝ)
    (hm : 0 < m) (hk : 0 < k) (hh : h ≠ 0)
    (hbinet : ∀ θ, deriv (deriv (conicU A B C θ₀)) θ + conicU A B C θ₀ θ = k / (m * h ^ 2))
    (hp : p = 1 / A)
    (h1e2 : 1 - e ^ 2 ≠ 0) (ha : a = p / (1 - e ^ 2)) (hb2 : b ^ 2 = a * p) :
    h ^ 2 = (k / m) * (b ^ 2 / a) := by
  -- the Binet constant identifies the conic amplitude: A = k/(m h²)
  have hA : A = k / (m * h ^ 2) :=
    kepler_conic_binet_amplitude A B C θ₀ k m h hbinet
  -- hence h² = k/(m A) = (k/m) p
  have hApos : 0 < A := by
    rw [hA]
    positivity
  have hne : A ≠ 0 := ne_of_gt hApos
  have h2 : h ^ 2 = k / (m * A) := by
    rw [hA]
    field_simp [hh, hm.ne']
  -- b²/a = p = 1/A
  have ha0 : a ≠ 0 := by
    rw [ha, hp]
    exact div_ne_zero (div_ne_zero one_ne_zero hne) h1e2
  have hbp : b ^ 2 / a = p := by
    rw [hb2]
    field_simp [ha0]
  rw [hbp, hp, h2]
  field_simp [hne, hm.ne']

theorem kepler_third_law_ellipse_conic (m k a b h T A B C θ₀ : ℝ)
    (hm : 0 < m) (hk : 0 < k) (hh : h ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hbinet : ∀ θ, deriv (deriv (conicU A B C θ₀)) θ + conicU A B C θ₀ θ = k / (m * h ^ 2))
    (hareal : T * (h / 2) = Real.pi * a * b)
    (h1e2 : 1 - (Real.sqrt (B ^ 2 + C ^ 2) / A) ^ 2 ≠ 0)
    (ha_eq : a = (1 / A) / (1 - (Real.sqrt (B ^ 2 + C ^ 2) / A) ^ 2))
    (hb2 : b ^ 2 = a * (1 / A)) :
    T ^ 2 = 4 * Real.pi ^ 2 * (m / k) * a ^ 3 := by
  -- the orbit relation, derived from the conic data (no longer a hypothesis)
  have horbit : h ^ 2 = (k / m) * (b ^ 2 / a) :=
    kepler_orbit_relation_from_conic m k h A B C θ₀ (1 / A)
      (Real.sqrt (B ^ 2 + C ^ 2) / A) a b hm hk hh hbinet rfl h1e2 ha_eq hb2
  -- the third law algebra (as in kepler_third_law_ellipse)
  have hT : T = 2 * Real.pi * a * b / h := by
    rw [eq_div_iff hh]
    have h3 : T * h = 2 * (T * (h / 2)) := by ring
    rw [h3, hareal]
    ring
  rw [hT, div_pow, horbit]
  field_simp [hh, hm.ne', hk.ne', ha.ne', hb.ne']
  ring

end ThirdLawEllipse

section PolarAngleBinet

/-- **Time derivative of the local polar angle.** For a planar trajectory `(x₁(t), x₂(t))`
with radial distance `r² = x₁² + x₂²` staying in a half-plane `x₁ ≠ 0`, the local polar
angle

`θ(t) = arctan(x₂(t)/x₁(t))`

satisfies

`dθ/dt = h/r(t)²`,  where `h = x₁v₂ - x₂v₁` is the specific angular momentum.

This is the polar-angle kinematics underlying the θ-form of Binet's equation
`d²u/dθ² + u = k/(m h²)`: along the orbit the operators conjugate as
`d/dθ = (r²/h) d/dt`. (The reparametrisation `u(θ)` through the inverse `t(θ)` remains
open — the inverse function theorem applies where `h ≠ 0` since `dθ/dt = h/r² ≠ 0`; see
TODO.md.) Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein,
*Classical Mechanics*, §3.7. -/
theorem polar_angle_deriv (x₁ x₂ v₁ v₂ r : ℝ → ℝ) (h : ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hr2 : ∀ t, r t ^ 2 = x₁ t ^ 2 + x₂ t ^ 2) (hrpos : ∀ t, 0 < r t)
    (hx₁ne : ∀ t, x₁ t ≠ 0)
    (hh : ∀ t, x₁ t * v₂ t - x₂ t * v₁ t = h) :
    ∀ t, HasDerivAt (fun t => Real.arctan (x₂ t / x₁ t)) (h / r t ^ 2) t := by
  intro t
  have hq : HasDerivAt (fun t => x₂ t / x₁ t)
      ((v₂ t * x₁ t - x₂ t * v₁ t) / x₁ t ^ 2) t :=
    (hx₂ t).div (hx₁ t) (hx₁ne t)
  have hθ : HasDerivAt (Real.arctan ∘ fun t => x₂ t / x₁ t)
      (1 / (1 + (x₂ t / x₁ t) ^ 2) * ((v₂ t * x₁ t - x₂ t * v₁ t) / x₁ t ^ 2)) t := by
    apply HasDerivAt.comp t
    · exact Real.hasDerivAt_arctan (x₂ t / x₁ t)
    · exact hq
  have hgoal : 1 / (1 + (x₂ t / x₁ t) ^ 2) * ((v₂ t * x₁ t - x₂ t * v₁ t) / x₁ t ^ 2)
      = h / r t ^ 2 := by
    have hh' : v₂ t * x₁ t - x₂ t * v₁ t = h := by linarith [hh t]
    rw [hh']
    have hx1 : x₁ t ≠ 0 := hx₁ne t
    have hrne : r t ≠ 0 := ne_of_gt (hrpos t)
    have h1 : 1 + (x₂ t / x₁ t) ^ 2 = (x₁ t ^ 2 + x₂ t ^ 2) / x₁ t ^ 2 := by
      field_simp [hx1]
    rw [h1, hr2 t]
    field_simp [hrne, hx1]
  rw [hgoal] at hθ
  exact hθ

end PolarAngleBinet

end PhysicsLib.ClassicalMechanics