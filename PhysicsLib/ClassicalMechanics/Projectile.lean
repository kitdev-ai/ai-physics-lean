import Mathlib

/-!
# Projectile motion

This file formalises the classical projectile motion formulas for a point mass launched from
the origin with speed `v₀` at angle `θ` above the horizontal, in a uniform gravitational field
of strength `g > 0` and with no air resistance. The trajectory is
`x(t) = v₀ cos(θ) t`, `y(t) = v₀ sin(θ) t - g t² / 2`, which satisfies Newton's law with
constant downward acceleration `g`.

The recorded results are: the equations of motion (constant accelerations), the time of
flight `T = 2 v₀ sin(θ) / g` (and its uniqueness as the positive landing time), the horizontal
range `R = v₀² sin(2θ) / g`, and the maximum height `H = v₀² sin²(θ) / (2g)` attained at the
apex time `t* = v₀ sin(θ) / g`, where the vertical velocity vanishes.

Source: David Halliday, Robert Resnick, Jearl Walker, *Fundamentals of Physics*,
section "Projectile Motion" (chapter on motion in two and three dimensions).
-/

namespace PhysicsLib.ClassicalMechanics

open Real

/-- Horizontal position of a projectile launched from the origin with speed `v₀` at angle `θ`
(no air resistance): `x(t) = v₀ cos(θ) t`.
Source: Halliday–Resnick–Walker, *Fundamentals of Physics*, "Projectile Motion". -/
noncomputable def projectileX (v₀ θ : ℝ) : ℝ → ℝ := fun t => v₀ * Real.cos θ * t

/-- Vertical position of a projectile launched from the origin with speed `v₀` at angle `θ`
in a gravitational field `g`: `y(t) = v₀ sin(θ) t - g t² / 2`.
Source: Halliday–Resnick–Walker, *Fundamentals of Physics*, "Projectile Motion". -/
noncomputable def projectileY (v₀ θ g : ℝ) : ℝ → ℝ :=
  fun t => v₀ * Real.sin θ * t - g * t ^ 2 / 2

/-- Horizontal velocity of a projectile: constant, `vₓ(t) = v₀ cos(θ)`.
Source: Halliday–Resnick–Walker, *Fundamentals of Physics*, "Projectile Motion". -/
noncomputable def projectileVX (v₀ θ : ℝ) : ℝ → ℝ := fun _ => v₀ * Real.cos θ

/-- Vertical velocity of a projectile: `v_y(t) = v₀ sin(θ) - g t`.
Source: Halliday–Resnick–Walker, *Fundamentals of Physics*, "Projectile Motion". -/
noncomputable def projectileVY (v₀ θ g : ℝ) : ℝ → ℝ := fun t => v₀ * Real.sin θ - g * t

section EquationsOfMotion

variable (v₀ θ g : ℝ)

/-- The horizontal position `x(t) = v₀ cos(θ) t` has velocity `vₓ(t) = v₀ cos(θ)`.
Source: Halliday–Resnick–Walker, *Fundamentals of Physics*, "Projectile Motion". -/
theorem projectileX_hasDerivAt (v₀ θ t : ℝ) :
    HasDerivAt (projectileX v₀ θ) (projectileVX v₀ θ t) t := by
  have h := (hasDerivAt_id (x := t)).const_mul (v₀ * Real.cos θ)
  convert h using 1
  · ext s; simp only [projectileX, id]
  · simp only [projectileVX]; ring

/-- The vertical position `y(t) = v₀ sin(θ) t - g t²/2` has velocity `v_y(t) = v₀ sin(θ) - g t`.
Source: Halliday–Resnick–Walker, *Fundamentals of Physics*, "Projectile Motion". -/
theorem projectileY_hasDerivAt (v₀ θ g t : ℝ) :
    HasDerivAt (projectileY v₀ θ g) (projectileVY v₀ θ g t) t := by
  have h := (hasDerivAt_id (x := t)).const_mul (v₀ * Real.sin θ) |>.sub
    ((hasDerivAt_id (x := t)).pow 2 |>.const_mul (g / 2))
  convert h using 1
  · ext s; simp only [projectileY, Pi.sub_apply, Pi.pow_apply, id]; ring
  · simp only [projectileVY, id]; ring

/-- **Constant horizontal acceleration.** The horizontal velocity of a projectile is constant,
so the horizontal acceleration vanishes (no horizontal force).
Source: Halliday–Resnick–Walker, *Fundamentals of Physics*, "Projectile Motion". -/
theorem projectileVX_acceleration (v₀ θ t : ℝ) :
    HasDerivAt (projectileVX v₀ θ) 0 t := by
  have h : HasDerivAt (fun _ : ℝ => v₀ * Real.cos θ) 0 t :=
    hasDerivAt_const t (v₀ * Real.cos θ)
  convert h using 1
  · ext s; simp [projectileVX]

/-- **Constant vertical acceleration.** The vertical velocity of a projectile satisfies
`v_y'(t) = -g`: uniform gravity, downward. Source: Halliday–Resnick–Walker,
*Fundamentals of Physics*, "Projectile Motion". -/
theorem projectileVY_acceleration (v₀ θ g t : ℝ) :
    HasDerivAt (projectileVY v₀ θ g) (-g) t := by
  have h := ((hasDerivAt_id (x := t)).const_mul g).neg |>.add_const (v₀ * Real.sin θ)
  convert h using 1
  · ext s; simp only [projectileVY, Pi.neg_apply, id]; ring
  · ring

end EquationsOfMotion

section Flight

variable (v₀ θ g : ℝ)

/-- **Time of flight.** The projectile launched with speed `v₀` at angle `θ` returns to the
launch height `y = 0` at time `T = 2 v₀ sin(θ) / g`.
Source: Halliday–Resnick–Walker, *Fundamentals of Physics*, "Projectile Motion". -/
theorem projectile_time_of_flight (hg : g ≠ 0) :
    projectileY v₀ θ g (2 * v₀ * Real.sin θ / g) = 0 := by
  simp only [projectileY]
  field_simp
  ring

/-- **Uniqueness of the landing time.** `T = 2 v₀ sin(θ) / g` is the only positive time at
which the projectile is at the launch height. Source: Halliday–Resnick–Walker,
*Fundamentals of Physics*, "Projectile Motion". -/
theorem projectile_landing_time_unique (hg : g ≠ 0) (t : ℝ)
    (ht : projectileY v₀ θ g t = 0) (ht0 : 0 < t) :
    t = 2 * v₀ * Real.sin θ / g := by
  simp only [projectileY] at ht
  have h : t * (v₀ * Real.sin θ - g * t / 2) = 0 := by linarith
  rcases mul_eq_zero.mp h with h1 | h2
  · linarith
  · field_simp at h2 ⊢
    linarith

/-- **Range of the projectile.** The horizontal distance covered during the flight is
`R = v₀² sin(2θ) / g`. Source: Halliday–Resnick–Walker, *Fundamentals of Physics*,
"Projectile Motion". -/
theorem projectile_range (hg : g ≠ 0) :
    projectileX v₀ θ (2 * v₀ * Real.sin θ / g) = v₀ ^ 2 * Real.sin (2 * θ) / g := by
  simp only [projectileX]
  rw [Real.sin_two_mul]
  field_simp

/-- **Maximum height.** The projectile reaches its maximum height
`H = v₀² sin²(θ) / (2g)` at the apex time `t* = v₀ sin(θ) / g`.
Source: Halliday–Resnick–Walker, *Fundamentals of Physics*, "Projectile Motion". -/
theorem projectile_max_height_value (hg : g ≠ 0) :
    projectileY v₀ θ g (v₀ * Real.sin θ / g) = v₀ ^ 2 * Real.sin θ ^ 2 / (2 * g) := by
  simp only [projectileY]
  field_simp
  ring

/-- **The apex is where the vertical velocity vanishes.** At time `t* = v₀ sin(θ) / g` the
vertical velocity `v_y(t*) = v₀ sin(θ) - g t*` is zero.
Source: Halliday–Resnick–Walker, *Fundamentals of Physics*, "Projectile Motion". -/
theorem projectile_apex_velocity_zero (hg : g ≠ 0) :
    projectileVY v₀ θ g (v₀ * Real.sin θ / g) = 0 := by
  simp only [projectileVY]
  field_simp
  ring

/-- **Maximum height is attained.** For gravitational strength `g > 0`, the vertical position
never exceeds its value at the apex time `t* = v₀ sin(θ) / g`: the trajectory lies below its
maximum height `v₀² sin²(θ) / (2g)`. Source: Halliday–Resnick–Walker, *Fundamentals of
Physics*, "Projectile Motion". -/
theorem projectile_max_height_attained (hg : 0 < g) (t : ℝ) :
    projectileY v₀ θ g t ≤ projectileY v₀ θ g (v₀ * Real.sin θ / g) := by
  have hg' : g ≠ 0 := ne_of_gt hg
  have key : projectileY v₀ θ g t
      = projectileY v₀ θ g (v₀ * Real.sin θ / g) - g * (t - v₀ * Real.sin θ / g) ^ 2 / 2 := by
    simp only [projectileY]
    field_simp
    ring
  rw [key]
  have hsq : 0 ≤ g * (t - v₀ * Real.sin θ / g) ^ 2 / 2 := by positivity
  linarith

end Flight

end PhysicsLib.ClassicalMechanics