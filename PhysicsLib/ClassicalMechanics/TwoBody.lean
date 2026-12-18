import Mathlib
import PhysicsLib.ClassicalMechanics.AngularMomentum

/-!
# Two-body reduction: the relative coordinate and the reduced mass

This file carries out the standard reduction of the classical two-body problem: two point
masses `m₁, m₂` interacting through a mutual force (`m₁ a₁ = F₁₂`, `m₂ a₂ = F₂₁ = -F₁₂`,
Newton's third law) are equivalent, for the relative coordinate `r = x₁ - x₂`, to a single
one-body problem with the **reduced mass** `μ = m₁ m₂ / (m₁ + m₂)`:

`μ r'' = F₁₂`.

Together with `PhysicsLib.ClassicalMechanics.center_of_mass_uniform_motion` (uniform motion
of the center of mass), this is the classical decoupling of the two-body problem into the
motion of the center of mass plus a one-body problem in the relative coordinate.

Source: David Morin, *Introduction to Classical Mechanics*, Chapter 5: "Momentum
Conservation, I. Collisions in One Dimension" (two-body reduction), and Chapter 9:
"Central-Force Dynamics" (relative coordinate with reduced mass).
-/

namespace PhysicsLib.ClassicalMechanics

open scoped InnerProductSpace Matrix

variable {n : ℕ}

/-- **Reduced mass** of a two-body system with masses `m₁` and `m₂`:
`μ = m₁ m₂ / (m₁ + m₂)`. Source: Morin, *Introduction to Classical Mechanics*, Ch. 5 and
Ch. 9. -/
noncomputable def reducedMass (m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂)

theorem reducedMass_pos {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < reducedMass m₁ m₂ := by
  simp only [reducedMass]
  exact div_pos (mul_pos hm₁ hm₂) (by linarith)

section RelativeCoordinate

/-- **Velocity of the relative coordinate.** If the two bodies have positions `x₁, x₂` with
velocities `v₁, v₂`, then the relative coordinate `r = x₁ - x₂` is differentiable with
velocity `v₁ - v₂`. Source: Morin, *Introduction to Classical Mechanics*, Ch. 5. -/
theorem relative_coordinate_hasDerivAt
    (x₁ x₂ v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin n))
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t) :
    ∀ t, HasDerivAt (fun s => x₁ s - x₂ s) (v₁ t - v₂ t) t :=
  fun t => (hx₁ t).sub (hx₂ t)

/-- **The two-body reduction: the relative coordinate obeys a one-body equation with the
reduced mass.** If body 1 has mass `m₁` and acceleration `a₁` under the mutual force `F₁₂`
(`m₁ a₁ = F₁₂`) and body 2 has mass `m₂ > 0` with `m₂ a₂ = F₂₁ = -F₁₂` (Newton's third
law), then for positive masses the relative acceleration `a₁ - a₂` (the acceleration of the
relative coordinate `r = x₁ - x₂`, by `relative_coordinate_hasDerivAt`) satisfies

`μ (a₁ - a₂) = F₁₂`,  `μ = m₁ m₂ / (m₁ + m₂)` the reduced mass.

This is the classical reduction of the two-body problem to a one-body problem of mass `μ`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 5 and Ch. 9. -/
theorem two_body_reduced_mass_equation (m₁ m₂ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (a₁ a₂ F₁₂ F₂₁ : ℝ → EuclideanSpace ℝ (Fin n))
    (hN₁ : ∀ t, m₁ • a₁ t = F₁₂ t) (hN₂ : ∀ t, m₂ • a₂ t = F₂₁ t)
    (hthird : ∀ t, F₂₁ t = -F₁₂ t) (t : ℝ) :
    reducedMass m₁ m₂ • (a₁ t - a₂ t) = F₁₂ t := by
  have hsum : m₁ + m₂ ≠ 0 := by linarith
  have e1 : reducedMass m₁ m₂ = (m₂ / (m₁ + m₂)) * m₁ := by
    simp only [reducedMass]; field_simp
  have e2 : reducedMass m₁ m₂ = (m₁ / (m₁ + m₂)) * m₂ := by
    simp only [reducedMass]; field_simp
  calc reducedMass m₁ m₂ • (a₁ t - a₂ t)
      = reducedMass m₁ m₂ • a₁ t - reducedMass m₁ m₂ • a₂ t := smul_sub _ _ _
    _ = ((m₂ / (m₁ + m₂)) * m₁) • a₁ t - reducedMass m₁ m₂ • a₂ t := by rw [e1]
    _ = ((m₂ / (m₁ + m₂)) * m₁) • a₁ t - ((m₁ / (m₁ + m₂)) * m₂) • a₂ t := by rw [e2]
    _ = (m₂ / (m₁ + m₂)) • (m₁ • a₁ t) - (m₁ / (m₁ + m₂)) • (m₂ • a₂ t) := by
        rw [← smul_smul, ← smul_smul]
    _ = (m₂ / (m₁ + m₂)) • F₁₂ t - (m₁ / (m₁ + m₂)) • (-F₁₂ t) := by
        rw [hN₁ t, hN₂ t, hthird t]
    _ = ((m₂ / (m₁ + m₂)) + (m₁ / (m₁ + m₂))) • F₁₂ t := by
        rw [add_smul, smul_neg, sub_neg_eq_add]
    _ = F₁₂ t := by
        have hfrac : (m₂ / (m₁ + m₂)) + (m₁ / (m₁ + m₂)) = 1 := by field_simp; ring
        rw [hfrac, one_smul]

end RelativeCoordinate

section CentralForceReduction

/-- **Reduced-mass reduction with a central force.** Two bodies of masses `m₁, m₂ > 0`
interacting through a mutual central force along the relative coordinate
`F₁₂ = f(t)·(x₁ - x₂)` (Newton's third law: `F₂₁ = -F₁₂`) reduce to the one-body
central-force problem for the relative coordinate `r = x₁ - x₂` with the reduced mass
`μ = m₁m₂/(m₁+m₂)`:

`μ (a₁ - a₂) = f(t)·(x₁ - x₂)`

(the relative acceleration is parallel to the relative coordinate — a one-body central
force). This is `two_body_reduced_mass_equation` specialized to a central force.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 5 and 9; Goldstein,
*Classical Mechanics*, §3.6. -/
theorem two_body_reduced_mass_central (m₁ m₂ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (x₁ x₂ a₁ a₂ : ℝ → EuclideanSpace ℝ (Fin 3))
    (f : ℝ → ℝ)
    (hcentral : ∀ t, m₁ • a₁ t = f t • (x₁ t - x₂ t) ∧
      m₂ • a₂ t = -(f t • (x₁ t - x₂ t))) :
    ∀ t, reducedMass m₁ m₂ • (a₁ t - a₂ t) = f t • (x₁ t - x₂ t) := by
  intro t
  exact two_body_reduced_mass_equation m₁ m₂ hm₁ hm₂ a₁ a₂
    (fun t => f t • (x₁ t - x₂ t)) (fun t => -(f t • (x₁ t - x₂ t)))
    (fun t => (hcentral t).1) (fun t => (hcentral t).2) (fun t => rfl) t

/-- **The relative angular momentum is conserved for a central two-body force.** The
relative coordinate `r = x₁ - x₂` of a two-body central-force problem obeys the one-body
central equation `μ r̈ = f·r` (`two_body_reduced_mass_central`), so by
`angularMomentum_conservation_central_force_3d_euclid` its 3D angular momentum
`r ×₃ (μ ṙ)` is conserved: the relative motion is planar (Kepler first-law setting).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 5 and 9; Goldstein,
*Classical Mechanics*, §3.6. -/
theorem relative_angular_momentum_conserved_central (m₁ m₂ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (x₁ x₂ v₁ v₂ a₁ a₂ : ℝ → EuclideanSpace ℝ (Fin 3))
    (f : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t)
    (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hcentral : ∀ t, m₁ • a₁ t = f t • (x₁ t - x₂ t) ∧
      m₂ • a₂ t = -(f t • (x₁ t - x₂ t))) :
    ∀ t₁ t₂, (x₁ t₁ - x₂ t₁) ⨯₃ (reducedMass m₁ m₂ • (v₁ t₁ - v₂ t₁))
      = (x₁ t₂ - x₂ t₂) ⨯₃ (reducedMass m₁ m₂ • (v₁ t₂ - v₂ t₂)) :=
  angularMomentum_conservation_central_force_3d_euclid (reducedMass m₁ m₂) f
    (fun t => x₁ t - x₂ t) (fun t => v₁ t - v₂ t) (fun t => a₁ t - a₂ t)
    (fun t => (hx₁ t).sub (hx₂ t)) (fun t => (hv₁ t).sub (hv₂ t))
    (two_body_reduced_mass_central m₁ m₂ hm₁ hm₂ x₁ x₂ a₁ a₂ f hcentral)

end CentralForceReduction

end PhysicsLib.ClassicalMechanics