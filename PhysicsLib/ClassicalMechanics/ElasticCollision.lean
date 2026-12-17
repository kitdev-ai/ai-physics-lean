import Mathlib
import PhysicsLib.Basic

/-!
# Elastic collisions in one dimension

This file formalises the classical one-dimensional elastic collision of two point masses.
An elastic collision is one in which both total linear momentum and total kinetic energy are
conserved. Solving the two conservation laws for the post-collision velocities `u₁, u₂` in
terms of the pre-collision velocities `v₁, v₂` gives the familiar formulas implemented here as
`elasticCollisionVelocity1` and `elasticCollisionVelocity2`, together with the equivalent
characterisation of an elastic collision by reversal of the relative velocity.

Source: David Morin, *Introduction to Classical Mechanics*,
Chapter 5: "Momentum Conservation, I. Collisions in One Dimension".
-/

namespace PhysicsLib.ClassicalMechanics

open Real

/-- Velocity of body 1 after a one-dimensional elastic collision, in terms of the masses
`m₁, m₂` and the pre-collision velocities `v₁, v₂`:
`u₁ = ((m₁ - m₂) v₁ + 2 m₂ v₂) / (m₁ + m₂)`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 5. -/
noncomputable def elasticCollisionVelocity1 (m₁ m₂ v₁ v₂ : ℝ) : ℝ :=
  ((m₁ - m₂) * v₁ + 2 * m₂ * v₂) / (m₁ + m₂)

/-- Velocity of body 2 after a one-dimensional elastic collision, in terms of the masses
`m₁, m₂` and the pre-collision velocities `v₁, v₂`:
`u₂ = ((m₂ - m₁) v₂ + 2 m₁ v₁) / (m₁ + m₂)`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 5. -/
noncomputable def elasticCollisionVelocity2 (m₁ m₂ v₁ v₂ : ℝ) : ℝ :=
  ((m₂ - m₁) * v₂ + 2 * m₁ * v₁) / (m₁ + m₂)

section Basic

variable (m₁ m₂ v₁ v₂ : ℝ)

/-- **Conservation of momentum in a 1D elastic collision.** The total linear momentum after the
collision, computed with the standard collision formulas, equals the total linear momentum
before the collision. Source: Morin, *Introduction to Classical Mechanics*, Ch. 5. -/
theorem elasticCollision_momentum_conserved (hm : m₁ + m₂ ≠ 0) :
    m₁ * elasticCollisionVelocity1 m₁ m₂ v₁ v₂ + m₂ * elasticCollisionVelocity2 m₁ m₂ v₁ v₂
      = m₁ * v₁ + m₂ * v₂ := by
  simp only [elasticCollisionVelocity1, elasticCollisionVelocity2]
  field_simp
  ring

/-- **Conservation of kinetic energy in a 1D elastic collision.** The total kinetic energy after
the collision, computed with the standard collision formulas, equals the total kinetic energy
before the collision. Source: Morin, *Introduction to Classical Mechanics*, Ch. 5. -/
theorem elasticCollision_energy_conserved (hm : m₁ + m₂ ≠ 0) :
    PhysicsLib.kineticEnergy m₁ (elasticCollisionVelocity1 m₁ m₂ v₁ v₂)
      + PhysicsLib.kineticEnergy m₂ (elasticCollisionVelocity2 m₁ m₂ v₁ v₂)
    = PhysicsLib.kineticEnergy m₁ v₁ + PhysicsLib.kineticEnergy m₂ v₂ := by
  simp only [PhysicsLib.kineticEnergy, elasticCollisionVelocity1, elasticCollisionVelocity2]
  field_simp
  ring

/-- **Reversal of the relative velocity in a 1D elastic collision.** The relative velocity of
the two bodies is reversed by an elastic collision: `u₁ - u₂ = -(v₁ - v₂)`. This is the standard
equivalent characterisation of elasticity. Source: Morin, *Introduction to Classical Mechanics*,
Ch. 5. -/
theorem elasticCollision_relative_velocity_reversed (hm : m₁ + m₂ ≠ 0) :
    elasticCollisionVelocity1 m₁ m₂ v₁ v₂ - elasticCollisionVelocity2 m₁ m₂ v₁ v₂ = v₂ - v₁ := by
  simp only [elasticCollisionVelocity1, elasticCollisionVelocity2]
  field_simp
  ring

/-- **Equal-mass elastic collision: velocity exchange.** When the two colliding bodies have the
same (nonzero) mass, an elastic collision exchanges their velocities. This is the physics of
ideal billiard balls and of Newton's cradle. Source: Morin, *Introduction to Classical
Mechanics*, Ch. 5. -/
theorem elasticCollision_equal_mass_exchange (hm : m₁ ≠ 0) :
    elasticCollisionVelocity1 m₁ m₁ v₁ v₂ = v₂ ∧ elasticCollisionVelocity2 m₁ m₁ v₁ v₂ = v₁ := by
  have h2m : m₁ + m₁ ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero two_ne_zero hm
  constructor
  · simp only [elasticCollisionVelocity1]; field_simp; ring
  · simp only [elasticCollisionVelocity2]; field_simp; ring

end Basic

section Uniqueness

variable (m₁ m₂ v₁ v₂ u₁ u₂ : ℝ)

/-- **Uniqueness of the 1D elastic collision outcome.** If the post-collision velocities `u₁, u₂`
satisfy both conservation laws (momentum and kinetic energy) and the collision is non-trivial
(`(u₁, u₂) ≠ (v₁, v₂)`), then they are given by the standard collision formulas. Physically:
for positive masses, momentum plus energy conservation plus a real collision determines the
outcome uniquely. Source: Morin, *Introduction to Classical Mechanics*, Ch. 5. -/
theorem elasticCollision_formulas_unique (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hne : (u₁, u₂) ≠ (v₁, v₂))
    (hp : m₁ * u₁ + m₂ * u₂ = m₁ * v₁ + m₂ * v₂)
    (he : PhysicsLib.kineticEnergy m₁ u₁ + PhysicsLib.kineticEnergy m₂ u₂
      = PhysicsLib.kineticEnergy m₁ v₁ + PhysicsLib.kineticEnergy m₂ v₂) :
    u₁ = elasticCollisionVelocity1 m₁ m₂ v₁ v₂ ∧ u₂ = elasticCollisionVelocity2 m₁ m₂ v₁ v₂ := by
  have hsum : m₁ + m₂ ≠ 0 := ne_of_gt (add_pos hm₁ hm₂)
  -- Step 1: the relative velocity is reversed.
  have hrel : u₁ - u₂ = v₂ - v₁ := by
    -- energy conservation, written as a difference of squares
    have hE : m₁ * (u₁ - v₁) * (u₁ + v₁) + m₂ * (u₂ - v₂) * (u₂ + v₂) = 0 := by
      have h : m₁ * (u₁ - v₁) * (u₁ + v₁) + m₂ * (u₂ - v₂) * (u₂ + v₂)
          = m₁ * u₁ ^ 2 + m₂ * u₂ ^ 2 - (m₁ * v₁ ^ 2 + m₂ * v₂ ^ 2) := by ring
      rw [h]
      have he' : m₁ * u₁ ^ 2 + m₂ * u₂ ^ 2 = m₁ * v₁ ^ 2 + m₂ * v₂ ^ 2 := by
        simp only [PhysicsLib.kineticEnergy] at he
        linarith
      linarith
    -- momentum conservation: m₂ (u₂ - v₂) = -m₁ (u₁ - v₁)
    have hP : m₂ * (u₂ - v₂) = -m₁ * (u₁ - v₁) := by linarith
    have h3 : m₁ * (u₁ - v₁) * (u₁ + v₁ - (u₂ + v₂)) = 0 := by
      calc m₁ * (u₁ - v₁) * (u₁ + v₁ - (u₂ + v₂))
          = m₁ * (u₁ - v₁) * (u₁ + v₁) + m₁ * (u₁ - v₁) * (-(u₂ + v₂)) := by ring
        _ = m₁ * (u₁ - v₁) * (u₁ + v₁) + m₂ * (u₂ - v₂) * (u₂ + v₂) := by rw [hP]; ring
        _ = 0 := hE
    rcases mul_eq_zero.mp h3 with h4 | h4
    · -- m₁ * (u₁ - v₁) = 0 with m₁ ≠ 0 forces u₁ = v₁, hence u₂ = v₂: trivial collision
      have h4' : u₁ - v₁ = 0 := (mul_eq_zero.mp h4).resolve_left (ne_of_gt hm₁)
      have hsub : u₂ - v₂ = 0 := by
        rw [← mul_right_inj' (ne_of_gt hm₂)]
        linarith
      exfalso
      exact hne (Prod.ext (by linarith) (by linarith))
    · linarith
  -- Step 2: solve the linear system (momentum + reversed relative velocity).
  have hu₁ : u₁ = elasticCollisionVelocity1 m₁ m₂ v₁ v₂ := by
    have hsys : u₁ * (m₁ + m₂) = (m₁ - m₂) * v₁ + 2 * m₂ * v₂ := by
      have hu₂' : u₂ = u₁ + v₁ - v₂ := by linarith
      rw [hu₂'] at hp
      linarith
    rw [elasticCollisionVelocity1, eq_div_iff hsum]
    linarith
  have hu₂ : u₂ = elasticCollisionVelocity2 m₁ m₂ v₁ v₂ := by
    have hu₂' : u₂ = u₁ + v₁ - v₂ := by linarith
    rw [hu₂', hu₁]
    simp only [elasticCollisionVelocity1, elasticCollisionVelocity2]
    field_simp
    ring
  exact ⟨hu₁, hu₂⟩

end Uniqueness

end PhysicsLib.ClassicalMechanics