import Mathlib

/-!
# Angular momentum conservation for central forces

This file proves conservation of angular momentum for motion in a plane under a central
(radial) force — the key lemma behind the planarity of Kepler orbits and Kepler's second law.
For a particle of mass `m` with planar position `x = (x₁, x₂)` and velocity `v = (v₁, v₂)`
subject to a radial force `F = f(t) x` (Newton's law `m a = f(t) x`, as for gravity), the
angular momentum about the origin,

`L = m (x₁ v₂ - x₂ v₁)` (the z-component of `r × p`),

is conserved: `dL/dt = m (x₁ a₂ - x₂ a₁) = x₁ (m a₂) - x₂ (m a₁) = f (x₁ x₂ - x₂ x₁) = 0`.

Source: David Morin, *Introduction to Classical Mechanics*, Chapter 8: "Angular Momentum"
and Chapter 9: "Central-Force Dynamics".
-/

namespace PhysicsLib.ClassicalMechanics

open Real
open scoped Matrix

/-- Angular momentum about the origin of a particle of mass `m` moving in the plane with
position `x = (x₁, x₂)` and velocity `v = (v₁, v₂)`:
`L = m (x₁ v₂ - x₂ v₁)`, the z-component of `r × p`. Source: Morin, *Introduction to
Classical Mechanics*, Ch. 8 ("Angular Momentum"). -/
noncomputable def angularMomentum2D (m x₁ x₂ v₁ v₂ : ℝ) : ℝ := m * (x₁ * v₂ - x₂ * v₁)

/-- **Conservation of angular momentum for a central force.** A particle of mass `m` moving
in the plane under a radial force `F(t) = f(t) x` (Newton's law `m a₁ = f x₁`, `m a₂ = f x₂`,
as for a gravitational or Coulomb center) has conserved angular momentum about the origin:
`L(t) = m (x₁(t) v₂(t) - x₂(t) v₁(t))` takes the same value at any two times. This is the
statement behind Kepler's second law (equal areas in equal times) and the planarity of
Kepler orbits. Source: Morin, *Introduction to Classical Mechanics*, Ch. 8 and Ch. 9
("Central-Force Dynamics"). -/
theorem angularMomentum_conservation_central_force (m : ℝ) (f : ℝ → ℝ)
    (x₁ x₂ v₁ v₂ a₁ a₂ : ℝ → ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hcentral : ∀ t, m * a₁ t = f t * x₁ t ∧ m * a₂ t = f t * x₂ t) :
    ∀ t₁ t₂, angularMomentum2D m (x₁ t₁) (x₂ t₁) (v₁ t₁) (v₂ t₁)
      = angularMomentum2D m (x₁ t₂) (x₂ t₂) (v₁ t₂) (v₂ t₂) := by
  intro t₁ t₂
  have hL : ∀ t, HasDerivAt (fun s => angularMomentum2D m (x₁ s) (x₂ s) (v₁ s) (v₂ s)) 0 t := by
    intro t
    have h0 := ((hx₁ t).mul (hv₂ t) |>.sub ((hx₂ t).mul (hv₁ t))).const_mul m
    have hz : m * (v₁ t * v₂ t + x₁ t * a₂ t - (v₂ t * v₁ t + x₂ t * a₁ t)) = 0 := by
      have hc := hcentral t
      calc m * (v₁ t * v₂ t + x₁ t * a₂ t - (v₂ t * v₁ t + x₂ t * a₁ t))
          = m * (x₁ t * a₂ t - x₂ t * a₁ t) := by ring
        _ = x₁ t * (m * a₂ t) - x₂ t * (m * a₁ t) := by ring
        _ = x₁ t * (f t * x₂ t) - x₂ t * (f t * x₁ t) := by rw [hc.2, hc.1]
        _ = 0 := by ring
    rw [hz] at h0
    exact h0
  exact is_const_of_deriv_eq_zero
    (fun t => (hL t).differentiableAt) (fun t => (hL t).deriv) t₁ t₂

section ThreeDimensions

/-- **Component extraction for derivatives in `ℝ³`.** If `x : ℝ → Fin 3 → ℝ` is
differentiable at `t` with derivative `x'`, then each component function `t ↦ x t i` is
differentiable with derivative `x' i`. -/
private theorem hasDerivAt_component {x : ℝ → Fin 3 → ℝ} {x' : Fin 3 → ℝ} {i : Fin 3}
    {t : ℝ} (hx : HasDerivAt x x' t) : HasDerivAt (fun s => x s i) (x' i) t := by
  have h := HasFDerivAt.comp_hasDerivAt t
    (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt hx
  convert h using 1
  · ext s; simp
  · simp

/-- The three components of the cross product in `ℝ³`, explicitly:
`(p ⨯₃ q) 0 = p 1 q 2 - p 2 q 1`, `(p ⨯₃ q) 1 = p 2 q 0 - p 0 q 2`,
`(p ⨯₃ q) 2 = p 0 q 1 - p 1 q 0`. -/
private theorem cross_apply_fin3 (p q : Fin 3 → ℝ) :
    (p ⨯₃ q) 0 = p 1 * q 2 - p 2 * q 1 ∧
    (p ⨯₃ q) 1 = p 2 * q 0 - p 0 * q 2 ∧
    (p ⨯₃ q) 2 = p 0 * q 1 - p 1 * q 0 := by
  simp [cross_apply]

/-- **Conservation of angular momentum for a central force in ℝ³.** A particle of mass `m`
moving in `ℝ³` under a central force `F(t) = f(t) x(t)` (Newton's law `m a(t) = f(t) x(t)`,
the force parallel to the position vector, as for gravity) conserves its angular momentum
about the origin `L(t) = x(t) × (m v(t))`: it has the same value at any two times. In
particular `L` is constant, which forces the motion into a plane perpendicular to `L` and
is the vector-form statement behind Kepler's second law. Source: Morin, *Introduction to
Classical Mechanics*, Ch. 8 ("Angular Momentum") and Ch. 9 ("Central-Force Dynamics");
cross product from Mathlib, `LinearAlgebra/CrossProduct.lean`. -/
theorem angularMomentum_conservation_central_force_3d (m : ℝ) (f : ℝ → ℝ)
    (x v a : ℝ → Fin 3 → ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hcentral : ∀ t, m • a t = f t • x t) :
    ∀ t₁ t₂, x t₁ ⨯₃ (m • v t₁) = x t₂ ⨯₃ (m • v t₂) := by
  intro t₁ t₂
  -- componentwise derivatives and Newton's law
  have hdx (i : Fin 3) (t : ℝ) : HasDerivAt (fun s => x s i) (v t i) t :=
    hasDerivAt_component (hx t)
  have hdv (i : Fin 3) (t : ℝ) : HasDerivAt (fun s => v s i) (a t i) t :=
    hasDerivAt_component (hv t)
  have hcn (i : Fin 3) (t : ℝ) : m * a t i = f t * x t i := by
    have := congrFun (hcentral t) i
    simpa [Pi.smul_apply] using this
  -- each component pair obeys the planar central-force conservation law
  have h0 := angularMomentum_conservation_central_force m f
    (fun s => x s 0) (fun s => x s 1) (fun s => v s 0) (fun s => v s 1)
    (fun s => a s 0) (fun s => a s 1) (hdx 0) (hdx 1) (hdv 0) (hdv 1)
    (fun t => ⟨hcn 0 t, hcn 1 t⟩)
  have h1 := angularMomentum_conservation_central_force m f
    (fun s => x s 1) (fun s => x s 2) (fun s => v s 1) (fun s => v s 2)
    (fun s => a s 1) (fun s => a s 2) (hdx 1) (hdx 2) (hdv 1) (hdv 2)
    (fun t => ⟨hcn 1 t, hcn 2 t⟩)
  have h2 := angularMomentum_conservation_central_force m f
    (fun s => x s 2) (fun s => x s 0) (fun s => v s 2) (fun s => v s 0)
    (fun s => a s 2) (fun s => a s 0) (hdx 2) (hdx 0) (hdv 2) (hdv 0)
    (fun t => ⟨hcn 2 t, hcn 0 t⟩)
  -- compare components
  have h0' := h0 t₁ t₂
  have h1' := h1 t₁ t₂
  have h2' := h2 t₁ t₂
  simp only [angularMomentum2D] at h0' h1' h2'
  have e0 : (x t₁ ⨯₃ (m • v t₁)) 0 = (x t₂ ⨯₃ (m • v t₂)) 0 := by
    have ca₁ := (cross_apply_fin3 (x t₁) (m • v t₁)).1
    have ca₂ := (cross_apply_fin3 (x t₂) (m • v t₂)).1
    simp only [Pi.smul_apply, smul_eq_mul] at ca₁ ca₂
    rw [ca₁, ca₂]
    linear_combination h1'
  have e1 : (x t₁ ⨯₃ (m • v t₁)) 1 = (x t₂ ⨯₃ (m • v t₂)) 1 := by
    have ca₁ := (cross_apply_fin3 (x t₁) (m • v t₁)).2.1
    have ca₂ := (cross_apply_fin3 (x t₂) (m • v t₂)).2.1
    simp only [Pi.smul_apply, smul_eq_mul] at ca₁ ca₂
    rw [ca₁, ca₂]
    linear_combination h2'
  have e2 : (x t₁ ⨯₃ (m • v t₁)) 2 = (x t₂ ⨯₃ (m • v t₂)) 2 := by
    have ca₁ := (cross_apply_fin3 (x t₁) (m • v t₁)).2.2
    have ca₂ := (cross_apply_fin3 (x t₂) (m • v t₂)).2.2
    simp only [Pi.smul_apply, smul_eq_mul] at ca₁ ca₂
    rw [ca₁, ca₂]
    linear_combination h0'
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

end ThreeDimensions

end PhysicsLib.ClassicalMechanics