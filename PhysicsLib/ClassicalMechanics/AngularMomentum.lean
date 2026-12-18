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
open scoped Matrix Gradient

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

section ThreeDimensionsEuclidean

/-- **Component extraction for derivatives of `EuclideanSpace`-valued curves.** If
`x : ℝ → EuclideanSpace ℝ (Fin 3)` is differentiable at `t` with derivative `x'`, then each
component function `t ↦ x t i` is differentiable with derivative `x' i` (via
`PiLp.proj`). -/
private theorem hasDerivAt_component_euclid {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {x' : EuclideanSpace ℝ (Fin 3)} {i : Fin 3} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => x s i) (x' i) t := by
  have h := HasFDerivAt.comp_hasDerivAt t
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt hx
  convert h using 1
  · ext s; simp
  · simp

/-- The three components of the cross product on `EuclideanSpace ℝ (Fin 3)`, explicitly:
`(p ⨯₃ q) 0 = p 1 q 2 - p 2 q 1`, `(p ⨯₃ q) 1 = p 2 q 0 - p 0 q 2`,
`(p ⨯₃ q) 2 = p 0 q 1 - p 1 q 0`. -/
private theorem cross_apply_fin3_euclid (p q : EuclideanSpace ℝ (Fin 3)) :
    (p ⨯₃ q) 0 = p 1 * q 2 - p 2 * q 1 ∧
    (p ⨯₃ q) 1 = p 2 * q 0 - p 0 * q 2 ∧
    (p ⨯₃ q) 2 = p 0 * q 1 - p 1 * q 0 := by
  simp [cross_apply]

/-- **Conservation of angular momentum for a central force in ℝ³ (EuclideanSpace form).**
The same statement as `angularMomentum_conservation_central_force_3d`, for trajectories
valued in `EuclideanSpace ℝ (Fin 3)` (with the L² norm): a particle of mass `m` under a
central force `m a(t) = f(t) x(t)` conserves its angular momentum `L(t) = x(t) × (m v(t))`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 8 ("Angular Momentum") and
Ch. 9 ("Central-Force Dynamics"). -/
theorem angularMomentum_conservation_central_force_3d_euclid (m : ℝ) (f : ℝ → ℝ)
    (x v a : ℝ → EuclideanSpace ℝ (Fin 3))
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hcentral : ∀ t, m • a t = f t • x t) :
    ∀ t₁ t₂, x t₁ ⨯₃ (m • v t₁) = x t₂ ⨯₃ (m • v t₂) := by
  intro t₁ t₂
  -- componentwise derivatives and Newton's law
  have hdx (i : Fin 3) (t : ℝ) : HasDerivAt (fun s => x s i) (v t i) t :=
    hasDerivAt_component_euclid (hx t)
  have hdv (i : Fin 3) (t : ℝ) : HasDerivAt (fun s => v s i) (a t i) t :=
    hasDerivAt_component_euclid (hv t)
  have hcn (i : Fin 3) (t : ℝ) : m * a t i = f t * x t i := by
    have := congrArg (fun w => w i) (hcentral t)
    simpa using this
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
  -- beta-reduced componentwise conservation laws
  have h0' : angularMomentum2D m (x t₁ 0) (x t₁ 1) (v t₁ 0) (v t₁ 1)
      = angularMomentum2D m (x t₂ 0) (x t₂ 1) (v t₂ 0) (v t₂ 1) := h0 t₁ t₂
  have h1' : angularMomentum2D m (x t₁ 1) (x t₁ 2) (v t₁ 1) (v t₁ 2)
      = angularMomentum2D m (x t₂ 1) (x t₂ 2) (v t₂ 1) (v t₂ 2) := h1 t₁ t₂
  have h2' : angularMomentum2D m (x t₁ 2) (x t₁ 0) (v t₁ 2) (v t₁ 0)
      = angularMomentum2D m (x t₂ 2) (x t₂ 0) (v t₂ 2) (v t₂ 0) := h2 t₁ t₂
  -- each cross-product component equals the corresponding planar angular momentum
  have e0 (s : ℝ) : (x s ⨯₃ (m • v s)) 0
      = angularMomentum2D m (x s 1) (x s 2) (v s 1) (v s 2) := by
    simp [cross_apply, angularMomentum2D, smul_eq_mul]
  have e1 (s : ℝ) : (x s ⨯₃ (m • v s)) 1
      = angularMomentum2D m (x s 2) (x s 0) (v s 2) (v s 0) := by
    simp [cross_apply, angularMomentum2D, smul_eq_mul]
  have e2 (s : ℝ) : (x s ⨯₃ (m • v s)) 2
      = angularMomentum2D m (x s 0) (x s 1) (v s 0) (v s 1) := by
    simp [cross_apply, angularMomentum2D, smul_eq_mul]
  -- compare components
  funext i
  fin_cases i
  · show (x t₁ ⨯₃ (m • v t₁)) 0 = (x t₂ ⨯₃ (m • v t₂)) 0
    rw [e0 t₁, h1', ← e0 t₂]
  · show (x t₁ ⨯₃ (m • v t₁)) 1 = (x t₂ ⨯₃ (m • v t₂)) 1
    rw [e1 t₁, h2', ← e1 t₂]
  · show (x t₁ ⨯₃ (m • v t₁)) 2 = (x t₂ ⨯₃ (m • v t₂)) 2
    rw [e2 t₁, h0', ← e2 t₂]

end ThreeDimensionsEuclidean

section InverseSquare

/-- **The vector inverse-square force field** (Newtonian gravity / Coulomb force with
strength `k`): `F(x) = -(k / ‖x‖³) x`, a central force of magnitude `k/‖x‖²` directed along
the radius. At `x = 0` the field is `0` (Lean's convention for division by zero).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9 ("Central-Force Dynamics");
cf. the Coulomb field in `PhysicsLib/Electromagnetism/Coulomb.lean`. -/
noncomputable def invSquareForce (k : ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun x => -(k / ‖x‖ ^ 3) • x

theorem invSquareForce_apply (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    invSquareForce k x = -(k / ‖x‖ ^ 3) • x := rfl

/-- **Conservation of angular momentum under the inverse-square force.** A particle of mass
`m` moving in `ℝ³` under the inverse-square central force `F(x) = -(k/‖x‖³) x` (Newton's
law `m a(t) = invSquareForce k (x t)`) conserves its angular momentum about the origin
`L(t) = x(t) × (m v(t))`: it has the same value at any two times. This is the flagship
instance of central-force angular momentum conservation (planarity of the orbit and Kepler's
second law follow). Source: Morin, *Introduction to Classical Mechanics*, Ch. 8 and
Ch. 9 ("Central-Force Dynamics"). -/
theorem angularMomentum_conservation_invSquare (k m : ℝ)
    (x v a : ℝ → EuclideanSpace ℝ (Fin 3))
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hnewton : ∀ t, m • a t = invSquareForce k (x t)) :
    ∀ t₁ t₂, x t₁ ⨯₃ (m • v t₁) = x t₂ ⨯₃ (m • v t₂) :=
  angularMomentum_conservation_central_force_3d_euclid m (fun t => -(k / ‖x t‖ ^ 3)) x v a
    hx hv (fun t => hnewton t)

end InverseSquare

section Conservative

/-- **The Newtonian/Coulomb potential energy** of the inverse-square force of strength
`k`: `V(x) = -k/‖x‖` (the force is `F = -∇V` away from the origin, see
`invSquarePotential_grad`). Source: Morin, *Introduction to Classical Mechanics*,
Ch. 9 ("Central-Force Dynamics"); Goldstein, *Classical Mechanics*, §2.2. -/
noncomputable def invSquarePotential {E : Type*} [NormedAddCommGroup E] (k : ℝ) : E → ℝ :=
  fun x => -k / ‖x‖

/-- **The inverse-square force is conservative away from the origin**: the potential energy
of the inverse-square force is `V(x) = -k/‖x‖`, and its gradient is
`∇V(x) = (k/‖x‖³) x`, i.e. `F(x) = -(k/‖x‖³) x = -∇V(x)` (see
`invSquareForce_eq_neg_grad_potential`). The proof is the chain rule through
`‖y‖⁻¹ = (‖y‖²)^(-1/2)` and `hasStrictFDerivAt_norm_sq`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein, *Classical
Mechanics*, §2.2. -/
theorem invSquarePotential_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (k : ℝ) (x : E) (hx : x ≠ 0) :
    ∇ (invSquarePotential k) x = (k / ‖x‖ ^ 3) • x := by
  have hne : (‖x‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  -- ‖y‖⁻¹ = (‖y‖²)^(-1/2); chain rule via rpow_const on hasStrictFDerivAt_norm_sq
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := (-1:ℝ)/2) (Or.inl hne)
  have h2 := h1.const_smul (-k)
  -- the function: -k • (‖y‖²)^(-1/2) = -k / ‖y‖
  have hfe : (fun y : E => -k • (‖y‖ ^ 2) ^ ((-1:ℝ)/2)) = invSquarePotential k := by
    funext y
    have h1 : (‖y‖ ^ 2 : ℝ) ^ ((-1:ℝ)/2) = ‖y‖ ^ (-1:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y)]
      congr 1
      ring
    rw [invSquarePotential, smul_eq_mul, h1, Real.rpow_neg_one, div_eq_mul_inv]
  -- the derivative: matches `InnerProductSpace.toDual ℝ E ((k/‖x‖³) • x)`
  have h3 : HasFDerivAt (invSquarePotential k)
      (InnerProductSpace.toDual ℝ E ((k / ‖x‖ ^ 3) • x)) x := by
    convert h2 using 1
    · exact hfe.symm
    · ext y
      simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
        smul_apply, smul_eq_mul, innerSL_apply_apply]
      have hpow : (‖x‖ ^ 2 : ℝ) ^ (-1 / 2 - 1 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
        have h1 : (‖x‖ ^ 2 : ℝ) ^ (-1 / 2 - 1 : ℝ) = ‖x‖ ^ (-3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
          congr 1
          ring
        rw [h1]
        have hcast : (-3 : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
        rw [hcast, Real.rpow_neg (by positivity), Real.rpow_natCast]
      rw [hpow]
      field_simp [norm_ne_zero_iff.mpr hx]
      ring
  -- gradient from the Fréchet derivative
  have h4 : HasGradientAt (invSquarePotential k) ((k / ‖x‖ ^ 3) • x) x := by
    have := hasFDerivAt_iff_hasGradientAt.mp h3
    rwa [LinearIsometryEquiv.symm_apply_apply] at this
  exact h4.gradient

/-- **The inverse-square force is the negative gradient of its potential away from the
origin**: `invSquareForce k x = -∇V(x)` with `V(x) = -k/‖x‖`, for `x ≠ 0`. This is the
conservativeness of the Newtonian gravity / Coulomb force.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein, *Classical
Mechanics*, §2.2. -/
theorem invSquareForce_eq_neg_grad_potential (k : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ≠ 0) :
    invSquareForce k x = -∇ (invSquarePotential k) x := by
  rw [invSquareForce_apply, invSquarePotential_grad k x hx, neg_smul]

end Conservative

end PhysicsLib.ClassicalMechanics