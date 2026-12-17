import Mathlib
import Physlib.Electromagnetism.Dynamics.Basic
import Physlib.SpaceAndTime.Space.Derivatives.Curl

/-!
# Vector-calculus toolkit on `Space d`

Partial-derivative lemmas for radial fields, used by the Coulomb-field and plane-wave
results. They are stated for Physlib's coordinate derivative `Space.deriv` (`∂[i]`),
which is defined as `fderiv ℝ f x (basis i)`, and are proved with Mathlib's
Fréchet-derivative API.

Main references:
* D. J. Griffiths, *Introduction to Electrodynamics*, 4th edn., Cambridge University
  Press, 2013, §1.2–1.3 (the del operator in Cartesian coordinates).
* W. Rudin, *Principles of Mathematical Analysis*, 3rd edn., McGraw-Hill, 1976, §9.11
  (differentiation of functions of several variables).
-/

namespace PhysicsLib

open Electromagnetism Space

variable {d : ℕ}

/-- The coordinate function `y ↦ y b` on `Space d` has Fréchet derivative
`innerSL ℝ (basis b)` at every point: indeed `y b = ⟪basis b, y⟫_ℝ`. -/
lemma hasFDerivAt_coord {b : Fin d} (x : Space d) :
    HasFDerivAt (fun y : Space d => y b) (innerSL ℝ (basis b)) x := by
  have hcoord : (fun y : Space d => y b) = innerSL ℝ (basis b) := by
    ext y
    simp only [innerSL_apply_apply, Space.basis_inner]
  rw [hcoord]
  exact (innerSL ℝ (basis b)).hasFDerivAt

/-- Partial derivative of the real power `y ↦ ‖y‖ ^ p` of the norm at a point `x ≠ 0` of
`Space d`:
`∂[a] (‖·‖ ^ p) x = p * ‖x‖ ^ (p - 2) * x a`.
This is the Cartesian-component form of `∇ (‖x‖ ^ p) = p ‖x‖ ^ (p-2) x`. -/
lemma deriv_norm_rpow_of_ne {x : Space d} (hx : x ≠ 0) (p : ℝ) (a : Fin d) :
    ∂[a] (fun y : Space d => ‖y‖ ^ p) x = p * ‖x‖ ^ (p - 2) * x a := by
  have hne : (‖x‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  -- `‖y‖ ^ p = (‖y‖ ^ 2) ^ (p / 2)`, and `‖y‖ ^ 2` has the strict Fréchet derivative
  -- `2 • innerSL ℝ x` (`hasStrictFDerivAt_norm_sq`); compose with `rpow_const`.
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := p / 2) (Or.inl hne)
  have hfe : (fun y : Space d => (‖y‖ ^ 2) ^ (p / 2)) = (fun y : Space d => ‖y‖ ^ p) := by
    ext y
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y)]
    congr
    ring
  rw [hfe] at h1
  rw [Space.deriv_eq_fderiv_basis, h1.fderiv]
  have hpow : (‖x‖ ^ 2 : ℝ) ^ (p / 2 - 1) = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
    congr
    ring
  rw [hpow]
  -- evaluate the derivative at `basis a`; the scalar `2` produced by
  -- `hasStrictFDerivAt_norm_sq` is handled by `two_nsmul`/`smul_apply`.
  simp only [IsSMulApply.smul_apply, _root_.add_apply, smul_eq_mul,
    two_nsmul, innerSL_apply_apply, Space.inner_basis]
  ring

/-- Partial derivative of the norm `‖y‖` at a point `x ≠ 0` of `Space d`:
`∂[a] ‖·‖ x = x a / ‖x‖`, the `a`-th component of the unit radial vector. -/
lemma deriv_norm_of_ne {x : Space d} (hx : x ≠ 0) (a : Fin d) :
    ∂[a] (fun y : Space d => ‖y‖) x = x a / ‖x‖ := by
  have h := deriv_norm_rpow_of_ne hx 1 a
  have h1 : (fun y : Space d => ‖y‖ ^ (1 : ℝ)) = (fun y : Space d => ‖y‖) := by
    ext y
    exact Real.rpow_one _
  rw [h1] at h
  have h2 : (1 : ℝ) - 2 = (-1 : ℝ) := by norm_num
  rw [h2, Real.rpow_neg_one] at h
  -- h : ∂[a] (fun y => ‖y‖) x = 1 * ‖x‖⁻¹ * x a
  rw [h, div_eq_mul_inv]
  ring

end PhysicsLib