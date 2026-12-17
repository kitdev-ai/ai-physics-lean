import Mathlib
import Physlib.Electromagnetism.Dynamics.Basic
import Physlib.SpaceAndTime.Space.Derivatives.Curl
import PhysicsLib.Electromagnetism.VectorCalculus

/-!
# Coulomb field of a point charge

The Coulomb (electrostatic) field of a point charge `q` sitting at the origin of SI-unit
3-space is
`E(x) = q / (4 π ε₀) * x / ‖x‖³`
(Griffiths, *Introduction to Electrodynamics*, 4th edn., §2.2; Jackson, *Classical
Electrodynamics*, 3rd edn., §1.3). Here `kq = q / (4 π ε₀)` is bundled as a single
parameter, so the field is `E(x) = kq • x / ‖x‖³`, valued in `EuclideanSpace ℝ (Fin 3)`
via Physlib's `Space.basis.repr`.

Away from the charge the field is divergence-free (Gauss's law with no enclosed charge)
and curl-free (it is minus the gradient of the scalar potential `φ(x) = kq / ‖x‖`).
Physlib proves the distributional statement — the divergence is a Dirac delta at the
origin (`Electromagnetism.TempDistElectromagneticPotential.threeDimPointParticle_div_electricField`);
this file gives the classical pointwise version away from the origin.

Main references:
* D. J. Griffiths, *Introduction to Electrodynamics*, 4th edn., Cambridge University
  Press, 2013, §2.2.
* J. D. Jackson, *Classical Electrodynamics*, 3rd edn., Wiley, 1998, §1.3.
-/

namespace PhysicsLib

open Electromagnetism Space

/-- The Coulomb field of a point charge at the origin of `Space 3`, with `kq` the charge
times Coulomb's constant `q / (4 π ε₀)`:
`E(x) = kq • x / ‖x‖³` (Griffiths, *Introduction to Electrodynamics*, §2.2).
At `x = 0` the field is defined to be `0` (Lean's convention for `0 ^ (negative real)`);
the theorems below exclude the origin. -/
noncomputable def coulombField (kq : ℝ) : Space 3 → EuclideanSpace ℝ (Fin 3) :=
  fun x => kq • (‖x‖ ^ (-3 : ℝ)) • basis.repr x

/-- The `b`-th Cartesian component of the Coulomb field:
`E(x) b = kq * ‖x‖ ^ (-3) * x b`. -/
@[simp]
lemma coulombField_apply (kq : ℝ) (x : Space 3) (b : Fin 3) :
    (coulombField kq x) b = kq * (‖x‖ ^ (-3 : ℝ) * x b) := by
  simp [coulombField, PiLp.smul_apply, Space.basis_repr_apply, smul_eq_mul]

/-- The partial derivative `∂[a] E_b` of the `b`-th component of the Coulomb field in the
`a`-th coordinate, at a point `x ≠ 0`:
`∂[a] E_b(x) = kq * (‖x‖ ^ (-3) * δ_ab - 3 * ‖x‖ ^ (-5) * x a * x b)`,
written out as `kq * (‖x‖ ^ (-3) * (if a = b then 1 else 0) + x b * (-3 * ‖x‖ ^ (-5) * x a))`.
This is the key computation behind Gauss's law and the curl-free property away from the
charge. -/
lemma deriv_coulombField_comp (kq : ℝ) {x : Space 3} (hx : x ≠ 0) (a b : Fin 3) :
    ∂[a] (fun y => (coulombField kq y) b) x =
      kq * (‖x‖ ^ (-3 : ℝ) * (if a = b then 1 else 0) + x b * (-3 * ‖x‖ ^ (-5 : ℝ) * x a)) := by
  have hne : (‖x‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  -- radial part: `‖y‖ ^ (-3) = (‖y‖ ^ 2) ^ (-3/2)`, differentiated via `rpow_const`
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := (-3 : ℝ) / 2) (Or.inl hne)
  have hfe : (fun y : Space 3 => (‖y‖ ^ 2) ^ ((-3 : ℝ) / 2)) = (fun y => ‖y‖ ^ (-3 : ℝ)) := by
    ext y
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y)]
    congr
    ring
  rw [hfe] at h1
  -- product of the radial part with the `b`-th coordinate, times the constant `kq`
  have h3 := (h1.mul (hasFDerivAt_coord (b := b) x)).const_smul kq
  -- the component function is definitionally the product built by the combinators
  have hfun : (fun y : Space 3 => (coulombField kq y) b) =
      kq • ((fun y => ‖y‖ ^ (-3 : ℝ)) * (fun y => y b)) := by
    ext y
    simp [coulombField, PiLp.smul_apply, Space.basis_repr_apply, smul_eq_mul, Pi.smul_apply]
  -- deterministic evaluations of the two inner products that appear
  have hb : (innerSL ℝ (basis b) : Space 3 →L[ℝ] ℝ) (basis a) =
      (if a = b then (1 : ℝ) else 0) := by
    simp only [innerSL_apply_apply]
    rw [Space.basis_inner, Space.basis_apply]
  have hxa : (innerSL ℝ x : Space 3 →L[ℝ] ℝ) (basis a) = x a := by
    simp only [innerSL_apply_apply, Space.inner_basis]
  rw [hfun, Space.deriv_eq_fderiv_basis, h3.fderiv]
  have hpow : (‖x‖ ^ 2 : ℝ) ^ ((-3 : ℝ) / 2 - 1) = ‖x‖ ^ (-5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
    congr
    ring
  simp only [IsSMulApply.smul_apply, _root_.add_apply, smul_eq_mul, two_nsmul, hb, hxa, hpow]
  split_ifs with h
  · ring
  · ring

/-- **Gauss's law away from the charge.** The Coulomb field of a point charge at the
origin is divergence-free at every point `x ≠ 0`:
`(∇ ⬝ E) x = 0`. -/
theorem coulombField_div_eq_zero (kq : ℝ) {x : Space 3} (hx : x ≠ 0) :
    (∇ ⬝ coulombField kq) x = 0 := by
  have hsum : ∑ i : Fin 3, x i * x i = ‖x‖ ^ 2 := by
    rw [← Space.inner_eq_sum, real_inner_self_eq_norm_sq]
  have hite (i : Fin 3) : (if i = i then (1 : ℝ) else 0) = 1 := by simp
  calc (∇ ⬝ coulombField kq) x
      = ∑ i : Fin 3, ∂[i] (fun y => (coulombField kq y) i) x := by
        simp only [Space.div]
    _ = ∑ i : Fin 3, kq * (‖x‖ ^ (-3 : ℝ) * (if i = i then 1 else 0)
          + x i * (-3 * ‖x‖ ^ (-5 : ℝ) * x i)) := by
        congr 1
        ext i
        rw [deriv_coulombField_comp kq hx]
    _ = ∑ i : Fin 3, (kq * ‖x‖ ^ (-3 : ℝ) + (-3 * kq * ‖x‖ ^ (-5 : ℝ)) * (x i * x i)) := by
        congr 1
        ext i
        rw [hite i]
        ring
    _ = 3 * (kq * ‖x‖ ^ (-3 : ℝ)) + (-3 * kq * ‖x‖ ^ (-5 : ℝ)) * ∑ i : Fin 3, x i * x i := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ = 3 * (kq * ‖x‖ ^ (-3 : ℝ)) + (-3 * kq * ‖x‖ ^ (-5 : ℝ)) * ‖x‖ ^ 2 := by rw [hsum]
    _ = 0 := by
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hr : ‖x‖ ^ (-5 : ℝ) * ‖x‖ ^ 2 = ‖x‖ ^ (-3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
          congr 1
          norm_num
        have h1 : 3 * (kq * ‖x‖ ^ (-3 : ℝ)) + (-3 * kq * ‖x‖ ^ (-5 : ℝ)) * ‖x‖ ^ 2 =
            3 * (kq * ‖x‖ ^ (-3 : ℝ)) - 3 * kq * (‖x‖ ^ (-5 : ℝ) * ‖x‖ ^ 2) := by ring
        rw [h1, hr]
        ring

/-- **Curl-free away from the charge.** The Coulomb field of a point charge at the origin
has zero curl at every point `x ≠ 0`: `(∇ ⨯ E) x = 0`. -/
theorem coulombField_curl_eq_zero (kq : ℝ) {x : Space 3} (hx : x ≠ 0) :
    (∇ ⨯ coulombField kq) x = 0 := by
  have hne1 : ∀ i : Fin 3, i + 1 ≠ i + 2 := by
    intro i
    fin_cases i <;> decide
  have hne2 : ∀ i : Fin 3, i + 2 ≠ i + 1 := by
    intro i
    fin_cases i <;> decide
  have hcomp (i : Fin 3) :
      (∂[i + 1] (fun y => (coulombField kq y) (i + 2)) x
        - ∂[i + 2] (fun y => (coulombField kq y) (i + 1)) x) = 0 := by
    rw [deriv_coulombField_comp kq hx, deriv_coulombField_comp kq hx]
    simp [hne1 i, hne2 i]
    ring
  simp only [Space.curl]
  ext i
  exact hcomp i

end PhysicsLib