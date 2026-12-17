import Mathlib
import PhysicsLib.QuantumMechanics.DensityMatrix

/-!
# Unitary time evolution

The evolution of a closed quantum system is given by a unitary operator, acting on density
matrices as `ρ ↦ U ρ Uᴴ` (N&C Postulate 3, Eq. (2.158)). This file proves that unitary
conjugation preserves:

* the trace (`unitaryConj_trace`),
* Hermiticity (`unitaryConj_isHermitian`),
* positive semidefiniteness (`unitaryConj_posSemidef`), hence the density-matrix property
  (`unitaryConj_isDensityMatrix`),
* the purity (`unitaryConj_purity`).

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*,
Cambridge University Press (2010), §2.4, Postulate 3 / Eq. (2.158).
-/

open Matrix

open scoped ComplexOrder

namespace PhysicsLib.QuantumMechanics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The evolution of the state `ρ` by the unitary `U`: `U ρ Uᴴ`.
Source: Nielsen & Chuang, QCI (2010), Eq. (2.158). -/
def unitaryConj (U : Matrix.unitaryGroup n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (U : Matrix n n ℂ) * ρ * star (U : Matrix n n ℂ)

theorem unitaryConj_trace (U : Matrix.unitaryGroup n ℂ) (ρ : Matrix n n ℂ) :
    (unitaryConj U ρ).trace = ρ.trace := by
  have hUU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  simp only [unitaryConj]
  rw [Matrix.trace_mul_cycle, hUU, one_mul]

theorem unitaryConj_isHermitian (U : Matrix.unitaryGroup n ℂ) {ρ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) : (unitaryConj U ρ).IsHermitian := by
  have hrw : ρᴴ = ρ := hρ
  have hUU : (star (U : Matrix n n ℂ))ᴴ = (U : Matrix n n ℂ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  simp only [unitaryConj, Matrix.IsHermitian]
  calc ((U : Matrix n n ℂ) * ρ * star (U : Matrix n n ℂ))ᴴ
      = (star (U : Matrix n n ℂ))ᴴ * ((U : Matrix n n ℂ) * ρ)ᴴ := by
        rw [Matrix.conjTranspose_mul]
    _ = (star (U : Matrix n n ℂ))ᴴ * (ρᴴ * (U : Matrix n n ℂ)ᴴ) := by
        rw [Matrix.conjTranspose_mul]
    _ = (U : Matrix n n ℂ) * (ρ * (U : Matrix n n ℂ)ᴴ) := by
        rw [hUU, hrw]
    _ = (U : Matrix n n ℂ) * ρ * star (U : Matrix n n ℂ) := by
        rw [← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose]

/-- Unitary conjugation preserves positive semidefiniteness (via Mathlib's
`IsUnit.posSemidef_star_right_conjugate_iff`). -/
theorem unitaryConj_posSemidef (U : Matrix.unitaryGroup n ℂ) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) : (unitaryConj U ρ).PosSemidef := by
  have hU : IsUnit (U : Matrix n n ℂ) :=
    ⟨Units.mk (U : Matrix n n ℂ) (star (U : Matrix n n ℂ))
      (Unitary.coe_mul_star_self U) (Unitary.coe_star_mul_self U), rfl⟩
  simp only [unitaryConj]
  exact (IsUnit.posSemidef_star_right_conjugate_iff hU).mpr hρ

/-- Unitary evolution maps density matrices to density matrices.
Source: Nielsen & Chuang, QCI (2010), §2.4, Postulate 3. -/
theorem unitaryConj_isDensityMatrix (U : Matrix.unitaryGroup n ℂ) {ρ : Matrix n n ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (unitaryConj U ρ) := by
  obtain ⟨hHer, hPSD, htr⟩ := hρ
  refine ⟨unitaryConj_isHermitian U hHer, unitaryConj_posSemidef U hPSD, ?_⟩
  rw [unitaryConj_trace, htr]

/-- Unitary evolution preserves the purity: `tr((UρUᴴ)²) = tr(ρ²)`. -/
theorem unitaryConj_purity (U : Matrix.unitaryGroup n ℂ) (ρ : Matrix n n ℂ) :
    purity (unitaryConj U ρ) = purity ρ := by
  have hUU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hsq : unitaryConj U ρ * unitaryConj U ρ = unitaryConj U (ρ * ρ) := by
    simp only [unitaryConj]
    have e : ((U : Matrix n n ℂ) * ρ * star (U : Matrix n n ℂ)) *
        ((U : Matrix n n ℂ) * ρ * star (U : Matrix n n ℂ)) =
        (U : Matrix n n ℂ) * ρ * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
          (ρ * star (U : Matrix n n ℂ)) := by
      simp only [Matrix.mul_assoc]
    rw [e, hUU, mul_one]
    simp only [Matrix.mul_assoc]
  simp only [purity]
  rw [hsq]
  simp only [unitaryConj]
  rw [Matrix.trace_mul_cycle, hUU, one_mul]

end PhysicsLib.QuantumMechanics