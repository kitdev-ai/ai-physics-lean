import Mathlib
import PhysicsLib.QuantumMechanics.PauliMatrices
import PhysicsLib.QuantumMechanics.DensityMatrix
import PhysicsLib.QuantumMechanics.Expectation

/-!
# Bloch-vector parametrisation of qubit states

Every qubit density matrix can be written as

`ρ(r) = (I + r·σ)/2 = ½ (I + r₀σₓ + r₁σᵧ + r₂σ_z)`

with a real vector `r = (r₀, r₁, r₂)`, the **Bloch vector** of the state, whose components
are `rᵢ = tr(ρ σᵢ)` (N&C Exercise 2.72). This file proves:

* `pauliDot r = r·σ` and `blochVec r = ρ(r)` are Hermitian, and `blochVec r` has trace one;
* the key algebraic identity `(r·σ)² = (r₀² + r₁² + r₂²) I`;
* the purity of `blochVec r` is `(1 + r₀² + r₁² + r₂²) / 2`.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*,
Cambridge University Press (2010), Exercise 2.72 (Bloch sphere for mixed states,
Eq. (2.175)) and Exercise 2.71 (purity); §2.1.3 (Pauli matrices).
-/

open Matrix

open scoped ComplexOrder

namespace PhysicsLib.QuantumMechanics

/-- The Pauli vector dot product `r · σ = ∑ᵢ rᵢ σᵢ`, with real coefficients
`r : Fin 3 → ℝ` lifted to `ℂ`. Source: Nielsen & Chuang, QCI (2010), Eq. (2.175). -/
noncomputable def pauliDot (r : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i : Fin 3, (r i : ℂ) • pauliMat i

/-- The Bloch-vector parametrisation of a qubit state: `blochVec r = (I + r·σ)/2`.
Source: Nielsen & Chuang, QCI (2010), Exercise 2.72, Eq. (2.175). -/
noncomputable def blochVec (r : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + pauliDot r)

private theorem hI2 : Complex.I ^ 2 = -1 := by
  rw [pow_two]
  exact Complex.I_mul_I

/-! ### Entries of `pauliDot` and `blochVec` -/

theorem pauliDot_zero_zero (r : Fin 3 → ℝ) : pauliDot r 0 0 = (r 2 : ℂ) := by
  simp [pauliDot, pauliMat, pauliX, pauliY, pauliZ, Fin.sum_univ_three, smul_eq_mul]

theorem pauliDot_zero_one (r : Fin 3 → ℝ) :
    pauliDot r 0 1 = (r 0 : ℂ) - Complex.I * (r 1 : ℂ) := by
  simp [pauliDot, pauliMat, pauliX, pauliY, pauliZ, Fin.sum_univ_three, smul_eq_mul]
  ring

theorem pauliDot_one_zero (r : Fin 3 → ℝ) :
    pauliDot r 1 0 = (r 0 : ℂ) + Complex.I * (r 1 : ℂ) := by
  simp [pauliDot, pauliMat, pauliX, pauliY, pauliZ, Fin.sum_univ_three, smul_eq_mul]
  ring

theorem pauliDot_one_one (r : Fin 3 → ℝ) : pauliDot r 1 1 = -(r 2 : ℂ) := by
  simp [pauliDot, pauliMat, pauliX, pauliY, pauliZ, Fin.sum_univ_three, smul_eq_mul]

theorem blochVec_zero_zero (r : Fin 3 → ℝ) : blochVec r 0 0 = (1 + (r 2 : ℂ)) / 2 := by
  simp [blochVec, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    pauliDot_zero_zero]
  ring

theorem blochVec_zero_one (r : Fin 3 → ℝ) :
    blochVec r 0 1 = ((r 0 : ℂ) - Complex.I * (r 1 : ℂ)) / 2 := by
  simp [blochVec, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    pauliDot_zero_one]
  ring

theorem blochVec_one_zero (r : Fin 3 → ℝ) :
    blochVec r 1 0 = ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) / 2 := by
  simp [blochVec, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    pauliDot_one_zero]
  ring

theorem blochVec_one_one (r : Fin 3 → ℝ) : blochVec r 1 1 = (1 - (r 2 : ℂ)) / 2 := by
  simp [blochVec, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    pauliDot_one_one]
  ring

/-! ### Hermiticity and trace -/

/-- `r · σ` is Hermitian for real `r`. -/
theorem pauliDot_isHermitian (r : Fin 3 → ℝ) : (pauliDot r).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliDot_zero_zero, pauliDot_zero_one, pauliDot_one_zero, pauliDot_one_one,
      Matrix.conjTranspose_apply, sub_eq_add_neg]

/-- Conjugation by a complex scalar with `star c = c` preserves Hermiticity. -/
private theorem isHermitian_smul_of_isReal {M : Matrix (Fin 2) (Fin 2) ℂ} (c : ℂ)
    (hc : star c = c) (hM : M.IsHermitian) : (c • M).IsHermitian := by
  have hM' : Mᴴ = M := hM
  have hstep : ∀ a b : Fin 2, star (M b a) = M a b := by
    intro a b
    rw [← Matrix.conjTranspose_apply, hM']
  rw [Matrix.IsHermitian]
  ext i j
  simp [Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, hc, hstep, star_mul]
  ring

/-- `blochVec r` is Hermitian. -/
theorem blochVec_isHermitian (r : Fin 3 → ℝ) : (blochVec r).IsHermitian := by
  have hsplit : blochVec r = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (1 / 2 : ℂ) • pauliDot r := by
    simp [blochVec]
  rw [hsplit]
  refine Matrix.IsHermitian.add ?_ ?_
  · exact isHermitian_smul_of_isReal _ (by simp) Matrix.isHermitian_one
  · exact isHermitian_smul_of_isReal _ (by simp) (pauliDot_isHermitian r)

private theorem trace_pauliDot (r : Fin 3 → ℝ) : (pauliDot r).trace = 0 := by
  have h0 : ∀ i : Fin 3, (pauliMat i).trace = 0 := by
    intro i
    fin_cases i <;> simp [pauliMat, pauliX_trace, pauliY_trace, pauliZ_trace]
  rw [pauliDot, Matrix.trace_sum]
  have h1 : ∀ i : Fin 3, ((r i : ℂ) • pauliMat i).trace = 0 := by
    intro i
    rw [Matrix.trace_smul, h0 i, smul_zero]
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  exact Finset.sum_const_zero

/-- `blochVec r` has trace one. -/
theorem blochVec_trace (r : Fin 3 → ℝ) : (blochVec r).trace = 1 := by
  simp [blochVec, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, trace_pauliDot]

/-! ### The square `(r·σ)² = |r|² I` -/

/-- The key Pauli-vector identity: `(r·σ)² = (r₀² + r₁² + r₂²) I`. -/
theorem pauliDot_sq (r : Fin 3 → ℝ) :
    pauliDot r * pauliDot r = (∑ i : Fin 3, (r i : ℂ) ^ 2) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Fin.sum_univ_three, pauliDot_zero_zero, pauliDot_zero_one, pauliDot_one_zero]
    ring_nf
    rw [hI2]
    ring
  · simp [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Fin.sum_univ_three, pauliDot_zero_zero, pauliDot_zero_one, pauliDot_one_one]
    ring
  · simp [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Fin.sum_univ_three, pauliDot_zero_zero, pauliDot_one_zero, pauliDot_one_one]
    ring
  · simp [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Fin.sum_univ_three, pauliDot_zero_one, pauliDot_one_zero, pauliDot_one_one]
    ring_nf
    rw [hI2]
    ring

/-! ### Purity of a Bloch state -/

/-- The square of a Bloch state: `ρ(r)² = ((1 + |r|²)/4) I + (1/2) r·σ`. -/
theorem blochVec_mul_blochVec (r : Fin 3 → ℝ) :
    blochVec r * blochVec r =
      ((1 + ∑ i : Fin 3, (r i : ℂ) ^ 2) / 4) • 1 + (1 / 2 : ℂ) • pauliDot r := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.sum_univ_three, blochVec_zero_zero, blochVec_zero_one,
      blochVec_one_zero, pauliDot_zero_zero]
    field_simp
    ring_nf
    rw [hI2]
    ring
  · simp [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.sum_univ_three, blochVec_zero_zero, blochVec_zero_one,
      blochVec_one_one, pauliDot_zero_one]
    field_simp
    ring
  · simp [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.sum_univ_three, blochVec_zero_zero, blochVec_one_zero,
      blochVec_one_one, pauliDot_one_zero]
    field_simp
    ring
  · simp [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.sum_univ_three, blochVec_zero_one, blochVec_one_zero,
      blochVec_one_one, pauliDot_one_one]
    field_simp
    ring_nf
    rw [hI2]
    ring

theorem purity_bloch (r : Fin 3 → ℝ) :
    purity (blochVec r) = (1 + ∑ i : Fin 3, r i ^ 2) / 2 := by
  have htrace : (blochVec r * blochVec r).trace =
      (1 + ∑ i : Fin 3, (r i : ℂ) ^ 2) / 2 := by
    rw [blochVec_mul_blochVec, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, trace_pauliDot]
    simp only [smul_eq_mul, Fintype.card_fin]
    ring
  have hcast : (1 + ∑ i : Fin 3, (r i : ℂ) ^ 2) / 2 =
      (((1 + ∑ i : Fin 3, r i ^ 2) / 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [purity, htrace, hcast]
  exact Complex.ofReal_re _

/-! ### The Bloch vector of a matrix, reconstruction, Bloch ball, Robertson -/

/-- The Bloch vector of a qubit matrix `ρ`: its components are `rᵢ = tr(ρ σᵢ)` (real
part; for Hermitian `ρ` these traces are real). Source: Nielsen & Chuang, QCI (2010),
Exercise 2.72. -/
noncomputable def blochVector (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  fun i => ((ρ * pauliMat i).trace).re

private theorem pauliMat_isHermitian (i : Fin 3) : (pauliMat i).IsHermitian := by
  fin_cases i <;> simp [pauliMat, pauliX_isHermitian, pauliY_isHermitian, pauliZ_isHermitian]

/-- For Hermitian `ρ` the trace `tr(ρ σᵢ)` is real and equals the cast of the corresponding
Bloch-vector component. -/
theorem trace_pauliMat_eq_coe_blochVector (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (hρ : ρ.IsHermitian) (i : Fin 3) :
    (ρ * pauliMat i).trace = (blochVector ρ i : ℂ) := by
  have hreal : star ((ρ * pauliMat i).trace) = (ρ * pauliMat i).trace :=
    expectationDM_isReal ρ (pauliMat i) hρ (pauliMat_isHermitian i)
  have him : ((ρ * pauliMat i).trace).im = 0 := by
    have := congrArg Complex.im hreal
    simp at this
    linarith
  have h := Complex.re_add_im ((ρ * pauliMat i).trace)
  rw [him] at h
  simp at h
  exact h.symm

private theorem starRingEnd_eq_re_sub_im (z : ℂ) :
    starRingEnd ℂ z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.conj_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  · simp [Complex.conj_im, Complex.sub_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]

private theorem eq_ofReal_re (z : ℂ) (h : z.im = 0) : z = (z.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [h]

/-- **Reconstruction (N&C Exercise 2.72):** every qubit density matrix is the Bloch state
`blochVec r` of its own Bloch vector `r = blochVector ρ`. -/
theorem blochVec_blochVector (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensityMatrix ρ) :
    ρ = blochVec (blochVector ρ) := by
  obtain ⟨hHer, hPSD, htr⟩ := hρ
  have h00 : (ρ 0 0).im = 0 := by
    have := congrArg Complex.im (hHer.apply 0 0)
    simp at this
    linarith
  have h11 : (ρ 1 1).im = 0 := by
    have := congrArg Complex.im (hHer.apply 1 1)
    simp at this
    linarith
  have h01 : ρ 1 0 = star (ρ 0 1) := (hHer.apply 1 0).symm
  have htr' : ρ 0 0 + ρ 1 1 = 1 := by
    have := htr
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at this
    exact this
  have htrX : (ρ * pauliX).trace = ρ 0 1 + ρ 1 0 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliX, Fin.sum_univ_two]
  have htrY : (ρ * pauliY).trace = Complex.I * (ρ 0 1 - ρ 1 0) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliY, Fin.sum_univ_two]
    ring
  have htrZ : (ρ * pauliZ).trace = ρ 0 0 - ρ 1 1 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliZ, Fin.sum_univ_two]
    ring
  have hb0 : blochVector ρ 0 = 2 * (ρ 0 1).re := by
    have h1 : blochVector ρ 0 = ((ρ * pauliX).trace).re := by
      simp [blochVector, pauliMat]
    rw [h1, htrX, h01]
    simp [Complex.add_re, Complex.conj_re]
    ring
  have hb1 : blochVector ρ 1 = -2 * (ρ 0 1).im := by
    have h1 : blochVector ρ 1 = ((ρ * pauliY).trace).re := by
      simp [blochVector, pauliMat]
    rw [h1, htrY, h01]
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im]
    ring
  have hb2 : blochVector ρ 2 = 2 * (ρ 0 0).re - 1 := by
    have hre : (ρ 0 0).re + (ρ 1 1).re = 1 := by
      have := congrArg Complex.re htr'
      simp at this
      exact this
    have h1 : blochVector ρ 2 = ((ρ * pauliZ).trace).re := by
      simp [blochVector, pauliMat]
    rw [h1, htrZ]
    simp [Complex.sub_re]
    linarith
  ext i j
  fin_cases i <;> fin_cases j
  · -- (0, 0)
    simp [blochVec_zero_zero, hb2]
    exact eq_ofReal_re (ρ 0 0) h00
  · -- (0, 1)
    simp [blochVec_zero_one, hb0, hb1]
    have hR : (2 * ↑(ρ 0 1).re + Complex.I * (2 * ↑(ρ 0 1).im)) / 2 =
        ((ρ 0 1).re : ℂ) + ((ρ 0 1).im : ℂ) * Complex.I := by
      ring
    rw [hR]
    exact (Complex.re_add_im (ρ 0 1)).symm
  · -- (1, 0)
    simp [blochVec_one_zero, hb0, hb1, h01]
    have hR : (2 * ↑(ρ 0 1).re + -(Complex.I * (2 * ↑(ρ 0 1).im))) / 2 =
        ((ρ 0 1).re : ℂ) - ((ρ 0 1).im : ℂ) * Complex.I := by
      ring
    rw [hR, starRingEnd_eq_re_sub_im]
  · -- (1, 1)
    simp [blochVec_one_one, hb2]
    have hR : (1 - (2 * ↑(ρ 0 0).re - 1)) / 2 = (1 : ℂ) - ((ρ 0 0).re : ℂ) := by
      ring
    rw [hR]
    have h11' : ρ 1 1 = 1 - ρ 0 0 := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact htr'
    rw [h11']
    congr 1
    exact eq_ofReal_re (ρ 0 0) h00

/-- **The Bloch ball bound:** for a qubit density matrix, `∑ᵢ rᵢ² ≤ 1` where
`r = blochVector ρ`; equivalently `(tr ρσₓ)² + (tr ρσᵧ)² + (tr ρσ_z)² ≤ 1`. -/
theorem blochVector_sq_sum_le_one (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensityMatrix ρ) :
    ∑ i : Fin 3, blochVector ρ i ^ 2 ≤ 1 := by
  have hrecon : ρ = blochVec (blochVector ρ) := blochVec_blochVector ρ hρ
  have hpur : purity ρ ≤ 1 := purity_le_one ρ hρ
  rw [hrecon, purity_bloch] at hpur
  linarith

/-- The sum of squares of the Pauli traces, as a complex number, is at most `1`. -/
theorem pauli_trace_sq_sum_le_one (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensityMatrix ρ) :
    (∑ i : Fin 3, ((ρ * pauliMat i).trace) ^ 2) ≤ (1 : ℂ) := by
  have hsum : (∑ i : Fin 3, ((ρ * pauliMat i).trace) ^ 2) =
      ((∑ i : Fin 3, blochVector ρ i ^ 2 : ℝ) : ℂ) := by
    have hpoint : ∀ i : Fin 3, ((ρ * pauliMat i).trace) ^ 2 =
        ((blochVector ρ i ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [trace_pauliMat_eq_coe_blochVector ρ hρ.1 i, ← Complex.ofReal_pow]
    rw [Finset.sum_congr rfl fun i _ => hpoint i]
    norm_cast
  rw [hsum]
  exact_mod_cast blochVector_sq_sum_le_one ρ hρ

/-- **Robertson uncertainty for the Pauli observables on a qubit** (the general Robertson
inequality is in TODO.md): with `r = blochVector ρ`,
`(1 - r₀²)(1 - r₁²) ≥ r₂²`, i.e. `Δσₓ² · Δσᵧ² ≥ (¼|⟨[σₓ,σᵧ]⟩|)²`. -/
theorem robertson_pauli_qubit (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensityMatrix ρ) :
    (1 - blochVector ρ 0 ^ 2) * (1 - blochVector ρ 1 ^ 2) ≥ blochVector ρ 2 ^ 2 := by
  have hball : ∑ i : Fin 3, blochVector ρ i ^ 2 ≤ 1 := blochVector_sq_sum_le_one ρ hρ
  simp [Fin.sum_univ_three] at hball
  nlinarith [sq_nonneg (blochVector ρ 0 * blochVector ρ 1)]

/-- Forward direction of the Bloch PSD characterisation (N&C Exercise 2.72): if the Bloch
matrix `blochVec r` is positive semidefinite, its Bloch vector lies in the unit ball,
`∑ᵢ rᵢ² ≤ 1`. The converse is `blochVec_posSemidef_of_sum_sq_le_one` below. -/
theorem sum_sq_le_one_of_posSemidef_blochVec (r : Fin 3 → ℝ)
    (hPSD : (blochVec r).PosSemidef) : ∑ i : Fin 3, r i ^ 2 ≤ 1 := by
  have hpur : purity (blochVec r) ≤ 1 :=
    purity_le_one (blochVec r) ⟨blochVec_isHermitian r, hPSD, blochVec_trace r⟩
  rw [purity_bloch] at hpur
  linarith

/-- The determinant of the Bloch matrix: `det(blochVec r) = (1 - ∑ᵢ rᵢ²) / 4`. -/
theorem det_blochVec (r : Fin 3 → ℝ) :
    (blochVec r).det = (((1 - ∑ i : Fin 3, r i ^ 2) / 4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, blochVec_zero_zero, blochVec_one_one, blochVec_zero_one,
    blochVec_one_zero]
  have hkey : ((r 0 : ℂ) - Complex.I * (r 1 : ℂ)) * ((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) =
      (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 := by
    calc ((r 0 : ℂ) - Complex.I * (r 1 : ℂ)) * ((r 0 : ℂ) + Complex.I * (r 1 : ℂ))
        = (r 0 : ℂ) ^ 2 - (Complex.I * (r 1 : ℂ)) ^ 2 := by ring
      _ = (r 0 : ℂ) ^ 2 - Complex.I ^ 2 * (r 1 : ℂ) ^ 2 := by rw [mul_pow]
      _ = (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 := by
          rw [show Complex.I ^ 2 = -1 by rw [pow_two, Complex.I_mul_I]]
          ring
  rw [show (1 + (r 2 : ℂ)) / 2 * ((1 - (r 2 : ℂ)) / 2) = (1 - (r 2 : ℂ) ^ 2) / 4 by ring,
    show ((r 0 : ℂ) - Complex.I * (r 1 : ℂ)) / 2 * (((r 0 : ℂ) + Complex.I * (r 1 : ℂ)) / 2) =
        (((r 0 : ℂ) - Complex.I * (r 1 : ℂ)) * ((r 0 : ℂ) + Complex.I * (r 1 : ℂ))) / 4 by ring,
    hkey, Fin.sum_univ_three]
  push_cast
  ring

/-- **Converse direction of the Bloch PSD characterisation**: if the Bloch vector lies in
the unit ball, `∑ᵢ rᵢ² ≤ 1`, then `blochVec r` is positive semidefinite. For a 2×2
Hermitian matrix, trace ≥ 0 and determinant ≥ 0 suffice (the two real eigenvalues have sum
the trace and product the determinant); here the trace is `1` and the determinant is
`(1 - ∑ rᵢ²) / 4 ≥ 0`. Together with `sum_sq_le_one_of_posSemidef_blochVec` this gives the
full characterisation: `blochVec r` is PSD iff `r` is in the Bloch ball (N&C Ex. 2.72). -/
theorem blochVec_posSemidef_of_sum_sq_le_one (r : Fin 3 → ℝ)
    (hr : ∑ i : Fin 3, r i ^ 2 ≤ 1) : (blochVec r).PosSemidef := by
  have hHer : (blochVec r).IsHermitian := blochVec_isHermitian r
  rw [hHer.posSemidef_iff_eigenvalues_nonneg]
  -- the two eigenvalues sum to the trace `1` and multiply to the determinant
  have hsum : (hHer.eigenvalues 0 : ℂ) + (hHer.eigenvalues 1 : ℂ) = 1 := by
    have := hHer.trace_eq_sum_eigenvalues
    rw [blochVec_trace, Fin.sum_univ_two] at this
    exact this.symm
  have hprod : (hHer.eigenvalues 0 : ℂ) * (hHer.eigenvalues 1 : ℂ) =
      (((1 - ∑ i : Fin 3, r i ^ 2) / 4 : ℝ) : ℂ) := by
    have := hHer.det_eq_prod_eigenvalues
    rw [det_blochVec, Fin.prod_univ_two] at this
    exact this.symm
  have hsum' : hHer.eigenvalues 0 + hHer.eigenvalues 1 = 1 := by exact_mod_cast hsum
  have hprod' : hHer.eigenvalues 0 * hHer.eigenvalues 1 = (1 - ∑ i : Fin 3, r i ^ 2) / 4 :=
    by exact_mod_cast hprod
  have hprod_nonneg : 0 ≤ hHer.eigenvalues 0 * hHer.eigenvalues 1 := by
    rw [hprod']
    linarith
  have h0 : 0 ≤ hHer.eigenvalues 0 := by
    by_contra h
    push_neg at h
    have h1 : 0 < hHer.eigenvalues 1 := by linarith
    have : hHer.eigenvalues 0 * hHer.eigenvalues 1 < 0 := mul_neg_of_neg_of_pos h h1
    linarith
  have h1 : 0 ≤ hHer.eigenvalues 1 := by
    by_contra h
    push_neg at h
    have h0' : 0 < hHer.eigenvalues 0 := by linarith
    have : hHer.eigenvalues 0 * hHer.eigenvalues 1 < 0 := mul_neg_of_pos_of_neg h0' h
    linarith
  rw [Pi.le_def]
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-- **The Bloch ball characterisation** (N&C Exercise 2.72): the Bloch matrix `blochVec r` is
positive semidefinite if and only if its Bloch vector lies in the unit ball, `∑ᵢ rᵢ² ≤ 1`.
This combines the forward direction (`sum_sq_le_one_of_posSemidef_blochVec`, via purity) and
the converse (`blochVec_posSemidef_of_sum_sq_le_one`, via the 2×2 trace/determinant criterion). -/
theorem blochVec_posSemidef_iff (r : Fin 3 → ℝ) :
    (blochVec r).PosSemidef ↔ ∑ i : Fin 3, r i ^ 2 ≤ 1 :=
  ⟨sum_sq_le_one_of_posSemidef_blochVec r, blochVec_posSemidef_of_sum_sq_le_one r⟩

end PhysicsLib.QuantumMechanics