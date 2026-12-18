import Mathlib
import PhysicsLib.QuantumMechanics.PauliMatrices
import PhysicsLib.QuantumMechanics.DensityMatrix

/-!
# Two-qubit basics: Kronecker product, partial trace, Bell states

The state space of two qubits is `ℂ⁴`, represented here as
`Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ` (operators) and `Fin 2 × Fin 2 → ℂ` (vectors),
with the pair index `(i, j)` meaning "first qubit in state `i`, second in state `j`".

This file develops:

* **Kronecker product** wrappers: the two-qubit Pauli operators `σₓ ⊗ I`, `I ⊗ σₓ`,
  `σ_z ⊗ I`, `I ⊗ σ_z` built from Mathlib's `Matrix.kronecker` (`⊗ₖ`), their squares and
  the fact that operators on different qubits commute (via `Matrix.mul_kronecker_mul`);
* **partial trace**: `partialTraceLeft` (trace out the first qubit) and `partialTraceRight`
  (trace out the second qubit), with linearity, trace preservation, Hermiticity preservation
  and the formula on pure states `ketBra ψ` (N&C §2.4.3, reduced density operator);
* **Bell states** `|Φ⁺⟩, |Φ⁻⟩, |Ψ⁺⟩, |Ψ⁻⟩` and the flagship fact that the reduced state
  of any Bell state is the maximally mixed state `I / 2` (maximal entanglement), while the
  Bell states themselves are pure (`purity = 1`) and `purity (I/2) = 1/2`.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*,
Cambridge University Press (2010), §2.4.3 "The reduced density operator" (Eq. (2.?) —
partial trace), §4.2 (two-qubit gates) and the Bell-state discussion in §2.4.3 / Ex. 4.?? ;
D. J. Griffiths, *Introduction to Quantum Mechanics*? — no; use N&C only.
-/

open Matrix

open scoped Kronecker

namespace PhysicsLib.QuantumMechanics

/-! ### Kronecker product: two-qubit Pauli operators -/

section

/-- σₓ acting on the first qubit of a two-qubit system: `σₓ ⊗ I`.
Source: Nielsen & Chuang, QCI (2010), Ch. 4 (multi-qubit gates). -/
def pauliX1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliX ⊗ₖ 1

/-- σₓ acting on the second qubit: `I ⊗ σₓ`. -/
def pauliX2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1 ⊗ₖ pauliX

/-- σ_z acting on the first qubit: `σ_z ⊗ I`. -/
def pauliZ1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliZ ⊗ₖ 1

/-- σ_z acting on the second qubit: `I ⊗ σ_z`. -/
def pauliZ2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1 ⊗ₖ pauliZ

theorem pauliX1_sq : pauliX1 * pauliX1 = 1 := by
  simp [pauliX1, ← mul_kronecker_mul, pauliX_sq]

theorem pauliX2_sq : pauliX2 * pauliX2 = 1 := by
  simp [pauliX2, ← mul_kronecker_mul, pauliX_sq]

theorem pauliZ1_sq : pauliZ1 * pauliZ1 = 1 := by
  simp [pauliZ1, ← mul_kronecker_mul, pauliZ_sq]

theorem pauliZ2_sq : pauliZ2 * pauliZ2 = 1 := by
  simp [pauliZ2, ← mul_kronecker_mul, pauliZ_sq]

/-- Operators acting on different qubits commute: `(σₓ ⊗ I)(I ⊗ σₓ) = (I ⊗ σₓ)(σₓ ⊗ I)`. -/
theorem pauliX1_comm_pauliX2 : pauliX1 * pauliX2 = pauliX2 * pauliX1 := by
  simp [pauliX1, pauliX2, ← mul_kronecker_mul]

/-- Operators acting on different qubits commute: `(σₓ ⊗ I)(I ⊗ σ_z) = (I ⊗ σ_z)(σₓ ⊗ I)`. -/
theorem pauliX1_comm_pauliZ2 : pauliX1 * pauliZ2 = pauliZ2 * pauliX1 := by
  simp [pauliX1, pauliZ2, ← mul_kronecker_mul]

end

/-! ### Partial trace -/

section

/-- The partial trace over the first qubit (reduced density operator of the second
qubit): `(tr₁ ρ)ᵢⱼ = ∑ₖ ρ₍ₖᵢ₎₍ₖⱼ₎`. Source: Nielsen & Chuang, QCI (2010), §2.4.3,
Eq. (2.?) (reduced density operator). -/
def partialTraceLeft (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j => ∑ k : Fin 2, ρ (k, i) (k, j)

/-- The partial trace over the second qubit (reduced density operator of the first
qubit): `(tr₂ ρ)ᵢⱼ = ∑ₖ ρ₍ᵢₖ₎₍ⱼₖ₎`. Source: Nielsen & Chuang, QCI (2010), §2.4.3. -/
def partialTraceRight (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j => ∑ k : Fin 2, ρ (i, k) (j, k)

theorem partialTraceLeft_add (ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    partialTraceLeft (ρ + σ) = partialTraceLeft ρ + partialTraceLeft σ := by
  ext i j
  simp [partialTraceLeft, Matrix.add_apply, Finset.sum_add_distrib]

theorem partialTraceLeft_smul (c : ℂ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    partialTraceLeft (c • ρ) = c • partialTraceLeft ρ := by
  ext i j
  simp only [partialTraceLeft, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]

theorem partialTraceRight_add (ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    partialTraceRight (ρ + σ) = partialTraceRight ρ + partialTraceRight σ := by
  ext i j
  simp [partialTraceRight, Matrix.add_apply, Finset.sum_add_distrib]

theorem partialTraceRight_smul (c : ℂ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    partialTraceRight (c • ρ) = c • partialTraceRight ρ := by
  ext i j
  simp only [partialTraceRight, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]

theorem partialTraceLeft_trace (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (partialTraceLeft ρ).trace = ρ.trace := by
  simp only [partialTraceLeft, Matrix.trace, Matrix.diag_apply]
  have hprod : (∑ i : Fin 2 × Fin 2, ρ i i) =
      ∑ a : Fin 2, ∑ b : Fin 2, ρ (a, b) (a, b) := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hprod]
  simp_rw [Fin.sum_univ_two]
  abel

theorem partialTraceRight_trace (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (partialTraceRight ρ).trace = ρ.trace := by
  simp only [partialTraceRight, Matrix.trace, Matrix.diag_apply]
  have hprod : (∑ i : Fin 2 × Fin 2, ρ i i) =
      ∑ a : Fin 2, ∑ b : Fin 2, ρ (a, b) (a, b) := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hprod]

private theorem star_entry (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hρ : ρ.IsHermitian) (a b : Fin 2 × Fin 2) : star (ρ b a) = ρ a b := by
  rw [← Matrix.conjTranspose_apply]
  exact congrFun (congrFun hρ a) b

theorem partialTraceLeft_isHermitian {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.IsHermitian) : (partialTraceLeft ρ).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp [partialTraceLeft, Matrix.conjTranspose_apply, star_entry ρ hρ]

theorem partialTraceRight_isHermitian {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.IsHermitian) : (partialTraceRight ρ).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp [partialTraceRight, Matrix.conjTranspose_apply, star_entry ρ hρ]

theorem partialTraceLeft_ketBra (ψ : Fin 2 × Fin 2 → ℂ) (i j : Fin 2) :
    partialTraceLeft (ketBra ψ) i j = ∑ k : Fin 2, ψ (k, i) * star (ψ (k, j)) := by
  simp [partialTraceLeft, ketBra]

theorem partialTraceRight_ketBra (ψ : Fin 2 × Fin 2 → ℂ) (i j : Fin 2) :
    partialTraceRight (ketBra ψ) i j = ∑ k : Fin 2, ψ (i, k) * star (ψ (j, k)) := by
  simp [partialTraceRight, ketBra]

end

/-! ### Bell states -/

section

private noncomputable def invSqrt2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

@[simp]
private theorem invSqrt2_mul : invSqrt2 * invSqrt2 = 1 / 2 := by
  have h : (1 / Real.sqrt 2 * (1 / Real.sqrt 2) : ℝ) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [invSqrt2]
  rw [← Complex.ofReal_mul, h]
  norm_num

@[simp]
private theorem invSqrt2_star : star invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

@[simp]
private theorem invSqrt2_starRingEnd : starRingEnd ℂ invSqrt2 = invSqrt2 := by
  rw [starRingEnd_apply]
  exact invSqrt2_star

/-- The four Bell states as vectors of the two-qubit space `Fin 2 × Fin 2 → ℂ`:
`|Φ±⟩ = (|00⟩ ± |11⟩)/√2` and `|Ψ±⟩ = (|01⟩ ± |10⟩)/√2`.
Source: Nielsen & Chuang, QCI (2010), §2.4.3 (Bell states / maximally entangled states). -/
noncomputable def bellPhiP : Fin 2 × Fin 2 → ℂ :=
  fun p => if p = (0, 0) then invSqrt2 else if p = (1, 1) then invSqrt2 else 0

noncomputable def bellPhiM : Fin 2 × Fin 2 → ℂ :=
  fun p => if p = (0, 0) then invSqrt2 else if p = (1, 1) then -invSqrt2 else 0

noncomputable def bellPsiP : Fin 2 × Fin 2 → ℂ :=
  fun p => if p = (0, 1) then invSqrt2 else if p = (1, 0) then invSqrt2 else 0

noncomputable def bellPsiM : Fin 2 × Fin 2 → ℂ :=
  fun p => if p = (0, 1) then invSqrt2 else if p = (1, 0) then -invSqrt2 else 0

private theorem sum_pair (f : Fin 2 × Fin 2 → ℂ) :
    ∑ p : Fin 2 × Fin 2, f p = ∑ a : Fin 2, ∑ b : Fin 2, f (a, b) := by
  rw [← Finset.univ_product_univ, Finset.sum_product]

theorem bellPhiP_norm : ∑ p : Fin 2 × Fin 2, star (bellPhiP p) * bellPhiP p = 1 := by
  rw [sum_pair]
  simp only [Fin.sum_univ_two]
  simp [bellPhiP]
  norm_num

theorem bellPhiM_norm : ∑ p : Fin 2 × Fin 2, star (bellPhiM p) * bellPhiM p = 1 := by
  rw [sum_pair]
  simp only [Fin.sum_univ_two]
  simp [bellPhiM]
  norm_num

theorem bellPsiP_norm : ∑ p : Fin 2 × Fin 2, star (bellPsiP p) * bellPsiP p = 1 := by
  rw [sum_pair]
  simp only [Fin.sum_univ_two]
  simp [bellPsiP]
  norm_num

theorem bellPsiM_norm : ∑ p : Fin 2 × Fin 2, star (bellPsiM p) * bellPsiM p = 1 := by
  rw [sum_pair]
  simp only [Fin.sum_univ_two]
  simp [bellPsiM]
  norm_num

theorem bellPhiP_isDensityMatrix : IsDensityMatrix (ketBra bellPhiP) :=
  isDensityMatrix_ketBra bellPhiP bellPhiP_norm

theorem partialTraceLeft_ketBra_bellPhiP : partialTraceLeft (ketBra bellPhiP) = maxMixed2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [partialTraceLeft, ketBra, bellPhiP, maxMixed2,
      Matrix.smul_apply, smul_eq_mul]

theorem partialTraceRight_ketBra_bellPhiP : partialTraceRight (ketBra bellPhiP) = maxMixed2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [partialTraceRight, ketBra, bellPhiP, maxMixed2,
      Matrix.smul_apply, smul_eq_mul]

theorem partialTraceLeft_ketBra_bellPhiM : partialTraceLeft (ketBra bellPhiM) = maxMixed2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [partialTraceLeft, ketBra, bellPhiM, maxMixed2,
      Matrix.smul_apply, smul_eq_mul]

theorem partialTraceRight_ketBra_bellPhiM : partialTraceRight (ketBra bellPhiM) = maxMixed2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [partialTraceRight, ketBra, bellPhiM, maxMixed2,
      Matrix.smul_apply, smul_eq_mul]

theorem partialTraceLeft_ketBra_bellPsiP : partialTraceLeft (ketBra bellPsiP) = maxMixed2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [partialTraceLeft, ketBra, bellPsiP, maxMixed2,
      Matrix.smul_apply, smul_eq_mul]

theorem partialTraceRight_ketBra_bellPsiP : partialTraceRight (ketBra bellPsiP) = maxMixed2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [partialTraceRight, ketBra, bellPsiP, maxMixed2,
      Matrix.smul_apply, smul_eq_mul]

theorem partialTraceLeft_ketBra_bellPsiM : partialTraceLeft (ketBra bellPsiM) = maxMixed2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [partialTraceLeft, ketBra, bellPsiM, maxMixed2,
      Matrix.smul_apply, smul_eq_mul]

theorem partialTraceRight_ketBra_bellPsiM : partialTraceRight (ketBra bellPsiM) = maxMixed2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [partialTraceRight, ketBra, bellPsiM, maxMixed2,
      Matrix.smul_apply, smul_eq_mul]

theorem purity_ketBra_bellPhiP : purity (ketBra bellPhiP) = 1 :=
  purity_ketBra bellPhiP bellPhiP_norm

/-- The Bell state `|Φ⁻⟩` is pure. -/
theorem purity_ketBra_bellPhiM : purity (ketBra bellPhiM) = 1 :=
  purity_ketBra bellPhiM bellPhiM_norm

/-- The Bell state `|Ψ⁺⟩` is pure. -/
theorem purity_ketBra_bellPsiP : purity (ketBra bellPsiP) = 1 :=
  purity_ketBra bellPsiP bellPsiP_norm

/-- The Bell state `|Ψ⁻⟩` is pure. -/
theorem purity_ketBra_bellPsiM : purity (ketBra bellPsiM) = 1 :=
  purity_ketBra bellPsiM bellPsiM_norm

/-- The maximally mixed qubit state has purity `1/2` (it is mixed, not pure). -/
theorem purity_maxMixed2 : purity maxMixed2 = 1 / 2 := by
  have hmul : maxMixed2 * maxMixed2 = ((1 / 4 : ℝ) : ℂ) • 1 := by
    show ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((1 / 2 : ℂ) • 1) =
      ((1 / 4 : ℝ) : ℂ) • 1
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
    congr 1
    norm_num
  have htrace : (maxMixed2 * maxMixed2).trace = ((1 / 2 : ℝ) : ℂ) := by
    rw [hmul, Matrix.trace_smul, Matrix.trace_one]
    have hcard : (Fintype.card (Fin 2) : ℂ) = ((2 : ℝ) : ℂ) := by
      norm_num
    rw [hcard, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    norm_num
  rw [purity, htrace]
  exact Complex.ofReal_re _

end

/-! ### Partial trace of product states (N&C §2.4.3) -/

section

/-- Tracing out the first qubit of a product operator `A ⊗ B` gives `tr(A) • B`.
Source: Nielsen & Chuang, QCI (2010), §2.4.3, Eq. (2.?) (product states). -/
theorem partialTraceLeft_kronecker (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    partialTraceLeft (A ⊗ₖ B) = A.trace • B := by
  ext i j
  simp only [partialTraceLeft, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply]
  rw [← Finset.sum_mul]

/-- Tracing out the second qubit of a product operator `A ⊗ B` gives `tr(B) • A`. -/
theorem partialTraceRight_kronecker (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    partialTraceRight (A ⊗ₖ B) = B.trace • A := by
  ext i j
  simp only [partialTraceRight, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply]
  rw [← Finset.mul_sum, mul_comm]

/-- For density matrices, tracing out the first qubit of the product state `ρ ⊗ σ`
returns `σ` (the reduced state of the second qubit). -/
theorem partialTraceLeft_kronecker_isDensityMatrix (ρ σ : Matrix (Fin 2) (Fin 2) ℂ)
    (hρ : IsDensityMatrix ρ) : partialTraceLeft (ρ ⊗ₖ σ) = σ := by
  rw [partialTraceLeft_kronecker]
  have htr : ρ.trace = 1 := hρ.2.2
  rw [htr, one_smul]

/-- For density matrices, tracing out the second qubit of the product state `ρ ⊗ σ`
returns `ρ` (the reduced state of the first qubit). -/
theorem partialTraceRight_kronecker_isDensityMatrix (ρ σ : Matrix (Fin 2) (Fin 2) ℂ)
    (hσ : IsDensityMatrix σ) : partialTraceRight (ρ ⊗ₖ σ) = ρ := by
  rw [partialTraceRight_kronecker]
  have htr : σ.trace = 1 := hσ.2.2
  rw [htr, one_smul]

end

/-! ### The CNOT gate creates entanglement from a product state -/

section

/-- The CNOT (controlled-NOT) gate: the first qubit is the control, the second the target.
It fixes `|00⟩` and `|01⟩` and swaps `|10⟩` and `|11⟩`. Entrywise, with `p` the output
(row) and `q` the input (column) basis index,
`CNOT p q = 1` iff (`p.1 = 0` and `p = q`) or (`p = (1,1)` and `q = (1,0)`) or
(`p = (1,0)` and `q = (1,1)`); otherwise `0`.
Source: Nielsen & Chuang, QCI (2010), §4.2 (the CNOT gate, Fig. 4.2). -/
noncomputable def cnot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p.1 = 0 ∧ p = q then 1
    else if (p = (1, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (1, 1)) then 1
    else 0

/-- The product state `|+⟩ ⊗ |0⟩ = (|00⟩ + |10⟩)/√2` as a vector of the two-qubit space. -/
noncomputable def plusKet0 : Fin 2 × Fin 2 → ℂ :=
  fun p => if p = (0, 0) then invSqrt2 else if p = (1, 0) then invSqrt2 else 0

private theorem sum_pair4 (f : Fin 2 × Fin 2 → ℂ) :
    ∑ p : Fin 2 × Fin 2, f p = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [sum_pair]
  simp only [Fin.sum_univ_two]
  abel

/-- CNOT maps the product state `|+⟩|0⟩` to the Bell state `|Φ⁺⟩`:
the canonical example of a product state turned into a maximally entangled one.
Source: Nielsen & Chuang, QCI (2010), §4.3.2 (CNOT creates superposition/entanglement). -/
theorem cnot_mulVec_plusKet0 : cnot *ᵥ plusKet0 = bellPhiP := by
  ext p
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mulVec_apply_eq_sum, sum_pair4, cnot, plusKet0, bellPhiP]
  <;> simp <;> ring

end

/-! ### Product vectors, entanglement of the Bell states, and no-cloning -/

section

/-- The product vector `φ ⊗ χ` of two single-qubit state vectors, as a vector of the
two-qubit space: `(φ ⊗ χ)(a, b) = φ(a) · χ(b)`. -/
noncomputable def prodVec (φ χ : Fin 2 → ℂ) : Fin 2 × Fin 2 → ℂ := fun p => φ p.1 * χ p.2

/-- The qubit basis state `|0⟩`. -/
noncomputable def zeroKet : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0

/-- The qubit basis state `|1⟩`. -/
noncomputable def oneKet : Fin 2 → ℂ := fun i => if i = 1 then 1 else 0

private theorem zeroKet_zero : zeroKet (0 : Fin 2) = 1 := by simp [zeroKet]
private theorem zeroKet_one : zeroKet (1 : Fin 2) = 0 := by simp [zeroKet]
private theorem oneKet_zero : oneKet (0 : Fin 2) = 0 := by simp [oneKet]
private theorem oneKet_one : oneKet (1 : Fin 2) = 1 := by simp [oneKet]

/-- A two-qubit pure state whose "Plücker determinant" `v₀₀ v₁₁ - v₀₁ v₁₀` is nonzero is
entangled: any product state `v = φ ⊗ χ` satisfies `v₀₀ v₁₁ = v₀₁ v₁₀`. -/
private theorem not_product_of_pluecker (v : Fin 2 × Fin 2 → ℂ)
    (h : v (0, 0) * v (1, 1) ≠ v (0, 1) * v (1, 0)) :
    ¬ ∃ φ χ : Fin 2 → ℂ, v = prodVec φ χ := by
  rintro ⟨φ, χ, hv⟩
  have h00 : v (0, 0) = φ 0 * χ 0 := by simp [hv, prodVec]
  have h01 : v (0, 1) = φ 0 * χ 1 := by simp [hv, prodVec]
  have h10 : v (1, 0) = φ 1 * χ 0 := by simp [hv, prodVec]
  have h11 : v (1, 1) = φ 1 * χ 1 := by simp [hv, prodVec]
  apply h
  rw [h00, h01, h10, h11]
  ring

/-- The Bell state `|Φ⁺⟩` is entangled: it is not a product state. -/
theorem bellPhiP_not_product : ¬ ∃ φ χ : Fin 2 → ℂ, bellPhiP = prodVec φ χ :=
  not_product_of_pluecker bellPhiP (by simp [bellPhiP, invSqrt2_mul])

/-- The Bell state `|Φ⁻⟩` is entangled: it is not a product state. -/
theorem bellPhiM_not_product : ¬ ∃ φ χ : Fin 2 → ℂ, bellPhiM = prodVec φ χ :=
  not_product_of_pluecker bellPhiM (by simp [bellPhiM, invSqrt2_mul])

/-- The Bell state `|Ψ⁺⟩` is entangled: it is not a product state. -/
theorem bellPsiP_not_product : ¬ ∃ φ χ : Fin 2 → ℂ, bellPsiP = prodVec φ χ :=
  not_product_of_pluecker bellPsiP (by simp [bellPsiP, invSqrt2_mul])

/-- The Bell state `|Ψ⁻⟩` is entangled: it is not a product state. -/
theorem bellPsiM_not_product : ¬ ∃ φ χ : Fin 2 → ℂ, bellPsiM = prodVec φ χ :=
  not_product_of_pluecker bellPsiM (by simp [bellPsiM, invSqrt2_mul])

/-- **No-cloning for qubits (linear-map form)**: there is no linear map on the two-qubit
space sending every product input `ψ ⊗ |0⟩` to the output `ψ ⊗ ψ`. Cloning `|+⟩|0⟩` would
have to act nonlinearly, the linear-algebra core of the no-cloning theorem.
Source: Nielsen & Chuang, QCI (2010), §1.2 (Theorem 1.1, no-cloning) and §2.4.3. -/
theorem no_cloning :
    ¬ ∃ f : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ),
      ∀ ψ : Fin 2 → ℂ, f (prodVec ψ zeroKet) = prodVec ψ ψ := by
  rintro ⟨f, hf⟩
  -- cloning `(|0⟩+|1⟩)|0⟩` two ways: linearly on the inputs vs. on the summed output
  have hclone : prodVec (zeroKet + oneKet) (zeroKet + oneKet) =
      prodVec zeroKet zeroKet + prodVec oneKet oneKet := by
    have h1 := hf (zeroKet + oneKet)
    have h2 : prodVec (zeroKet + oneKet) zeroKet =
        prodVec zeroKet zeroKet + prodVec oneKet zeroKet := by
      ext p; simp [prodVec, Pi.add_apply]; ring
    rw [h2, map_add, hf zeroKet, hf oneKet] at h1
    exact h1.symm
  -- evaluate both sides at the component (0, 1): the left is 1, the right is 0
  have hL : prodVec (zeroKet + oneKet) (zeroKet + oneKet) (0, 1) = (1 : ℂ) := by
    simp [prodVec, Pi.add_apply, zeroKet_zero, zeroKet_one, oneKet_zero, oneKet_one]
  have hR : (prodVec zeroKet zeroKet + prodVec oneKet oneKet) (0, 1) = (0 : ℂ) := by
    simp [prodVec, Pi.add_apply, zeroKet_zero, zeroKet_one, oneKet_zero, oneKet_one]
  have h01 := congrArg (fun v => v (0, 1)) hclone
  rw [hL, hR] at h01
  exact one_ne_zero h01

/-- The density matrix of a product vector is the Kronecker product of the factors':
`|φ⊗χ⟩⟨φ⊗χ| = |φ⟩⟨φ| ⊗ |χ⟩⟨χ|`. -/
private theorem ketBra_prodVec (φ χ : Fin 2 → ℂ) :
    ketBra (prodVec φ χ) = ketBra φ ⊗ₖ ketBra χ := by
  ext p q
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  simp [ketBra, prodVec, Matrix.kronecker_apply, star_mul]
  <;> ring

/-- **A product pure state has a pure reduced state**: tracing out the first qubit of
`|φ⊗χ⟩⟨φ⊗χ|` (with `φ` normalized) gives the pure state `|χ⟩⟨χ|` — in contrast to the Bell
states, whose reduced states are maximally mixed. -/
theorem partialTraceLeft_ketBra_prodVec (φ χ : Fin 2 → ℂ)
    (hφ : ∑ i, star (φ i) * φ i = 1) :
    partialTraceLeft (ketBra (prodVec φ χ)) = ketBra χ := by
  rw [ketBra_prodVec, partialTraceLeft_kronecker, ketBra_trace_eq_one φ hφ, one_smul]

/-- **A product pure state has a pure reduced state**: tracing out the second qubit of
`|φ⊗χ⟩⟨φ⊗χ|` (with `χ` normalized) gives the pure state `|φ⟩⟨φ|`. -/
theorem partialTraceRight_ketBra_prodVec (φ χ : Fin 2 → ℂ)
    (hχ : ∑ i, star (χ i) * χ i = 1) :
    partialTraceRight (ketBra (prodVec φ χ)) = ketBra φ := by
  rw [ketBra_prodVec, partialTraceRight_kronecker, ketBra_trace_eq_one χ hχ, one_smul]

end

end PhysicsLib.QuantumMechanics