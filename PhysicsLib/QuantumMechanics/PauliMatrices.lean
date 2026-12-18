import Mathlib

/-!
# Pauli matrices

The three Pauli matrices σₓ, σᵧ, σ_z of spin-1/2 quantum mechanics, as complex `2 × 2`
matrices `Matrix (Fin 2) (Fin 2) ℂ`, together with their basic algebraic relations:

* each Pauli matrix is Hermitian and squares to the identity matrix;
* distinct Pauli matrices anticommute, and the cyclic commutators are
  `[σₓ, σᵧ] = 2i σ_z` and its cyclic variants;
* each Pauli matrix has trace zero.
* the Hadamard gate `H = [[1, 1], [1, -1]] / √2`: it is self-inverse (`H² = I`) and unitary,
  and conjugates the Pauli matrices as `H σ_z H = σₓ` and `H σₓ H = σ_z`.

These are the raw matrix forms used by the density-matrix and Bloch-vector developments in
this area. (The unitary-group versions of the Pauli gates, `Qubit.X`, `Qubit.Y`, `Qubit.Z`,
with their gate identities, live in Physlib's `QuantumInfo` library.)

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*,
Cambridge University Press (2010), §2.1.3 "The Pauli matrices" (Fig. 2.2); for the spin
context, J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed. (2020),
Ch. 1 "Spin 1/2 Systems".
-/

open Matrix

namespace PhysicsLib.QuantumMechanics

/-- The Pauli matrix σₓ = [[0, 1], [1, 0]], the qubit bit-flip operator about the x-axis.
Source: Nielsen & Chuang, QCI (2010), §2.1.3, Fig. 2.2. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix σᵧ = [[0, -i], [i, 0]], the qubit bit-phase-flip operator about the
y-axis. Source: Nielsen & Chuang, QCI (2010), §2.1.3, Fig. 2.2. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli matrix σ_z = [[1, 0], [0, -1]], the qubit phase-flip operator about the
z-axis. Source: Nielsen & Chuang, QCI (2010), §2.1.3, Fig. 2.2. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-! ### Hermiticity -/

theorem pauliX_isHermitian : pauliX.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.conjTranspose_apply, Complex.conj_I]

theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

/-! ### Each Pauli matrix squares to the identity -/

theorem pauliX_sq : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

theorem pauliY_sq : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY]

theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

/-! ### Anticommutation of distinct Pauli matrices -/

theorem pauliX_anticomm_pauliY : pauliX * pauliY + pauliY * pauliX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, Matrix.add_apply, Matrix.zero_apply]

theorem pauliY_anticomm_pauliZ : pauliY * pauliZ + pauliZ * pauliY = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, pauliZ, Matrix.add_apply, Matrix.zero_apply]

theorem pauliZ_anticomm_pauliX : pauliZ * pauliX + pauliX * pauliZ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, pauliX, Matrix.add_apply, Matrix.zero_apply]

/-! ### Cyclic products and commutators

The products σₓσᵧ = iσ_z etc., from which the commutator relations
`[σᵢ, σⱼ] = 2i εᵢⱼₖ σₖ` follow. -/

theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  simp [pauliX, pauliY, pauliZ]

theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  simp [pauliY, pauliZ, pauliX]

theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  simp [pauliZ, pauliX, pauliY]

theorem pauliX_commutator_pauliY :
    pauliX * pauliY - pauliY * pauliX = (2 * Complex.I : ℂ) • pauliZ := by
  have h : pauliY * pauliX = -(pauliX * pauliY) :=
    eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact pauliX_anticomm_pauliY)
  rw [h, pauliX_mul_pauliY, ← neg_smul, ← sub_smul]
  congr 1
  ring

theorem pauliY_commutator_pauliZ :
    pauliY * pauliZ - pauliZ * pauliY = (2 * Complex.I : ℂ) • pauliX := by
  have h : pauliZ * pauliY = -(pauliY * pauliZ) :=
    eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact pauliY_anticomm_pauliZ)
  rw [h, pauliY_mul_pauliZ, ← neg_smul, ← sub_smul]
  congr 1
  ring

theorem pauliZ_commutator_pauliX :
    pauliZ * pauliX - pauliX * pauliZ = (2 * Complex.I : ℂ) • pauliY := by
  have h : pauliX * pauliZ = -(pauliZ * pauliX) :=
    eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact pauliZ_anticomm_pauliX)
  rw [h, pauliZ_mul_pauliX, ← neg_smul, ← sub_smul]
  congr 1
  ring

/-! ### Trace zero -/

theorem pauliX_trace : pauliX.trace = 0 := by
  simp [pauliX, Matrix.trace, Fin.sum_univ_two]

theorem pauliY_trace : pauliY.trace = 0 := by
  simp [pauliY, Matrix.trace, Fin.sum_univ_two]

theorem pauliZ_trace : pauliZ.trace = 0 := by
  simp [pauliZ, Matrix.trace, Fin.sum_univ_two]

/-! ### Indexed family and the general relations -/

/-- The Pauli matrices as a family indexed by `Fin 3`: `pauliMat 0 = σₓ`,
`pauliMat 1 = σᵧ`, `pauliMat 2 = σ_z`. Source: Nielsen & Chuang, QCI (2010), §2.1.3. -/
def pauliMat (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i = 0 then pauliX else if i = 1 then pauliY else pauliZ

@[simp] theorem pauliMat_zero : pauliMat 0 = pauliX := by
  simp [pauliMat]

@[simp] theorem pauliMat_one : pauliMat 1 = pauliY := by
  simp [pauliMat]

@[simp] theorem pauliMat_two : pauliMat 2 = pauliZ := by
  simp [pauliMat]

/-- Every Pauli matrix squares to the identity: σᵢσᵢ = I.
Source: Nielsen & Chuang, QCI (2010), §2.1.3. -/
theorem pauliMat_sq (i : Fin 3) : pauliMat i * pauliMat i = 1 := by
  fin_cases i <;> simp [pauliMat, pauliX_sq, pauliY_sq, pauliZ_sq]

/-- Distinct Pauli matrices anticommute: σᵢσⱼ + σⱼσᵢ = 0 for i ≠ j.
Source: Nielsen & Chuang, QCI (2010), §2.1.3. -/
theorem pauliMat_anticomm (i j : Fin 3) (hij : i ≠ j) :
    pauliMat i * pauliMat j + pauliMat j * pauliMat i = 0 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simpa using pauliX_anticomm_pauliY
  · rw [add_comm]; simpa using pauliZ_anticomm_pauliX
  · rw [add_comm]; simpa using pauliX_anticomm_pauliY
  · exact absurd rfl hij
  · simpa using pauliY_anticomm_pauliZ
  · simpa using pauliZ_anticomm_pauliX
  · rw [add_comm]; simpa using pauliY_anticomm_pauliZ
  · exact absurd rfl hij

/-! ### The Hadamard gate -/

section

/-- The Hadamard gate `H = [[1, 1], [1, -1]] / √2`, the single-qubit gate mapping
`|0⟩ ↦ |+⟩` and `|1⟩ ↦ |-⟩`; it is its own inverse and conjugates σ_z to σₓ.
Source: Nielsen & Chuang, QCI (2010), §2.1.3 (Fig. 2.2, the Hadamard gate) and §4.1. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![(1 : ℂ), 1; 1, -1]

private theorem hadamard_coeff_sq :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * 2 = 1 := by
  have h : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) * 2 = 1 := by
    field_simp
    rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  exact_mod_cast h

private theorem m_mul_m :
    (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 1; 1, -1] =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;> ring

private theorem m_mul_pauliZ_mul_m :
    (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ) * pauliZ * !![1, 1; 1, -1] =
      (2 : ℂ) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX, pauliZ] <;> ring

private theorem m_mul_pauliX_mul_m :
    (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ) * pauliX * !![1, 1; 1, -1] =
      (2 : ℂ) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX, pauliZ] <;> ring

/-- The Hadamard gate is self-inverse: `H · H = I`. -/
theorem hadamard_sq : hadamard * hadamard = 1 := by
  simp only [hadamard]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, m_mul_m, smul_smul, hadamard_coeff_sq,
    one_smul]

private theorem hadamard_isHermitian : hadamard.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]

/-- The Hadamard gate is unitary: `H ∈ unitaryGroup`. -/
theorem hadamard_isUnitary : hadamard ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star hadamard = hadamard := by
    rw [Matrix.star_eq_conjTranspose]
    exact hadamard_isHermitian
  rw [hstar, hadamard_sq]

/-- Conjugation by Hadamard turns σ_z into σₓ: `H σ_z H = σₓ`. -/
theorem hadamard_mul_pauliZ_mul_hadamard : hadamard * pauliZ * hadamard = pauliX := by
  simp only [hadamard]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, m_mul_pauliZ_mul_m,
    smul_smul, hadamard_coeff_sq, one_smul]

/-- Conjugation by Hadamard turns σₓ into σ_z: `H σₓ H = σ_z` (the dual of `H σ_z H = σₓ`). -/
theorem hadamard_mul_pauliX_mul_hadamard : hadamard * pauliX * hadamard = pauliZ := by
  simp only [hadamard]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, m_mul_pauliX_mul_m,
    smul_smul, hadamard_coeff_sq, one_smul]

end

end PhysicsLib.QuantumMechanics