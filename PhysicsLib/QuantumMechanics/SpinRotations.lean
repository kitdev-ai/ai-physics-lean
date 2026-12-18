import Mathlib
import PhysicsLib.QuantumMechanics.PauliMatrices

/-!
# Spin-1/2 rotations about the z axis

The spin-1/2 rotation operator about the z-axis by angle θ is

`R_z(θ) = exp(-i θ σ_z / 2) = cos(θ/2) I - i sin(θ/2) σ_z
       = diag(e^{-iθ/2}, e^{iθ/2}) = [[cos(θ/2) - i sin(θ/2), 0], [0, cos(θ/2) + i sin(θ/2)]]`.

We prove the closed form, the diagonal form, `R_z(0) = I`, unitarity, the group law
`R_z(θ₁) R_z(θ₂) = R_z(θ₁ + θ₂)`, the `2π`-rotation sign (spinors pick up `-I` under a
full turn) and `R_z(π) = -i σ_z`. The statement that `R_z(θ)` is the *matrix exponential*
of its generator `-i θ σ_z / 2` is recorded in TODO.md: it needs a norm instance on
`Matrix (Fin 2) (Fin 2) ℂ`, which Mathlib deliberately does not provide canonically.

Source: J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed. (2020),
Ch. 1 (Spin 1/2); M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum
Information*, CUP (2010), Ch. 4 (single-qubit gates).
-/

open Matrix

namespace PhysicsLib.QuantumMechanics

/-- The spin-1/2 rotation about the z-axis by angle θ, in closed form:
`R_z(θ) = cos(θ/2) I - i sin(θ/2) σ_z`. Source: Sakurai & Napolitano, MQM (2020), Ch. 1. -/
noncomputable def spinRotZ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliZ

theorem spinRotZ_zero : spinRotZ 0 = 1 := by
  simp [spinRotZ]

/-- The diagonal form `R_z(θ) = diag(cos(θ/2) - i sin(θ/2), cos(θ/2) + i sin(θ/2))`. -/
theorem spinRotZ_eq_diag (θ : ℝ) :
    spinRotZ θ = Matrix.diagonal
      ![(Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ),
        (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinRotZ, pauliZ, Matrix.diagonal, Matrix.smul_apply, smul_eq_mul]

/-- The product `(cos(θ/2) - i sin(θ/2)) * (cos(θ/2) + i sin(θ/2)) = 1`. -/
private theorem cos_half_isq_mul (θ : ℝ) :
    ((Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ)) *
      ((Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ)) = 1 := by
  have hI2 : Complex.I ^ 2 = -1 := by
    rw [pow_two]
    exact Complex.I_mul_I
  have h1 : ((Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ)) *
      ((Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ)) =
      (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 := by
    ring_nf
    rw [hI2]
    ring
  rw [h1, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    Real.cos_sq_add_sin_sq]
  simp

/-- `R_z(θ)` is unitary: `R_z(θ) R_z(θ)ᴴ = I`. -/
theorem spinRotZ_mem_unitaryGroup (θ : ℝ) : spinRotZ θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  simp only [spinRotZ]
  set c := Real.cos (θ / 2)
  set s := Real.sin (θ / 2)
  rw [Matrix.mem_unitaryGroup_iff]
  -- `star R_z(θ) = cos(θ/2) I + i sin(θ/2) σ_z`
  have hstar : star ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * (s : ℂ)) • pauliZ) =
      (c : ℂ) • 1 + (Complex.I * (s : ℂ)) • pauliZ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliZ]
  rw [hstar]
  -- `(c - i s)(c + i s) = c² + s² = 1`
  have hprod : ((c : ℂ) - Complex.I * (s : ℂ)) * ((c : ℂ) + Complex.I * (s : ℂ)) = 1 := by
    have hI2 : Complex.I ^ 2 = -1 := by
      rw [pow_two]
      exact Complex.I_mul_I
    have h1 : ((c : ℂ) - Complex.I * (s : ℂ)) * ((c : ℂ) + Complex.I * (s : ℂ)) =
        (c : ℂ) ^ 2 + (s : ℂ) ^ 2 := by
      ring_nf
      rw [hI2]
      ring
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    rw [h1, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hcs]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, pauliZ, Fin.sum_univ_two]
  · exact hprod
  · rw [mul_comm]
    exact hprod

/-- `(c₁ - i s₁)(c₂ - i s₂) = (c₁c₂ - s₁s₂) - i(s₁c₂ + c₁s₂)` for real `cᵢ, sᵢ`. -/
private theorem mul_half_angle (c₁ s₁ c₂ s₂ : ℝ) :
    ((c₁ : ℂ) - Complex.I * (s₁ : ℂ)) * ((c₂ : ℂ) - Complex.I * (s₂ : ℂ)) =
    ((c₁ * c₂ - s₁ * s₂ : ℝ) : ℂ) - Complex.I * ((s₁ * c₂ + c₁ * s₂ : ℝ) : ℂ) := by
  have hI2 : Complex.I ^ 2 = -1 := by
    rw [pow_two]
    exact Complex.I_mul_I
  push_cast
  ring_nf
  rw [hI2]
  ring

/-- `(c₁ + i s₁)(c₂ + i s₂) = (c₁c₂ - s₁s₂) + i(s₁c₂ + c₁s₂)` for real `cᵢ, sᵢ`. -/
private theorem mul_half_angle_add (c₁ s₁ c₂ s₂ : ℝ) :
    ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) * ((c₂ : ℂ) + Complex.I * (s₂ : ℂ)) =
    ((c₁ * c₂ - s₁ * s₂ : ℝ) : ℂ) + Complex.I * ((s₁ * c₂ + c₁ * s₂ : ℝ) : ℂ) := by
  have hI2 : Complex.I ^ 2 = -1 := by
    rw [pow_two]
    exact Complex.I_mul_I
  push_cast
  ring_nf
  rw [hI2]
  ring

/-- The group law: `R_z(θ₁) R_z(θ₂) = R_z(θ₁ + θ₂)`. -/
theorem spinRotZ_add (θ₁ θ₂ : ℝ) : spinRotZ θ₁ * spinRotZ θ₂ = spinRotZ (θ₁ + θ₂) := by
  rw [spinRotZ_eq_diag θ₁, spinRotZ_eq_diag θ₂, spinRotZ_eq_diag (θ₁ + θ₂),
    Matrix.diagonal_mul_diagonal']
  congr 1
  ext i
  fin_cases i
  · have hhalf : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
    rw [hhalf, Real.cos_add, Real.sin_add]
    exact mul_half_angle _ _ _ _
  · have hhalf : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
    rw [hhalf, Real.cos_add, Real.sin_add]
    exact mul_half_angle_add _ _ _ _

/-- A full turn gives `-I`: spinors pick up a sign under a `2π` rotation (the 720° property
of spin 1/2). -/
theorem spinRotZ_two_pi : spinRotZ (2 * Real.pi) = -1 := by
  have hhalf : 2 * Real.pi / 2 = Real.pi := by ring
  rw [spinRotZ, hhalf, Real.cos_pi, Real.sin_pi]
  simp

/-- A half turn about z is `-i σ_z`. -/
theorem spinRotZ_pi : spinRotZ Real.pi = -(Complex.I • pauliZ) := by
  rw [spinRotZ, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

end PhysicsLib.QuantumMechanics