import Mathlib
import PhysicsLib.QuantumMechanics.PauliMatrices

/-!
# Spin-1/2 rotations about the z axis

The spin-1/2 rotation operator about the z-axis by angle θ is

`R_z(θ) = exp(-i θ σ_z / 2) = cos(θ/2) I - i sin(θ/2) σ_z
       = diag(e^{-iθ/2}, e^{iθ/2}) = [[cos(θ/2) - i sin(θ/2), 0], [0, cos(θ/2) + i sin(θ/2)]]`.

We prove the closed form, the diagonal form and `R_z(0) = I`. Unitarity and the statement
that `R_z(θ)` is the *matrix exponential* of its generator `-i θ σ_z / 2` are recorded in
TODO.md: the former needs care with `simp` rewriting `↑(Real.cos x)` to `Complex.cos (↑x)`,
and the latter needs a norm instance on `Matrix (Fin 2) (Fin 2) ℂ`, which Mathlib
deliberately does not provide canonically.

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

end PhysicsLib.QuantumMechanics