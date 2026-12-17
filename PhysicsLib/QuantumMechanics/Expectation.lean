import Mathlib
import PhysicsLib.QuantumMechanics.PauliMatrices
import PhysicsLib.QuantumMechanics.DensityMatrix

/-!
# Expectation values

The expectation value of an observable (a Hermitian matrix) is

* `⟨A⟩_ψ = ⟨ψ|A|ψ⟩ = ∑ᵢⱼ conj(ψᵢ) Aᵢⱼ ψⱼ` in a pure state `ψ` (`expectation`), and
* `⟨A⟩_ρ = tr(ρA)` in a mixed state `ρ` (`expectationDM`).

Both are real for Hermitian `A`: the expectation value of a Hermitian operator equals
its own complex conjugate. The two formulations agree: `tr(|ψ⟩⟨ψ| A) = ⟨ψ|A|ψ⟩`.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*,
Cambridge University Press (2010), §2.4 (expectation values as `tr(Mρ)`, Eq. (2.143));
for the pure-state form, D. J. Griffiths, *Introduction to Quantum Mechanics*, 2nd ed.
(2005), §3.1 (expectation values).
-/

open Matrix

open scoped ComplexOrder

namespace PhysicsLib.QuantumMechanics

variable {n : Type*} [Fintype n]

/-- The expectation value of the observable `A` in the pure state `ψ`,
`⟨A⟩_ψ = ⟨ψ|A|ψ⟩ = ∑ᵢⱼ conj(ψᵢ) Aᵢⱼ ψⱼ`.
Source: Nielsen & Chuang, QCI (2010), §2.4. -/
noncomputable def expectation (A : Matrix n n ℂ) (ψ : n → ℂ) : ℂ :=
  ∑ i, ∑ j, star (ψ i) * A i j * ψ j

/-- The expectation value of the observable `A` in the state `ρ`, `⟨A⟩_ρ = tr(ρA)`.
Source: Nielsen & Chuang, QCI (2010), §2.4, Eq. (2.143). -/
noncomputable def expectationDM (ρ A : Matrix n n ℂ) : ℂ := (ρ * A).trace

/-- **The expectation value of a Hermitian observable is real**: it equals its own complex
conjugate. Source: Nielsen & Chuang, QCI (2010), §2.4. -/
theorem expectation_isReal (A : Matrix n n ℂ) (hA : A.IsHermitian) (ψ : n → ℂ) :
    star (expectation A ψ) = expectation A ψ := by
  simp only [expectation, star_sum]
  have h1 : ∀ i j, star (star (ψ i) * A i j * ψ j) = star (ψ j) * A j i * ψ i := by
    intro i j
    simp [star_mul, hA.apply, mul_assoc]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
  rw [Finset.sum_comm]

/-- **The expectation value of a Hermitian observable in a Hermitian state is real**.
Source: Nielsen & Chuang, QCI (2010), §2.4. -/
theorem expectationDM_isReal (ρ A : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hA : A.IsHermitian) :
    star (expectationDM ρ A) = expectationDM ρ A := by
  simp only [expectationDM]
  have hH : (ρ * A)ᴴ = A * ρ := by
    have hrw : ρᴴ = ρ := hρ
    have haw : Aᴴ = A := hA
    rw [Matrix.conjTranspose_mul, hrw, haw]
  calc star ((ρ * A).trace)
      = ((ρ * A)ᴴ).trace := by
        simp only [Matrix.trace, star_sum, Matrix.diag, ← Matrix.conjTranspose_apply]
    _ = (A * ρ).trace := by rw [hH]
    _ = (ρ * A).trace := by rw [Matrix.trace_mul_comm]

/-- The two expectation-value formulations agree: `tr(|ψ⟩⟨ψ| A) = ⟨ψ|A|ψ⟩`. -/
theorem expectationDM_ketBra (ψ : n → ℂ) (A : Matrix n n ℂ) :
    expectationDM (ketBra ψ) A = expectation A ψ := by
  simp only [expectationDM, expectation, ketBra, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The expectation value is linear in the observable. -/
theorem expectation_add (A B : Matrix n n ℂ) (ψ : n → ℂ) :
    expectation (A + B) ψ = expectation A ψ + expectation B ψ := by
  simp only [expectation, Matrix.add_apply]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

/-- The expectation value of σₓ in any pure qubit state is real. -/
theorem expectation_pauliX_isReal (ψ : Fin 2 → ℂ) :
    star (expectation pauliX ψ) = expectation pauliX ψ :=
  expectation_isReal pauliX pauliX_isHermitian ψ

end PhysicsLib.QuantumMechanics