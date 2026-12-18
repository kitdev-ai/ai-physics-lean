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

/-! ### Variance of an observable -/

/-- The **variance** (dispersion) of the observable `A` in the state `ρ`,
`Var_ρ(A) = ⟨A²⟩_ρ - ⟨A⟩_ρ² = tr(ρA²) - tr(ρA)²`, a real number for Hermitian `A`.
Source: Nielsen & Chuang, QCI (2010), §2.4 (variance of an observable). -/
noncomputable def variance (ρ A : Matrix n n ℂ) : ℝ :=
  (expectationDM ρ (A * A) - expectationDM ρ A ^ 2).re

/-- **The variance of an observable is non-negative**: `Var_ρ(A) ≥ 0` for every density
matrix `ρ` and Hermitian `A`. Completing the square: with the real number `a = tr(ρA)` and
`B = A - a•1`, one has `Var_ρ(A) = tr(ρB²) = tr(BρBᴴ)`, the trace of a positive semidefinite
matrix. Source: Nielsen & Chuang, QCI (2010), §2.4; the standard `E[X²] ≥ E[X]²` argument. -/
theorem variance_nonneg [DecidableEq n] (ρ A : Matrix n n ℂ) (hρ : IsDensityMatrix ρ)
    (hA : A.IsHermitian) : 0 ≤ variance ρ A := by
  obtain ⟨hHer, hPSD, htr⟩ := hρ
  have hAeq : Aᴴ = A := hA
  show 0 ≤ (expectationDM ρ (A * A) - expectationDM ρ A ^ 2).re
  set a := expectationDM ρ A with ha_def
  have ha_real : star a = a := expectationDM_isReal ρ A hHer hA
  -- completing the square: `B = A - a•1` is Hermitian
  set B := A - a • (1 : Matrix n n ℂ) with hB_def
  have hone : (a • (1 : Matrix n n ℂ))ᴴ = a • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases h : i = j
    · simp [Matrix.conjTranspose_apply, ha_real, h]
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  have hBher : Bᴴ = B := by
    rw [hB_def, Matrix.conjTranspose_sub, hone, hAeq]
  -- completing the square: `tr(ρB²) = tr(ρA²) - a²` (using `tr(ρ) = 1`)
  have hid : (ρ * (B * B)).trace = (ρ * (A * A)).trace - a ^ 2 := by
    have hBB : ρ * (B * B) = ρ * (A * A) - a • (ρ * A) - a • (ρ * A) + a ^ 2 • ρ := by
      have e1 : A * (a • (1 : Matrix n n ℂ)) = a • A := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      have e2 : (a • (1 : Matrix n n ℂ)) * A = a • A := by
        rw [Matrix.smul_mul, Matrix.one_mul]
      have e3 : (a • (1 : Matrix n n ℂ)) * (a • (1 : Matrix n n ℂ)) =
          a ^ 2 • (1 : Matrix n n ℂ) := by
        rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← pow_two]
      calc ρ * (B * B) = ρ * ((A - a • 1) * (A - a • 1)) := by rw [hB_def]
        _ = ρ * (A * A - A * (a • 1) - (a • 1) * A + (a • 1) * (a • 1)) := by
            congr 1
            simp only [Matrix.sub_mul, Matrix.mul_sub]
            abel
        _ = ρ * (A * A - a • A - a • A + a ^ 2 • 1) := by rw [e1, e2, e3]
        _ = ρ * (A * A) - a • (ρ * A) - a • (ρ * A) + a ^ 2 • ρ := by
            simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    rw [hBB]
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr]
    have ha_def' : a = (ρ * A).trace := rfl
    rw [← ha_def']
    ring
  -- cyclicity of the trace: `tr(ρB²) = tr(BρBᴴ)`
  have hcyc : (ρ * (B * B)).trace = (B * ρ * Bᴴ).trace := by
    have h1 : B * ρ * Bᴴ = B * ρ * B := by rw [hBher]
    rw [h1]
    calc (ρ * (B * B)).trace
        = ((ρ * B) * B).trace := by rw [← Matrix.mul_assoc]
      _ = (B * (ρ * B)).trace := Matrix.trace_mul_comm (ρ * B) B
      _ = (B * ρ * B).trace := by rw [Matrix.mul_assoc]
  -- `BρBᴴ` is positive semidefinite, so its trace is a non-negative real
  have htrace : 0 ≤ (B * ρ * Bᴴ).trace :=
    (hPSD.mul_mul_conjTranspose_same B).trace_nonneg
  show 0 ≤ ((ρ * (A * A)).trace - a ^ 2).re
  rw [← hid, hcyc]
  exact (Complex.nonneg_iff.mp htrace).1

end PhysicsLib.QuantumMechanics