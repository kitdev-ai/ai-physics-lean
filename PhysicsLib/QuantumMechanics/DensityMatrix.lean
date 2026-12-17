import Mathlib

/-!
# Density matrices and purity

Finite-dimensional density matrices (density operators): a `Matrix n n ℂ` that is Hermitian,
positive semidefinite and of trace one. The file develops:

* the predicate `IsDensityMatrix` and the pure-state projectors `ketBra ψ = |ψ⟩⟨ψ|`;
* that `|ψ⟩⟨ψ|` is a density matrix for every unit vector `ψ` (Hermitian, positive
  semidefinite, trace one), and that it is idempotent;
* the maximally mixed qubit state `I / 2`;
* the purity `tr(ρ²)`: it lies in `[0, 1]` for every density matrix, and equals `1` for
  pure states (N&C Exercise 2.71).

Positive semidefiniteness uses Mathlib's `Matrix.PosSemidef`, whose order on `ℂ` is the
one scoped under `ComplexOrder` (`open scoped ComplexOrder` below).

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*,
Cambridge University Press (2010), §2.4 "The density operator", §2.4.2 "General properties
of the density operator", Postulate 1 and Exercise 2.71.
-/

open Matrix

open scoped ComplexOrder

namespace PhysicsLib.QuantumMechanics

variable {n : Type*}

/-- The rank-one projector `|ψ⟩⟨ψ|` of a state vector `ψ : n → ℂ`, with entries
`(|ψ⟩⟨ψ|)ᵢⱼ = ψᵢ * conj(ψⱼ)`. For a unit vector this is the density matrix of the pure
state `ψ`. Source: Nielsen & Chuang, QCI (2010), §2.4.1, Eq. (2.138). -/
def ketBra (ψ : n → ℂ) : Matrix n n ℂ := fun i j => ψ i * star (ψ j)

theorem ketBra_isHermitian (ψ : n → ℂ) : (ketBra ψ).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp [ketBra, Matrix.conjTranspose_apply, star_mul]

/-- The quadratic form of `|ψ⟩⟨ψ|` is `|⟨x|ψ⟩|² ≥ 0`, so the projector is positive
semidefinite (Mathlib's `Matrix.posSemidef_vecMulVec_self_star`). Source: Nielsen & Chuang,
QCI (2010), §2.4.2. -/
theorem ketBra_posSemidef (ψ : n → ℂ) : (ketBra ψ).PosSemidef :=
  posSemidef_vecMulVec_self_star ψ

section
variable [Fintype n]

/-- A density matrix (density operator) on an `n`-dimensional complex state space is a
Hermitian, positive semidefinite matrix of trace one. Source: Nielsen & Chuang, QCI (2010),
§2.4, Postulate 1. -/
def IsDensityMatrix (ρ : Matrix n n ℂ) : Prop :=
  ρ.IsHermitian ∧ ρ.PosSemidef ∧ ρ.trace = 1

theorem ketBra_trace (ψ : n → ℂ) : (ketBra ψ).trace = ∑ i, ψ i * star (ψ i) := by
  simp [ketBra, Matrix.trace]

theorem ketBra_trace_eq_one (ψ : n → ℂ) (hψ : ∑ i, star (ψ i) * ψ i = 1) :
    (ketBra ψ).trace = 1 := by
  rw [ketBra_trace]
  have hcomm : ∑ i, ψ i * star (ψ i) = ∑ i, star (ψ i) * ψ i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hcomm, hψ]

/-- A normalized state vector gives a density matrix: `|ψ⟩⟨ψ|` is Hermitian, positive
semidefinite and of trace one. Source: Nielsen & Chuang, QCI (2010), §2.4.1. -/
theorem isDensityMatrix_ketBra (ψ : n → ℂ) (hψ : ∑ i, star (ψ i) * ψ i = 1) :
    IsDensityMatrix (ketBra ψ) :=
  ⟨ketBra_isHermitian ψ, ketBra_posSemidef ψ, ketBra_trace_eq_one ψ hψ⟩

/-- Pure-state projectors are idempotent: `(|ψ⟩⟨ψ|)² = |ψ⟩⟨ψ|` for unit `ψ`. -/
theorem ketBra_mul_ketBra (ψ : n → ℂ) (hψ : ∑ i, star (ψ i) * ψ i = 1) :
    ketBra ψ * ketBra ψ = ketBra ψ := by
  ext i j
  simp only [ketBra, Matrix.mul_apply]
  calc ∑ k, ψ i * star (ψ k) * (ψ k * star (ψ j))
      = ∑ k, ψ i * (star (ψ k) * ψ k) * star (ψ j) :=
        Finset.sum_congr rfl fun k _ => by ring
    _ = ψ i * (∑ k, star (ψ k) * ψ k) * star (ψ j) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = ψ i * star (ψ j) := by rw [hψ, mul_one]

/-- The purity of a matrix `ρ`, the real part of `tr(ρ²)`. For a density matrix the purity
is real and lies in `[0, 1]`, with value `1` exactly for pure states. Source: Nielsen &
Chuang, QCI (2010), §2.4.2 and Exercise 2.71. -/
noncomputable def purity (ρ : Matrix n n ℂ) : ℝ := ((ρ * ρ).trace).re

/-- The purity of a pure state `|ψ⟩⟨ψ|` is one. -/
theorem purity_ketBra (ψ : n → ℂ) (hψ : ∑ i, star (ψ i) * ψ i = 1) : purity (ketBra ψ) = 1 := by
  have h : ketBra ψ * ketBra ψ = ketBra ψ := ketBra_mul_ketBra ψ hψ
  simp only [purity, h, ketBra_trace_eq_one ψ hψ]
  simp

section
variable [DecidableEq n]

/-- For a Hermitian matrix the purity `tr(ρ²)` is the sum of the squares of its eigenvalues. -/
theorem purity_eq_sum_eigenvalues_sq (ρ : Matrix n n ℂ) (hHer : ρ.IsHermitian) :
    purity ρ = ∑ i, (hHer.eigenvalues i) ^ 2 := by
  set U := hHer.eigenvectorUnitary
  set D := (Matrix.diagonal (((↑) : ℝ → ℂ) ∘ hHer.eigenvalues) : Matrix n n ℂ)
  have hdec : ρ = (U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ) := by
    rw [hHer.spectral_theorem]
    rfl
  have hUU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hsq : ρ * ρ = (U : Matrix n n ℂ) * (D * D) * star (U : Matrix n n ℂ) := by
    rw [hdec]
    have e : ((U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)) *
        ((U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)) =
        (U : Matrix n n ℂ) * D * (star (U : Matrix n n ℂ) * U) * D * star (U : Matrix n n ℂ) := by
      simp only [Matrix.mul_assoc]
    rw [e, hUU, mul_one]
    simp only [Matrix.mul_assoc]
  have htrace : (ρ * ρ).trace = ((∑ i, hHer.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    rw [hsq, Matrix.trace_mul_cycle, hUU, one_mul]
    rw [Matrix.diagonal_mul_diagonal', Matrix.trace_diagonal]
    simp only [Function.comp_apply]
    have hpoint : ∀ i, (hHer.eigenvalues i : ℂ) * (hHer.eigenvalues i : ℂ) =
        ((hHer.eigenvalues i ^ 2 : ℝ) : ℂ) := by
      intro i
      push_cast
      ring
    rw [Finset.sum_congr rfl fun i _ => hpoint i]
    push_cast
    rfl
  show ((ρ * ρ).trace).re = ∑ i, (hHer.eigenvalues i) ^ 2
  rw [htrace]
  exact Complex.ofReal_re _

/-- The purity of a density matrix is at most one (N&C Exercise 2.71). -/
theorem purity_le_one (ρ : Matrix n n ℂ) (hρ : IsDensityMatrix ρ) : purity ρ ≤ 1 := by
  obtain ⟨hHer, hPSD, htr⟩ := hρ
  rw [purity_eq_sum_eigenvalues_sq ρ hHer]
  have hge : 0 ≤ hHer.eigenvalues := hHer.posSemidef_iff_eigenvalues_nonneg.mp hPSD
  have hsum' : ∑ i, hHer.eigenvalues i = 1 := by
    have hsum : ∑ i, (hHer.eigenvalues i : ℂ) = 1 := by
      have := hHer.trace_eq_sum_eigenvalues
      rw [htr] at this
      exact this.symm
    exact_mod_cast hsum
  calc ∑ i, (hHer.eigenvalues i) ^ 2
      ≤ ∑ i, hHer.eigenvalues i :=
        Finset.sum_le_sum fun i _ => by
          have h0 : 0 ≤ hHer.eigenvalues i := hge i
          have h1 : hHer.eigenvalues i ≤ 1 := by
            calc hHer.eigenvalues i
                ≤ ∑ j, hHer.eigenvalues j :=
                  Finset.single_le_sum (fun j _ => hge j) (Finset.mem_univ i)
              _ = 1 := hsum'
          nlinarith
    _ = 1 := hsum'

/-- The purity of a density matrix is non-negative. -/
theorem purity_nonneg (ρ : Matrix n n ℂ) (hρ : IsDensityMatrix ρ) : 0 ≤ purity ρ := by
  obtain ⟨hHer, _, _⟩ := hρ
  rw [purity_eq_sum_eigenvalues_sq ρ hHer]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

end

end

/-! ### Examples -/

/-- The computational basis state `|0⟩⟨0|` of a qubit. Source: Nielsen & Chuang, QCI
(2010), §2.1. -/
noncomputable def rho0 : Matrix (Fin 2) (Fin 2) ℂ := ketBra ![1, 0]

theorem rho0_eq : rho0 = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho0, ketBra]

theorem rho0_isDensityMatrix : IsDensityMatrix rho0 :=
  isDensityMatrix_ketBra ![1, 0] (by simp [Fin.sum_univ_two])

/-- The maximally mixed qubit state `I / 2`. Source: Nielsen & Chuang, QCI (2010),
§2.4.2. -/
noncomputable def maxMixed2 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • 1

theorem maxMixed2_eq : maxMixed2 = !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [maxMixed2]

theorem maxMixed2_isHermitian : maxMixed2.IsHermitian := by
  rw [maxMixed2_eq, Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

theorem maxMixed2_posSemidef : maxMixed2.PosSemidef := by
  have hdiag : maxMixed2 = Matrix.diagonal (fun _ : Fin 2 => (1 / 2 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [maxMixed2, Matrix.diagonal]
  have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
    rw [RCLike.le_iff_re_im]
    simp
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> exact hhalf

theorem maxMixed2_trace : maxMixed2.trace = 1 := by
  simp only [maxMixed2, Matrix.trace, Fin.sum_univ_two]
  norm_num

theorem maxMixed2_isDensityMatrix : IsDensityMatrix maxMixed2 :=
  ⟨maxMixed2_isHermitian, maxMixed2_posSemidef, maxMixed2_trace⟩

end PhysicsLib.QuantumMechanics