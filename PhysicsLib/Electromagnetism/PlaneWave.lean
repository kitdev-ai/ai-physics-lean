import Mathlib
import Physlib.Electromagnetism.Dynamics.Basic
import Physlib.SpaceAndTime.Space.Derivatives.Curl
import PhysicsLib.Electromagnetism.VectorCalculus

/-!
# Plane-wave solutions of the vacuum wave equation

A linearly polarized plane-wave electric field propagating with wave vector `k0` and
angular frequency `ω` is
`E(t, x) = cos(⟪x, k0⟫ - ω t) E₀`,
with amplitude `E₀` and phase `⟪x, k0⟫ - ω t` (Griffiths, *Introduction to
Electrodynamics*, 4th edn., §9.1; Jackson, *Classical Electrodynamics*, 3rd edn., §6.1).

This file proves, componentwise in Cartesian coordinates:
* the time derivative `∂ₜ E_j = ω sin(phase) E₀_j` and its second derivative, and the
  spatial derivative `∂ᵢ E_j = -sin(phase) k₀ᵢ E₀_j`;
* the field is divergence-free when the amplitude is transverse (`⟪k0, E0⟫ = 0`);
* the Helmholtz relation `Δ E_j = -‖k0‖² E_j`;
* the wave equation `∂ₜ² E = c² Δ E` when `ω = c ‖k0‖`;
* pointwise transversality of the field to the direction of propagation.

The field is `ℝ`-timed and `Space 3`-positioned, valued in `EuclideanSpace ℝ (Fin 3)`
via Physlib's `Space.basis.repr`, matching Physlib's `Electromagnetism.ElectricField`
convention (up to the use of plain `ℝ` for time instead of Physlib's `Time` structure).

Main references:
* D. J. Griffiths, *Introduction to Electrodynamics*, 4th edn., Cambridge University
  Press, 2013, §9.1.
* J. D. Jackson, *Classical Electrodynamics*, 3rd edn., Wiley, 1998, §6.1.
-/

namespace PhysicsLib

open Electromagnetism Space

/-- A linearly polarized plane-wave electric field with amplitude `E0`, wave vector `k0`
and angular frequency `ω`:
`E(t, x) = cos(⟪x, k0⟫_ℝ - ω t) • E0` (Griffiths, *Introduction to Electrodynamics*,
§9.1). The value is taken in `EuclideanSpace ℝ (Fin 3)` via `Space.basis.repr`. -/
noncomputable def planeWaveE (E0 k0 : Space 3) (ω : ℝ) :
    ℝ → Space 3 → EuclideanSpace ℝ (Fin 3) :=
  fun t x => Real.cos (inner ℝ x k0 - ω * t) • basis.repr E0

/-- The `j`-th Cartesian component of the plane wave:
`E(t, x) j = cos(⟪x, k0⟫ - ω t) * E0 j`. -/
@[simp]
lemma planeWaveE_apply (E0 k0 : Space 3) (ω : ℝ) (t : ℝ) (x : Space 3) (j : Fin 3) :
    (planeWaveE E0 k0 ω t x) j = Real.cos (inner ℝ x k0 - ω * t) * E0 j := by
  simp [planeWaveE, PiLp.smul_apply, Space.basis_repr_apply]

/-- The phase `τ ↦ ⟪x, k0⟫ - ω τ` has derivative `-ω` in time. -/
lemma hasDerivAt_phase_time (k0 : Space 3) (ω : ℝ) (x : Space 3) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => inner ℝ x k0 - ω * τ) (-ω) t := by
  have h1 : HasDerivAt (fun τ : ℝ => ω * τ) ω t := by
    simpa using HasDerivAt.const_mul ω (hasDerivAt_id t)
  convert (hasDerivAt_const t (inner ℝ x k0)).sub h1 using 1
  ring

/-- First time derivative of the `j`-th component of the plane wave:
`∂ₜ E_j(t, x) = ω sin(⟪x, k0⟫ - ω t) * E0 j`. -/
lemma deriv_planeWaveE_time (E0 k0 : Space 3) (ω : ℝ) (t : ℝ) (x : Space 3) (j : Fin 3) :
    deriv (fun τ => (planeWaveE E0 k0 ω τ x) j) t =
      ω * Real.sin (inner ℝ x k0 - ω * t) * E0 j := by
  have hcomp : HasDerivAt (fun τ => Real.cos (inner ℝ x k0 - ω * τ) * E0 j)
      ((-Real.sin (inner ℝ x k0 - ω * t) * -ω) * E0 j) t :=
    (hasDerivAt_phase_time k0 ω x t).cos.mul_const (E0 j)
  have hf : (fun τ => (planeWaveE E0 k0 ω τ x) j) =
      (fun τ => Real.cos (inner ℝ x k0 - ω * τ) * E0 j) := by
    ext τ
    simp [planeWaveE, PiLp.smul_apply, Space.basis_repr_apply]
  rw [hf, hcomp.deriv]
  ring

/-- Second time derivative of the `j`-th component of the plane wave:
`∂ₜ² E_j(t, x) = -ω² cos(⟪x, k0⟫ - ω t) * E0 j`. -/
lemma deriv2_planeWaveE_time (E0 k0 : Space 3) (ω : ℝ) (t : ℝ) (x : Space 3) (j : Fin 3) :
    deriv (deriv (fun σ => (planeWaveE E0 k0 ω σ x) j)) t =
      -ω ^ 2 * Real.cos (inner ℝ x k0 - ω * t) * E0 j := by
  have hf : deriv (fun σ => (planeWaveE E0 k0 ω σ x) j) =
      (fun τ => ω * Real.sin (inner ℝ x k0 - ω * τ) * E0 j) := by
    ext τ
    exact deriv_planeWaveE_time E0 k0 ω τ x j
  rw [hf]
  have h2 := (HasDerivAt.const_smul ω (hasDerivAt_phase_time k0 ω x t).sin).mul_const (E0 j)
  have h3 : HasDerivAt (fun τ => ω * Real.sin (inner ℝ x k0 - ω * τ) * E0 j)
      ((ω * (Real.cos (inner ℝ x k0 - ω * t) * -ω)) * E0 j) t := h2
  rw [h3.deriv]
  ring

/-- The phase `y ↦ ⟪y, k0⟫ - ω t` has Fréchet derivative `innerSL ℝ k0` in space. -/
lemma hasFDerivAt_phase_space (k0 : Space 3) (ω t : ℝ) (x : Space 3) :
    HasFDerivAt (fun y : Space 3 => inner ℝ y k0 - ω * t) (innerSL ℝ k0) x := by
  have h1 : HasFDerivAt (fun y : Space 3 => inner ℝ y k0) (innerSL ℝ k0) x := by
    have hcoord : (fun y : Space 3 => inner ℝ y k0) = innerSL ℝ k0 := by
      ext y
      simp only [innerSL_apply_apply]
      exact real_inner_comm _ _
    rw [hcoord]
    exact (innerSL ℝ k0).hasFDerivAt
  convert h1.sub (hasFDerivAt_const (ω * t) x) using 1
  simp

/-- The `i`-th spatial partial derivative of the `j`-th component of the plane wave:
`∂[i] E_j(t, ·)(x) = -sin(⟪x, k0⟫ - ω t) * k0 i * E0 j`. -/
lemma deriv_planeWaveE_comp (E0 k0 : Space 3) (ω t : ℝ) (x : Space 3) (i j : Fin 3) :
    ∂[i] (fun y => (planeWaveE E0 k0 ω t y) j) x =
      -Real.sin (inner ℝ x k0 - ω * t) * k0 i * E0 j := by
  have hcomp : HasFDerivAt (fun y : Space 3 => (planeWaveE E0 k0 ω t y) j)
      (E0 j • (-Real.sin (inner ℝ x k0 - ω * t) • innerSL ℝ k0)) x := by
    convert ((hasFDerivAt_phase_space k0 ω t x).cos.mul_const (E0 j)) using 1
    ext y
    simp [planeWaveE, PiLp.smul_apply, Space.basis_repr_apply]
  rw [Space.deriv_eq_fderiv_basis, hcomp.fderiv]
  simp only [IsSMulApply.smul_apply, smul_eq_mul, innerSL_apply_apply, Space.inner_basis]
  ring

/-- **Transversality.** A plane wave whose amplitude is transverse to the wave vector
(`⟪k0, E0⟫ = 0`) is divergence-free at every time and position: `(∇ ⬝ E t) x = 0`.
This is Gauss's law for a charge-free plane wave (Griffiths, §9.1.2). -/
theorem planeWaveE_div_eq_zero (E0 k0 : Space 3) (ω : ℝ) (hE0 : inner ℝ k0 E0 = 0)
    (t : ℝ) (x : Space 3) :
    (∇ ⬝ planeWaveE E0 k0 ω t) x = 0 := by
  have hsum : ∑ i : Fin 3, -Real.sin (inner ℝ x k0 - ω * t) * (k0 i * E0 i) =
      -Real.sin (inner ℝ x k0 - ω * t) * inner ℝ k0 E0 := by
    rw [← Finset.mul_sum, ← Space.inner_eq_sum]
  calc (∇ ⬝ planeWaveE E0 k0 ω t) x
      = ∑ i : Fin 3, ∂[i] (fun y => (planeWaveE E0 k0 ω t y) i) x := by
        simp only [Space.div]
    _ = ∑ i : Fin 3, -Real.sin (inner ℝ x k0 - ω * t) * (k0 i * E0 i) := by
        congr 1
        ext i
        rw [deriv_planeWaveE_comp E0 k0 ω t x i i]
        ring
    _ = -Real.sin (inner ℝ x k0 - ω * t) * inner ℝ k0 E0 := hsum
    _ = 0 := by rw [hE0]; ring

/-- **Helmholtz relation.** Each component of a plane wave satisfies
`Δ E_j(t, ·)(x) = -‖k0‖² E_j(t, x)`: the spatial Laplacian of a plane wave is minus the
squared wave number times the wave (Griffiths, §9.1.2). -/
theorem planeWaveE_laplacian_comp (E0 k0 : Space 3) (ω t : ℝ) (x : Space 3) (j : Fin 3) :
    Space.laplacian (fun y => (planeWaveE E0 k0 ω t y) j) x =
      -(‖k0‖ ^ 2) * (planeWaveE E0 k0 ω t x) j := by
  simp only [Space.laplacian_eq_sum_snd_deriv]
  -- first spatial derivative of the component, as a function of the position
  have hinner (i : Fin 3) : Space.deriv i (fun y => (planeWaveE E0 k0 ω t y) j) =
      (fun y => -Real.sin (inner ℝ y k0 - ω * t) * k0 i * E0 j) := by
    ext y
    exact deriv_planeWaveE_comp E0 k0 ω t y i j
  have hsum : ∑ i : Fin 3, ∂[i] (∂[i] (fun y => (planeWaveE E0 k0 ω t y) j)) x =
      ∑ i : Fin 3, -Real.cos (inner ℝ x k0 - ω * t) * (k0 i * k0 i) * E0 j := by
    congr 1
    ext i
    rw [hinner i]
    have h2 : HasFDerivAt (fun y : Space 3 => -Real.sin (inner ℝ y k0 - ω * t) * k0 i * E0 j)
        (E0 j • (k0 i • (-((Real.cos (inner ℝ x k0 - ω * t)) • innerSL ℝ k0)))) x :=
      ((hasFDerivAt_phase_space k0 ω t x).sin.neg.mul_const (k0 i)).mul_const (E0 j)
    rw [Space.deriv_eq_fderiv_basis, h2.fderiv]
    simp only [IsSMulApply.smul_apply, _root_.neg_apply, smul_eq_mul, innerSL_apply_apply,
      Space.inner_basis]
    ring
  rw [hsum]
  have hfac : ∑ i : Fin 3, -Real.cos (inner ℝ x k0 - ω * t) * (k0 i * k0 i) * E0 j =
      -Real.cos (inner ℝ x k0 - ω * t) * E0 j * ∑ i : Fin 3, k0 i * k0 i := by
    have hre : (fun i => -Real.cos (inner ℝ x k0 - ω * t) * (k0 i * k0 i) * E0 j) =
        (fun i => (-Real.cos (inner ℝ x k0 - ω * t) * E0 j) * (k0 i * k0 i)) := by
      ext i
      ring
    rw [hre, ← Finset.mul_sum]
  rw [hfac, ← Space.inner_eq_sum, real_inner_self_eq_norm_sq, planeWaveE_apply]
  ring

/-- **Wave equation.** If `ω = c ‖k0‖`, each component of the plane wave satisfies the
vacuum wave equation `∂ₜ² E_j = c² Δ E_j` (Griffiths, §9.1.2). -/
theorem planeWaveE_wave_eq (𝓕 : FreeSpace) (E0 k0 : Space 3) (ω : ℝ)
    (hω : ω = (𝓕.c : ℝ) * ‖k0‖) (t : ℝ) (x : Space 3) (j : Fin 3) :
    deriv (deriv (fun σ => (planeWaveE E0 k0 ω σ x) j)) t =
      (𝓕.c : ℝ) ^ 2 * Space.laplacian (fun y => (planeWaveE E0 k0 ω t y) j) x := by
  rw [deriv2_planeWaveE_time E0 k0 ω t x j,
    planeWaveE_laplacian_comp E0 k0 ω t x j, planeWaveE_apply E0 k0 ω t x j, hω]
  ring

/-- **Pointwise transversality.** The plane-wave field is orthogonal to the wave vector
at every time and position: `∑ i, E(t, x) i * k0 i = 0`, whenever `⟪k0, E0⟫ = 0`. -/
theorem planeWaveE_transverse (E0 k0 : Space 3) (ω : ℝ) (hE0 : inner ℝ k0 E0 = 0)
    (t : ℝ) (x : Space 3) :
    ∑ i : Fin 3, (planeWaveE E0 k0 ω t x) i * k0 i = 0 := by
  have hsum : ∑ i : Fin 3, Real.cos (inner ℝ x k0 - ω * t) * (E0 i * k0 i) =
      Real.cos (inner ℝ x k0 - ω * t) * inner ℝ E0 k0 := by
    rw [← Finset.mul_sum, ← Space.inner_eq_sum]
  calc ∑ i : Fin 3, (planeWaveE E0 k0 ω t x) i * k0 i
      = ∑ i : Fin 3, Real.cos (inner ℝ x k0 - ω * t) * (E0 i * k0 i) := by
        congr 1
        ext i
        rw [planeWaveE_apply]
        ring
    _ = Real.cos (inner ℝ x k0 - ω * t) * inner ℝ E0 k0 := hsum
    _ = Real.cos (inner ℝ x k0 - ω * t) * inner ℝ k0 E0 := by
        rw [show inner ℝ E0 k0 = inner ℝ k0 E0 from real_inner_comm _ _]
    _ = 0 := by rw [hE0]; ring

end PhysicsLib