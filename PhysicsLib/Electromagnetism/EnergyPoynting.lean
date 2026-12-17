import Mathlib
import Physlib.Electromagnetism.Dynamics.Basic
import PhysicsLib.Electromagnetism.PlaneWave

/-!
# Energy density and Poynting vector of a plane wave

For the electromagnetic field in vacuum (SI units) the energy density is
`u = ε₀‖E‖²/2 + ‖B‖²/(2μ₀)` and the energy flux is the Poynting vector
`S = (E × B)/μ₀` (Griffiths, *Introduction to Electrodynamics*, 4th edn., Ch. 8
(Conservation Laws); Jackson, *Classical Electrodynamics*, 3rd edn., Ch. 6).

For a plane wave with electric amplitude `E0` and magnetic amplitude
`B0 = (k0 × E0)/ω` (the source-free Maxwell relation), this file proves:
* the energy density factorizes as `u(t, x) = cos²(phase) · u(E0, B0)`;
* **equipartition**: if `c‖B0‖ = ‖E0‖` then the electric and magnetic energy densities
  are equal at every time and position;
* **Lagrange's identity** `‖v × w‖² = ‖v‖²‖w‖² - (v · w)²` for vectors of `ℝ³`.

The Poynting-vector direction/magnitude results (`S = c·u` along `k0`) are recorded in
`TODO.md`; the definitions `poynting` and `planeWaveB` are in place for them.

Vectors of `EuclideanSpace ℝ (Fin 3)` are treated as `Fin 3 → ℝ` through
`WithLp.ofLp` where convenient; `crossProduct` is Mathlib's `crossProduct` on
`Fin 3 → R`.

Main references:
* D. J. Griffiths, *Introduction to Electrodynamics*, 4th edn., Cambridge University
  Press, 2013, Ch. 8 and §9.1.
* J. D. Jackson, *Classical Electrodynamics*, 3rd edn., Wiley, 1998, Ch. 6.
-/

namespace PhysicsLib

open Electromagnetism Space

/-- The energy density of the electromagnetic field in SI units:
`u = ε₀‖E‖²/2 + ‖B‖²/(2μ₀)` (Griffiths, *Introduction to Electrodynamics*, Ch. 8;
Jackson, *Classical Electrodynamics*, Ch. 6). -/
noncomputable def energyDensity (𝓕 : FreeSpace) (E B : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  𝓕.ε₀ * ‖E‖ ^ 2 / 2 + ‖B‖ ^ 2 / (2 * 𝓕.μ₀)

/-- The Poynting vector of the electromagnetic field in SI units:
`S = (E × B)/μ₀` (Griffiths, *Introduction to Electrodynamics*, Ch. 8;
Jackson, *Classical Electrodynamics*, Ch. 6). -/
noncomputable def poynting (𝓕 : FreeSpace) (E B : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((1 / 𝓕.μ₀) • crossProduct E B)

/-- The magnetic field of the plane wave with electric amplitude `E0`, wave vector `k0`
and angular frequency `ω`:
`B(t, x) = cos(⟪x, k0⟫ - ω t) • ((1/ω) (k0 × E0))`,
the source-free Maxwell relation between the amplitudes of a plane wave
(Griffiths, *Introduction to Electrodynamics*, §9.1.2). -/
noncomputable def planeWaveB (E0 k0 : Space 3) (ω : ℝ) :
    ℝ → Space 3 → EuclideanSpace ℝ (Fin 3) :=
  planeWaveE
    (basis.repr.symm (WithLp.toLp 2 ((1 / ω) • crossProduct (basis.repr k0) (basis.repr E0))))
    k0 ω

/-- The `j`-th Cartesian component of the plane-wave magnetic field. -/
@[simp]
lemma planeWaveB_apply (E0 k0 : Space 3) (ω : ℝ) (t : ℝ) (x : Space 3) (j : Fin 3) :
    (planeWaveB E0 k0 ω t x) j =
      Real.cos (inner ℝ x k0 - ω * t) *
        ((1 / ω) * crossProduct (basis.repr k0) (basis.repr E0) j) := by
  simp [planeWaveB, planeWaveE_apply, Space.basis_repr_symm_apply]

/-- The squared norm of a vector of `EuclideanSpace ℝ (Fin 3)` in terms of components. -/
lemma norm_sq_eq_sum (u : EuclideanSpace ℝ (Fin 3)) : ‖u‖ ^ 2 = ∑ i : Fin 3, u i * u i := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [Real.inner_apply]

/-- **Lagrange's identity** for the cross product in `ℝ³`:
`‖v × w‖² = ‖v‖²‖w‖² - (v · w)²`. -/
lemma norm_crossProduct_sq (v w : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (crossProduct v w)‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - (v ⬝ᵥ w) ^ 2 := by
  have h1 : ‖WithLp.toLp 2 (crossProduct v w)‖ ^ 2 =
      ∑ i : Fin 3, (crossProduct v w i) * (crossProduct v w i) := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [Real.inner_apply]
  rw [h1, norm_sq_eq_sum v, norm_sq_eq_sum w]
  simp only [dotProduct, cross_apply]
  simp [Fin.sum_univ_succ]
  ring

/-- **Energy density of a plane wave**: the energy density factorizes as
`u(E(t,x), B(t,x)) = cos²(phase) · u(E₀, B₀)` (Griffiths, Ch. 8). -/
theorem energyDensity_planeWave (𝓕 : FreeSpace) (E0 B0 k0 : Space 3) (ω t : ℝ) (x : Space 3) :
    energyDensity 𝓕 (planeWaveE E0 k0 ω t x) (planeWaveE B0 k0 ω t x) =
      Real.cos (inner ℝ x k0 - ω * t) ^ 2 *
        energyDensity 𝓕 (basis.repr E0) (basis.repr B0) := by
  have hE : ‖planeWaveE E0 k0 ω t x‖ ^ 2 =
      Real.cos (inner ℝ x k0 - ω * t) ^ 2 * ‖basis.repr E0‖ ^ 2 := by
    show ‖Real.cos (inner ℝ x k0 - ω * t) • basis.repr E0‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hB : ‖planeWaveE B0 k0 ω t x‖ ^ 2 =
      Real.cos (inner ℝ x k0 - ω * t) ^ 2 * ‖basis.repr B0‖ ^ 2 := by
    show ‖Real.cos (inner ℝ x k0 - ω * t) • basis.repr B0‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [energyDensity, hE, hB]
  ring

/-- **Equipartition of energy**: for a plane wave whose magnetic and electric amplitudes
satisfy `c‖B₀‖ = ‖E₀‖`, the electric and magnetic energy densities are equal at every
time and position (Griffiths, Ch. 8; Jackson, Ch. 6). -/
theorem energyDensity_equipartition (𝓕 : FreeSpace) (E0 B0 k0 : Space 3) (ω : ℝ)
    (hB : (𝓕.c : ℝ) * ‖B0‖ = ‖E0‖) (t : ℝ) (x : Space 3) :
    𝓕.ε₀ * ‖planeWaveE E0 k0 ω t x‖ ^ 2 / 2 =
      ‖planeWaveE B0 k0 ω t x‖ ^ 2 / (2 * 𝓕.μ₀) := by
  have hE : ‖planeWaveE E0 k0 ω t x‖ ^ 2 =
      Real.cos (inner ℝ x k0 - ω * t) ^ 2 * ‖E0‖ ^ 2 := by
    show ‖Real.cos (inner ℝ x k0 - ω * t) • basis.repr E0‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Space.basis.repr.norm_map]
  have hB' : ‖planeWaveE B0 k0 ω t x‖ ^ 2 =
      Real.cos (inner ℝ x k0 - ω * t) ^ 2 * ‖B0‖ ^ 2 := by
    show ‖Real.cos (inner ℝ x k0 - ω * t) • basis.repr B0‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Space.basis.repr.norm_map]
  have hε : 𝓕.ε₀ ≠ 0 := ne_of_gt 𝓕.ε₀_pos
  have hμ : 𝓕.μ₀ ≠ 0 := ne_of_gt 𝓕.μ₀_pos
  rw [hE, hB']
  have hE0 : ‖E0‖ = (𝓕.c : ℝ) * ‖B0‖ := Eq.symm hB
  rw [hE0, mul_pow, 𝓕.c_sq]
  field_simp

end PhysicsLib