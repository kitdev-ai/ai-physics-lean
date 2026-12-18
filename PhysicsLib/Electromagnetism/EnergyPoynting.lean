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

/-- **The energy density is non-negative**: `u = ε₀‖E‖²/2 + ‖B‖²/(2μ₀) ≥ 0` since
`ε₀, μ₀ > 0` (Griffiths, *Introduction to Electrodynamics*, Ch. 8). -/
lemma energyDensity_nonneg (𝓕 : FreeSpace) (E B : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ energyDensity 𝓕 E B := by
  simp only [energyDensity]
  apply add_nonneg
  · apply div_nonneg
    · exact mul_nonneg (le_of_lt 𝓕.ε₀_pos) (sq_nonneg _)
    · norm_num
  · apply div_nonneg
    · exact sq_nonneg _
    · exact mul_nonneg (by norm_num) (le_of_lt 𝓕.μ₀_pos)

/-- **Orthogonal vector triple product** (BAC–CAB rule in `ℝ³`): if `a ⬝ᵥ b = 0` then
`a × (b × a) = ‖a‖² b`. This is the key algebraic step for the Poynting vector of a
transverse plane wave. -/
lemma crossProduct_cross_eq_norm_sq_smul_of_dotProduct_zero
    {a b : EuclideanSpace ℝ (Fin 3)} (h : dotProduct a b = 0) :
    WithLp.toLp 2 (crossProduct a (crossProduct b a)) = ‖a‖ ^ 2 • b := by
  have hbac := cross_cross_eq_smul_sub_smul' a b a
  have haa : dotProduct a a = ‖a‖ ^ 2 := by
    simp only [dotProduct, norm_sq_eq_sum]
  have hba : dotProduct b a = 0 := by
    have hcomm : dotProduct b a = dotProduct a b := by
      simp only [dotProduct]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hcomm, h]
  rw [hbac, haa, hba, zero_smul, sub_zero]
  simp only [WithLp.toLp_smul, WithLp.toLp_ofLp]

/-- The cross product is bilinear: scalars pull out of both arguments,
`(c • u) × (d • v) = (c * d) • (u × v)`. -/
lemma crossProduct_smul_smul (c d : ℝ) (u v : Fin 3 → ℝ) :
    crossProduct (c • u) (d • v) = (c * d) • crossProduct u v := by
  ext i
  fin_cases i <;> simp [cross_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The cross product is linear in the second argument: `u × (c • v) = c • (u × v)`. -/
lemma crossProduct_smul_right (u v : Fin 3 → ℝ) (c : ℝ) :
    crossProduct u (c • v) = c • crossProduct u v := by
  ext i
  fin_cases i <;> simp [cross_apply, Pi.smul_apply, smul_eq_mul]

/-- The amplitude of a plane wave is transverse to the wave vector in `dotProduct` form:
`⟪k0, E0⟫ = 0` implies `basis.repr E0 ⬝ᵥ basis.repr k0 = 0`. -/
lemma dotProduct_basis_repr_eq_zero_of_inner_zero {E0 k0 : Space 3}
    (hE0 : inner ℝ k0 E0 = 0) : dotProduct (basis.repr E0) (basis.repr k0) = 0 := by
  have h1 : dotProduct (basis.repr E0) (basis.repr k0) = inner ℝ E0 k0 := by
    simp [dotProduct, Space.inner_eq_sum]
  rw [h1, real_inner_comm, hE0]

/-- **Poynting vector of a transverse plane wave (direction).** For a plane wave whose
amplitude is transverse to the wave vector (`⟪k0, E0⟫ = 0`), the Poynting vector
`S = (E × B)/μ₀` points along the wave vector `k0`:
`S = (cos²(⟪x,k0⟫ − ωt) ‖E0‖² / (μ₀ ω)) k0`
(Griffiths, *Introduction to Electrodynamics*, §9.1.2; Jackson, Ch. 6). -/
theorem poynting_planeWave (𝓕 : FreeSpace) (E0 k0 : Space 3) (ω : ℝ)
    (hE0 : inner ℝ k0 E0 = 0) (t : ℝ) (x : Space 3) :
    poynting 𝓕 (planeWaveE E0 k0 ω t x) (planeWaveB E0 k0 ω t x) =
      (Real.cos (inner ℝ x k0 - ω * t) ^ 2 * ‖E0‖ ^ 2 / (𝓕.μ₀ * ω)) • basis.repr k0 := by
  have htrans := dotProduct_basis_repr_eq_zero_of_inner_zero hE0
  have hE : planeWaveE E0 k0 ω t x = Real.cos (inner ℝ x k0 - ω * t) • basis.repr E0 := rfl
  have hB : planeWaveB E0 k0 ω t x = Real.cos (inner ℝ x k0 - ω * t) •
      WithLp.toLp 2 ((1 / ω) • crossProduct (basis.repr k0) (basis.repr E0)) := by
    simp [planeWaveB, planeWaveE]
  rw [hE, hB]
  simp only [poynting]
  simp only [WithLp.ofLp_smul]
  rw [crossProduct_smul_smul]
  rw [crossProduct_smul_right]
  simp only [WithLp.toLp_smul]
  rw [crossProduct_cross_eq_norm_sq_smul_of_dotProduct_zero (a := basis.repr E0)
    (b := basis.repr k0) htrans]
  simp only [Space.basis.repr.norm_map, smul_smul]
  field_simp

/-!
## Magnitude of the Poynting vector of a plane wave: `‖S‖ = c·u`
-/

/-- The magnetic amplitude of the plane wave with electric amplitude `E0`, wave vector
`k0` and angular frequency `ω`: `B₀ = (1/ω) k₀ × E₀`, the source-free Maxwell
amplitude relation (Griffiths, *Introduction to Electrodynamics*, §9.1.2). -/
noncomputable def planeWaveBAmplitude (E0 k0 : Space 3) (ω : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((1 / ω) • crossProduct (basis.repr k0) (basis.repr E0))

/-- The plane-wave magnetic field in terms of the magnetic amplitude:
`B(t, x) = cos(phase) • B₀`. -/
lemma planeWaveB_eq (E0 k0 : Space 3) (ω : ℝ) (t : ℝ) (x : Space 3) :
    planeWaveB E0 k0 ω t x = Real.cos (inner ℝ x k0 - ω * t) • planeWaveBAmplitude E0 k0 ω := by
  simp only [planeWaveB, planeWaveE, planeWaveBAmplitude, Space.basis.repr.apply_symm_apply]

/-- **Squared norm of the plane-wave magnetic amplitude**: for a transverse amplitude
(`⟪k0, E0⟫ = 0`), `‖(1/ω) k₀ × E₀‖² = ‖k0‖² ‖E0‖² / ω²`
(by Lagrange's identity and transversality; Griffiths, *Introduction to Electrodynamics*,
§9.1.2). -/
lemma norm_planeWaveBAmplitude_sq (E0 k0 : Space 3) (ω : ℝ) (hE0 : inner ℝ k0 E0 = 0) :
    ‖planeWaveBAmplitude E0 k0 ω‖ ^ 2 = ‖k0‖ ^ 2 * ‖E0‖ ^ 2 / ω ^ 2 := by
  simp only [planeWaveBAmplitude]
  calc ‖WithLp.toLp 2 ((1 / ω) • crossProduct (basis.repr k0) (basis.repr E0))‖ ^ 2
      = ‖(1 / ω : ℝ) • WithLp.toLp 2 (crossProduct (basis.repr k0) (basis.repr E0))‖ ^ 2 := by
        rw [WithLp.toLp_smul]
    _ = (1 / ω) ^ 2 * ‖WithLp.toLp 2 (crossProduct (basis.repr k0) (basis.repr E0))‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    _ = (1 / ω) ^ 2 * (‖basis.repr k0‖ ^ 2 * ‖basis.repr E0‖ ^ 2
          - (basis.repr k0 ⬝ᵥ basis.repr E0) ^ 2) := by
        rw [norm_crossProduct_sq]
    _ = (1 / ω) ^ 2 * (‖k0‖ ^ 2 * ‖E0‖ ^ 2) := by
        rw [Space.basis.repr.norm_map, Space.basis.repr.norm_map]
        have hcomm : basis.repr k0 ⬝ᵥ basis.repr E0 = 0 := by
          have h1 : basis.repr k0 ⬝ᵥ basis.repr E0 = basis.repr E0 ⬝ᵥ basis.repr k0 := by
            simp only [dotProduct]
            exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
          rw [h1, dotProduct_basis_repr_eq_zero_of_inner_zero hE0]
        rw [hcomm]
        ring
    _ = ‖k0‖ ^ 2 * ‖E0‖ ^ 2 / ω ^ 2 := by
        rw [div_pow, one_pow, one_div, div_eq_mul_inv, mul_comm]

/-- **Magnitude of the Poynting vector of a plane wave**: for a transverse plane wave
(`⟪k0, E0⟫ = 0`) with the dispersion relation `ω = c‖k0‖` and `k0 ≠ 0`, the Poynting
vector satisfies `‖S‖ = c·u`, the energy flux equals the speed of light times the energy
density (Griffiths, *Introduction to Electrodynamics*, §9.1.2; Jackson, *Classical
Electrodynamics*, 3rd edn., Ch. 6). -/
theorem poynting_norm_planeWave (𝓕 : FreeSpace) (E0 k0 : Space 3) (ω : ℝ)
    (hE0 : inner ℝ k0 E0 = 0) (hk0 : k0 ≠ 0) (hω : ω = (𝓕.c : ℝ) * ‖k0‖)
    (t : ℝ) (x : Space 3) :
    ‖poynting 𝓕 (planeWaveE E0 k0 ω t x) (planeWaveB E0 k0 ω t x)‖ =
      (𝓕.c : ℝ) * energyDensity 𝓕 (planeWaveE E0 k0 ω t x) (planeWaveB E0 k0 ω t x) := by
  have hc0 : 0 < (𝓕.c : ℝ) := SpeedOfLight.val_pos 𝓕.c
  have hc' : (𝓕.c : ℝ) ≠ 0 := ne_of_gt hc0
  have hμ0 : 0 < 𝓕.μ₀ := 𝓕.μ₀_pos
  have hμ' : 𝓕.μ₀ ≠ 0 := ne_of_gt hμ0
  have hε' : 𝓕.ε₀ ≠ 0 := ne_of_gt 𝓕.ε₀_pos
  have hkn : ‖k0‖ ≠ 0 := norm_ne_zero_iff.mpr hk0
  have hω0 : 0 < ω := by
    rw [hω]
    exact mul_pos hc0 (norm_pos_iff.mpr hk0)
  -- the norm of the Poynting vector from its direction
  have hS : ‖poynting 𝓕 (planeWaveE E0 k0 ω t x) (planeWaveB E0 k0 ω t x)‖ =
      (Real.cos (inner ℝ x k0 - ω * t) ^ 2 * ‖E0‖ ^ 2 / (𝓕.μ₀ * ω)) * ‖k0‖ := by
    rw [poynting_planeWave 𝓕 E0 k0 ω hE0 t x, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Space.basis.repr.norm_map]
  -- the energy density: u(t, x) = cos²(phase) · ε₀‖E0‖²
  have hu : energyDensity 𝓕 (planeWaveE E0 k0 ω t x) (planeWaveB E0 k0 ω t x) =
      Real.cos (inner ℝ x k0 - ω * t) ^ 2 * (𝓕.ε₀ * ‖E0‖ ^ 2) := by
    have h1 := energyDensity_planeWave 𝓕 E0
      (basis.repr.symm (planeWaveBAmplitude E0 k0 ω)) k0 ω t x
    rw [Space.basis.repr.apply_symm_apply] at h1
    have h3 : energyDensity 𝓕 (basis.repr E0) (planeWaveBAmplitude E0 k0 ω) =
        𝓕.ε₀ * ‖E0‖ ^ 2 := by
      calc energyDensity 𝓕 (basis.repr E0) (planeWaveBAmplitude E0 k0 ω)
          = 𝓕.ε₀ * ‖E0‖ ^ 2 / 2
            + ‖planeWaveBAmplitude E0 k0 ω‖ ^ 2 / (2 * 𝓕.μ₀) := by
            simp only [energyDensity, Space.basis.repr.norm_map]
        _ = 𝓕.ε₀ * ‖E0‖ ^ 2 / 2 + (‖k0‖ ^ 2 * ‖E0‖ ^ 2 / ω ^ 2) / (2 * 𝓕.μ₀) := by
            rw [norm_planeWaveBAmplitude_sq E0 k0 ω hE0]
        _ = 𝓕.ε₀ * ‖E0‖ ^ 2 / 2 + ‖E0‖ ^ 2 / (2 * 𝓕.μ₀ * (𝓕.c : ℝ) ^ 2) := by
            rw [hω, mul_pow]
            field_simp [hμ', hc', hkn]
        _ = 𝓕.ε₀ * ‖E0‖ ^ 2 := by
            have hinv : (2 * 𝓕.μ₀ * (𝓕.c : ℝ) ^ 2)⁻¹ = 𝓕.ε₀ / 2 := by
              have h1 : 2 * 𝓕.μ₀ * (𝓕.c : ℝ) ^ 2 = 2 / 𝓕.ε₀ := by
                rw [𝓕.c_sq]
                field_simp [hε', hμ']
              rw [h1]
              field_simp [hε']
            have h2 : ‖E0‖ ^ 2 / (2 * 𝓕.μ₀ * (𝓕.c : ℝ) ^ 2)
                = ‖E0‖ ^ 2 * (2 * 𝓕.μ₀ * (𝓕.c : ℝ) ^ 2)⁻¹ := by
              rw [div_eq_mul_inv]
            rw [h2, hinv]
            ring
    rw [h3] at h1
    have h4 : planeWaveE (basis.repr.symm (planeWaveBAmplitude E0 k0 ω)) k0 ω t x =
        planeWaveB E0 k0 ω t x := rfl
    rw [h4] at h1
    exact h1
  rw [hS, hu]
  -- the scalar identity  cos²‖E0‖²/(μ₀ω) · ‖k0‖ = c · cos²ε₀‖E0‖²  for ω = c‖k0‖
  have hc2' : (𝓕.c : ℝ) * (𝓕.ε₀ * 𝓕.μ₀ * (𝓕.c : ℝ)) = 1 := by
    have h1 : (𝓕.c : ℝ) * (𝓕.ε₀ * 𝓕.μ₀ * (𝓕.c : ℝ)) =
        𝓕.ε₀ * 𝓕.μ₀ * (𝓕.c : ℝ) ^ 2 := by ring
    rw [h1, 𝓕.c_sq]
    field_simp
  calc (Real.cos (inner ℝ x k0 - ω * t) ^ 2 * ‖E0‖ ^ 2 / (𝓕.μ₀ * ω)) * ‖k0‖
      = Real.cos (inner ℝ x k0 - ω * t) ^ 2 * ‖E0‖ ^ 2 / (𝓕.μ₀ * (𝓕.c : ℝ)) := by
        rw [hω]
        field_simp [hμ', hc', hkn]
    _ = (𝓕.c : ℝ) * (Real.cos (inner ℝ x k0 - ω * t) ^ 2 * (𝓕.ε₀ * ‖E0‖ ^ 2)) := by
        have hden : 𝓕.μ₀ * (𝓕.c : ℝ) ≠ 0 := mul_ne_zero hμ' hc'
        rw [div_eq_iff hden]
        have h2 : (𝓕.c : ℝ) * (Real.cos (inner ℝ x k0 - ω * t) ^ 2 * (𝓕.ε₀ * ‖E0‖ ^ 2))
            * (𝓕.μ₀ * (𝓕.c : ℝ))
          = (Real.cos (inner ℝ x k0 - ω * t) ^ 2 * ‖E0‖ ^ 2)
            * ((𝓕.c : ℝ) * (𝓕.ε₀ * 𝓕.μ₀ * (𝓕.c : ℝ))) := by ring
        rw [h2, hc2']
        ring

end PhysicsLib