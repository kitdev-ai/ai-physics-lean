import Mathlib
import Physlib.Electromagnetism.Dynamics.Basic
import Physlib.SpaceAndTime.Space.Derivatives.Curl
import PhysicsLib.Electromagnetism.EnergyPoynting

/-!
# Electromagnetic duality rotation

Vacuum electromagnetism is invariant under the **duality rotation**
`(E, B) ↦ (E cos a + c B sin a, B cos a − (E/c) sin a)`
(Jackson, *Classical Electrodynamics*, 3rd edn.; Griffiths, *Introduction to
Electrodynamics*). This file defines the rotation and proves:
* the **duality invariant** `‖E'‖² + c²‖B'‖² = ‖E‖² + c²‖B‖²` for `c ≠ 0`;
* that the **energy density** `u = ε₀‖E‖²/2 + ‖B‖²/(2μ₀)` is preserved whenever
  `c² = 1/(ε₀μ₀)` (so `c` is the speed of light);
* that the rotation **preserves the source-free Maxwell equations**: if `(E, B)`
  solves the source-free system at speed `c`, so does `(E', B')`.

The fields are fields over time `ℝ` and position `Space 3`, as in `PlaneWave.lean`;
the spatial operators are Physlib's `Space.div` (`∇ ⬝`) and `Space.curl` (`∇ ⨯`).

Main references:
* J. D. Jackson, *Classical Electrodynamics*, 3rd edn., Wiley, 1998 (duality).
* D. J. Griffiths, *Introduction to Electrodynamics*, 4th edn., Cambridge University
  Press, 2013.
-/

namespace PhysicsLib

open Electromagnetism Space

/-- The electric field after a duality rotation by angle `a` at speed of light `c`:
`E' = E cos a + c B sin a`. -/
noncomputable def dualityE (c a : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos a • E + (c * Real.sin a) • B

/-- The magnetic field after a duality rotation by angle `a` at speed of light `c`:
`B' = B cos a − (E/c) sin a`. -/
noncomputable def dualityB (c a : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos a • B - ((1 / c) * Real.sin a) • E

/-- **Duality invariant**: for `c ≠ 0` the duality rotation preserves the combination
`‖E‖² + c²‖B‖²`, i.e. `‖E'‖² + c²‖B'‖² = ‖E‖² + c²‖B‖²`. -/
theorem duality_invariant (c a : ℝ) (hc : c ≠ 0) (E B : EuclideanSpace ℝ (Fin 3)) :
    ‖dualityE c a E B‖ ^ 2 + c ^ 2 * ‖dualityB c a E B‖ ^ 2 =
      ‖E‖ ^ 2 + c ^ 2 * ‖B‖ ^ 2 := by
  have hcos : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq a]
  simp only [dualityE, dualityB, norm_add_sq_real, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, real_inner_comm]
  rw [hcos]
  field_simp [hc]
  ring

/-- The energy density can be written as `u = (ε₀/2)(‖E‖² + c²‖B‖²)` when
`c² = 1/(ε₀μ₀)`. -/
lemma energyDensity_eq (𝓕 : FreeSpace) (c : ℝ) (hc2 : c ^ 2 = 1 / (𝓕.ε₀ * 𝓕.μ₀))
    (E B : EuclideanSpace ℝ (Fin 3)) :
    energyDensity 𝓕 E B = 𝓕.ε₀ / 2 * (‖E‖ ^ 2 + c ^ 2 * ‖B‖ ^ 2) := by
  have hε : 𝓕.ε₀ ≠ 0 := ne_of_gt 𝓕.ε₀_pos
  have hμ : 𝓕.μ₀ ≠ 0 := ne_of_gt 𝓕.μ₀_pos
  simp only [energyDensity]
  rw [hc2]
  field_simp

/-- **Duality preserves the energy density**: if `c² = 1/(ε₀μ₀)` then
`u(E', B') = u(E, B)` for the duality rotation `(E', B')`. -/
theorem duality_preserves_energyDensity (𝓕 : FreeSpace) (c : ℝ)
    (hc2 : c ^ 2 = 1 / (𝓕.ε₀ * 𝓕.μ₀)) (a : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    energyDensity 𝓕 (dualityE c a E B) (dualityB c a E B) = energyDensity 𝓕 E B := by
  have hc : c ≠ 0 := by
    have h : (1 : ℝ) / (𝓕.ε₀ * 𝓕.μ₀) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero (ne_of_gt 𝓕.ε₀_pos) (ne_of_gt 𝓕.μ₀_pos))
    intro hc0
    rw [hc0] at hc2
    have h2 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h2] at hc2
    exact h hc2.symm
  rw [energyDensity_eq 𝓕 c hc2, energyDensity_eq 𝓕 c hc2, duality_invariant c a hc E B]

/-- **Duality at angle `0` is the identity on the electric field**: `E' = E`. -/
@[simp]
lemma dualityE_zero (c : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) : dualityE c 0 E B = E := by
  simp [dualityE]

/-- **Duality at angle `0` is the identity on the magnetic field**: `B' = B`. -/
@[simp]
lemma dualityB_zero (c : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) : dualityB c 0 E B = B := by
  simp [dualityB]

/-!
## Duality preserves the source-free Maxwell equations

The source-free Maxwell system is written in the vector form used by the other files of
this area (fields over time `ℝ` and position `Space 3`, Physlib's `∇ ⬝` / `∇ ⨯` and
Mathlib's `deriv` for the time derivative, as in `PlaneWave.lean`).
-/

/-- The **source-free Maxwell system** for electric and magnetic fields
`E B : ℝ → Space 3 → EuclideanSpace ℝ (Fin 3)` propagating at speed `c`:
Gauss's laws without charge or monopole, `∇ ⬝ E = 0` and `∇ ⬝ B = 0`,
Faraday's law `∇ ⨯ E = −∂ₜ B`, and the source-free Ampère–Maxwell law
`∇ ⨯ B = (1/c²) ∂ₜ E`. For the physical constants `c² = 1/(ε₀μ₀)` (Physlib's
`FreeSpace.c_sq`) the last equation is `∇ ⨯ B = μ₀ε₀ ∂ₜ E`
(Griffiths, *Introduction to Electrodynamics*, 4th edn., §7.3 and §9.1.2;
Jackson, *Classical Electrodynamics*, 3rd edn., Ch. 6). -/
def IsSourceFreeMaxwell (c : ℝ) (E B : ℝ → Space 3 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ t x, (∇ ⬝ E t) x = 0) ∧
    (∀ t x, (∇ ⬝ B t) x = 0) ∧
      (∀ t x, (∇ ⨯ E t) x = -deriv (fun τ => B τ x) t) ∧
        (∀ t x, (∇ ⨯ B t) x = (1 / c ^ 2) • deriv (fun τ => E τ x) t)

/-- The electric field of a field configuration `(E, B)` after a duality rotation by
angle `a` at speed `c`, applied pointwise in time and position:
`E'(t, x) = dualityE c a (E t x) (B t x) = E(t, x) cos a + c B(t, x) sin a`. -/
noncomputable def dualityFieldE (c a : ℝ) (E B : ℝ → Space 3 → EuclideanSpace ℝ (Fin 3)) :
    ℝ → Space 3 → EuclideanSpace ℝ (Fin 3) :=
  fun t x => dualityE c a (E t x) (B t x)

/-- The magnetic field of a field configuration `(E, B)` after a duality rotation by
angle `a` at speed `c`, applied pointwise in time and position:
`B'(t, x) = dualityB c a (E t x) (B t x) = B(t, x) cos a − (E(t, x)/c) sin a`. -/
noncomputable def dualityFieldB (c a : ℝ) (E B : ℝ → Space 3 → EuclideanSpace ℝ (Fin 3)) :
    ℝ → Space 3 → EuclideanSpace ℝ (Fin 3) :=
  fun t x => dualityB c a (E t x) (B t x)

/-- The rotated electric field configuration as a linear combination of the original
ones at each time: `E' t = (cos a) • E t + (c sin a) • B t`. -/
lemma dualityFieldE_eq_smul (c a : ℝ) {E B : ℝ → Space 3 → EuclideanSpace ℝ (Fin 3)} (t : ℝ) :
    dualityFieldE c a E B t = Real.cos a • E t + (c * Real.sin a) • B t := by
  ext x
  simp only [dualityFieldE, dualityE, Pi.add_apply, Pi.smul_apply]

/-- The rotated magnetic field configuration as a linear combination of the original
ones at each time: `B' t = (cos a) • B t − (sin a / c) • E t`. -/
lemma dualityFieldB_eq_smul (c a : ℝ) {E B : ℝ → Space 3 → EuclideanSpace ℝ (Fin 3)} (t : ℝ) :
    dualityFieldB c a E B t =
      Real.cos a • B t + (-(1 / c * Real.sin a)) • E t := by
  ext x
  simp only [dualityFieldB, dualityB, Pi.add_apply, Pi.smul_apply, sub_eq_add_neg, ← neg_smul]

/-- **Linearity of the divergence under duality**:
`(∇ ⬝ E' t) x = cos a (∇ ⬝ E t) x + c sin a (∇ ⬝ B t) x`. -/
lemma div_dualityFieldE (c a : ℝ) {E B : ℝ → Space 3 → EuclideanSpace ℝ (Fin 3)}
    (hE : ∀ t, Differentiable ℝ (E t)) (hB : ∀ t, Differentiable ℝ (B t))
    (t : ℝ) (x : Space 3) :
    (∇ ⬝ dualityFieldE c a E B t) x =
      Real.cos a * (∇ ⬝ E t) x + c * Real.sin a * (∇ ⬝ B t) x := by
  rw [dualityFieldE_eq_smul,
    Space.div_add _ _ ((hE t).const_smul _) ((hB t).const_smul _),
    Space.div_smul _ _ (hE t), Space.div_smul _ _ (hB t)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **Linearity of the divergence under duality (magnetic field)**:
`(∇ ⬝ B' t) x = cos a (∇ ⬝ B t) x − (sin a/c) (∇ ⬝ E t) x`. -/
lemma div_dualityFieldB (c a : ℝ) {E B : ℝ → Space 3 → EuclideanSpace ℝ (Fin 3)}
    (hE : ∀ t, Differentiable ℝ (E t)) (hB : ∀ t, Differentiable ℝ (B t))
    (t : ℝ) (x : Space 3) :
    (∇ ⬝ dualityFieldB c a E B t) x =
      Real.cos a * (∇ ⬝ B t) x + (-(1 / c * Real.sin a)) * (∇ ⬝ E t) x := by
  rw [dualityFieldB_eq_smul,
    Space.div_add _ _ ((hB t).const_smul _) ((hE t).const_smul _),
    Space.div_smul _ _ (hB t), Space.div_smul _ _ (hE t)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **Linearity of the curl under duality (electric field)**:
`(∇ ⨯ E' t) x = cos a (∇ ⨯ E t) x + c sin a (∇ ⨯ B t) x`. -/
lemma curl_dualityFieldE (c a : ℝ) {E B : ℝ → Space 3 → EuclideanSpace ℝ (Fin 3)}
    (hE : ∀ t, Differentiable ℝ (E t)) (hB : ∀ t, Differentiable ℝ (B t))
    (t : ℝ) (x : Space 3) :
    (∇ ⨯ dualityFieldE c a E B t) x =
      Real.cos a • (∇ ⨯ E t) x + (c * Real.sin a) • (∇ ⨯ B t) x := by
  rw [dualityFieldE_eq_smul,
    Space.curl_add _ _ ((hE t).const_smul _) ((hB t).const_smul _),
    Space.curl_smul _ _ (hE t), Space.curl_smul _ _ (hB t)]
  simp only [Pi.add_apply, Pi.smul_apply]

/-- **Linearity of the curl under duality (magnetic field)**:
`(∇ ⨯ B' t) x = cos a (∇ ⨯ B t) x − (sin a/c) (∇ ⨯ E t) x`. -/
lemma curl_dualityFieldB (c a : ℝ) {E B : ℝ → Space 3 → EuclideanSpace ℝ (Fin 3)}
    (hE : ∀ t, Differentiable ℝ (E t)) (hB : ∀ t, Differentiable ℝ (B t))
    (t : ℝ) (x : Space 3) :
    (∇ ⨯ dualityFieldB c a E B t) x =
      Real.cos a • (∇ ⨯ B t) x + (-(1 / c * Real.sin a)) • (∇ ⨯ E t) x := by
  rw [dualityFieldB_eq_smul,
    Space.curl_add _ _ ((hB t).const_smul _) ((hE t).const_smul _),
    Space.curl_smul _ _ (hB t), Space.curl_smul _ _ (hE t)]
  simp only [Pi.add_apply, Pi.smul_apply]

/-- **Duality preserves the source-free Maxwell equations**: if `(E, B)` solves the
source-free Maxwell system at speed `c ≠ 0`, then so does the duality-rotated pair
`(E', B')` (Jackson, *Classical Electrodynamics*, 3rd edn.; Griffiths, *Introduction to
Electrodynamics*). The rotation is linear with constant coefficients, so it commutes
with `∇ ⬝`, `∇ ⨯` and `∂ₜ`; the hypotheses say the fields are differentiable in space
at each time and in time at each position. -/
theorem duality_preserves_sourceFree_maxwell (c a : ℝ) (hc : c ≠ 0)
    {E B : ℝ → Space 3 → EuclideanSpace ℝ (Fin 3)}
    (hM : IsSourceFreeMaxwell c E B)
    (hEs : ∀ t, Differentiable ℝ (E t)) (hBs : ∀ t, Differentiable ℝ (B t))
    (hEt : ∀ x, Differentiable ℝ (fun τ => E τ x))
    (hBt : ∀ x, Differentiable ℝ (fun τ => B τ x)) :
    IsSourceFreeMaxwell c (dualityFieldE c a E B) (dualityFieldB c a E B) := by
  refine ⟨?gaussE, ?gaussB, ?faraday, ?ampere⟩
  · intro t x
    rw [div_dualityFieldE c a hEs hBs t x, hM.1 t x, hM.2.1 t x]
    ring
  · intro t x
    rw [div_dualityFieldB c a hEs hBs t x, hM.2.1 t x, hM.1 t x]
    ring
  · intro t x
    rw [curl_dualityFieldE c a hEs hBs t x, hM.2.2.1 t x, hM.2.2.2 t x]
    have hB' : deriv (fun τ => dualityFieldB c a E B τ x) t =
        Real.cos a • deriv (fun τ => B τ x) t
          + (-(1 / c * Real.sin a)) • deriv (fun τ => E τ x) t := by
      have hf : (fun τ => dualityFieldB c a E B τ x) =
          Real.cos a • (fun τ => B τ x) + (-(1 / c * Real.sin a)) • (fun τ => E τ x) := by
        ext τ
        simp only [dualityFieldB, dualityB, Pi.add_apply, Pi.smul_apply, sub_eq_add_neg,
          ← neg_smul]
      rw [hf, _root_.deriv_add ((hBt x).differentiableAt.const_smul _)
          ((hEt x).differentiableAt.const_smul _),
        _root_.deriv_const_smul _ (hBt x).differentiableAt,
        _root_.deriv_const_smul _ (hEt x).differentiableAt]
    rw [hB']
    ext i
    simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hc]
    ring
  · intro t x
    rw [curl_dualityFieldB c a hEs hBs t x, hM.2.2.2 t x, hM.2.2.1 t x]
    have hE' : deriv (fun τ => dualityFieldE c a E B τ x) t =
        Real.cos a • deriv (fun τ => E τ x) t
          + (c * Real.sin a) • deriv (fun τ => B τ x) t := by
      have hf : (fun τ => dualityFieldE c a E B τ x) =
          Real.cos a • (fun τ => E τ x) + (c * Real.sin a) • (fun τ => B τ x) := by
        ext τ
        simp only [dualityFieldE, dualityE, Pi.add_apply, Pi.smul_apply]
      rw [hf, _root_.deriv_add ((hEt x).differentiableAt.const_smul _)
          ((hBt x).differentiableAt.const_smul _),
        _root_.deriv_const_smul _ (hEt x).differentiableAt,
        _root_.deriv_const_smul _ (hBt x).differentiableAt]
    rw [hE']
    ext i
    simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hc]

end PhysicsLib