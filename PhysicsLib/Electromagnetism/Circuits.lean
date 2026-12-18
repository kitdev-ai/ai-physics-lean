import Mathlib

/-!
# RC and LC circuit ODEs

**RC circuit.** When a charged capacitor `C` discharges through a resistor `R`, the
charge `Q(t)` on the capacitor obeys the first-order ODE
`dQ/dt = -Q / (RC)`
(Kirchhoff's loop rule with `Q = CV` and `I = -dQ/dt`). Its solution is the exponential
decay `Q(t) = Q(0) exp(-t/(RC))`; this file proves both that the exponential solves the
ODE and that it is the *only* differentiable solution.

**LC circuit.** The charge on the capacitor of an ideal LC circuit (inductance `L`,
capacitance `C`) obeys the second-order ODE
`d²Q/dt² + Q/(LC) = 0`.
With `ω = 1/√(LC)`, both `cos(ωt)` and `sin(ωt)` solve `Q'' + ω² Q = 0`; the file
verifies these mode solutions. (The general-solution/uniqueness statement for the LC
circuit is recorded in `TODO.md`.)

Main references:
* RC/LC circuit equations: any undergraduate circuit-physics text, e.g. D. Halliday,
  R. Resnick and K. Halliday, *Fundamentals of Physics* (circuits chapters).
* The ODE steps are the standard exponential-decay and harmonic-oscillator solutions.
-/

namespace PhysicsLib

/-!

## A. RC circuit

-/

/-- **RC circuit: the exponential discharge solves the ODE.** The charge
`Q(t) = Q₀ exp(-t/(RC))` satisfies `dQ/dt = -Q/(RC)` (RC-circuit discharge). -/
theorem rc_discharge_satisfies (R C Q0 : ℝ) (hR : 0 < R) (hC : 0 < C) (t : ℝ) :
    deriv (fun s => Q0 * Real.exp (-s / (R * C))) t =
      -(Q0 * Real.exp (-t / (R * C))) / (R * C) := by
  have h1 : HasDerivAt (fun s : ℝ => -s / (R * C)) (-1 / (R * C)) t :=
    (hasDerivAt_id t).neg.div_const (R * C)
  have h3 : HasDerivAt (fun s => Q0 * Real.exp (-s / (R * C)))
      (Q0 * (Real.exp (-t / (R * C)) * (-1 / (R * C)))) t :=
    HasDerivAt.const_mul Q0 h1.exp
  rw [h3.deriv]
  field_simp
  <;> ring

/-- **RC circuit: uniqueness of the discharge.** Any differentiable charge function
satisfying `dQ/dt = -Q/(RC)` equals `Q(t) = Q(0) exp(-t/(RC))`. The proof multiplies by
the integrating factor `exp(t/(RC))`: the product has zero derivative, hence is constant
(`is_const_of_deriv_eq_zero`). -/
theorem rc_discharge_unique (R C : ℝ) (hR : 0 < R) (hC : 0 < C)
    (Q : ℝ → ℝ) (hQ : Differentiable ℝ Q)
    (hODE : ∀ t, deriv Q t = -Q t / (R * C)) :
    ∀ t, Q t = Q 0 * Real.exp (-t / (R * C)) := by
  intro t
  have hτ : 0 < R * C := mul_pos hR hC
  -- integrating factor: G(t) = Q(t) exp(t/(RC)) has zero derivative, hence is constant
  set G := fun s => Q s * Real.exp (s / (R * C)) with hG
  have hGdiff : Differentiable ℝ G := by
    have hE : Differentiable ℝ (fun s => Real.exp (s / (R * C))) :=
      Real.differentiable_exp.comp (differentiable_id.div_const _)
    exact hQ.mul hE
  have hG' : ∀ s, deriv G s = 0 := by
    intro s
    have h1 : HasDerivAt (fun u => Real.exp (u / (R * C)))
        (Real.exp (s / (R * C)) * (1 / (R * C))) s :=
      ((hasDerivAt_id s).div_const (R * C)).exp
    have h2 : HasDerivAt G
        (deriv Q s * Real.exp (s / (R * C)) + Q s * (Real.exp (s / (R * C)) * (1 / (R * C)))) s :=
      (hQ s).hasDerivAt.mul h1
    rw [h2.deriv, hODE s]
    field_simp
    <;> ring
  have hconst : ∀ s, G s = G 0 := fun s => is_const_of_deriv_eq_zero hGdiff hG' s 0
  have hQt : Q t = G t * Real.exp (-t / (R * C)) := by
    have hexp : Real.exp (t / (R * C)) * Real.exp (-t / (R * C)) = 1 := by
      have h : t / (R * C) + -t / (R * C) = 0 := by
        field_simp [ne_of_gt hτ]
        <;> ring
      rw [← Real.exp_add, h, Real.exp_zero]
    calc Q t = Q t * 1 := by ring
      _ = Q t * (Real.exp (t / (R * C)) * Real.exp (-t / (R * C))) := by rw [hexp]
      _ = (Q t * Real.exp (t / (R * C))) * Real.exp (-t / (R * C)) := by ring
      _ = G t * Real.exp (-t / (R * C)) := by simp only [hG]
  calc Q t = G t * Real.exp (-t / (R * C)) := hQt
    _ = G 0 * Real.exp (-t / (R * C)) := by rw [hconst t]
    _ = Q 0 * Real.exp (-t / (R * C)) := by
        have hG0 : G 0 = Q 0 := by
          simp only [hG]
          rw [zero_div, Real.exp_zero, mul_one]
        rw [hG0]

/-!

## B. LC circuit

-/

/-- **LC circuit: the cosine mode solves the ODE.** For angular frequency `ω`,
`Q(t) = cos(ωt)` satisfies `Q'' = -ω² Q`, i.e. the LC equation `Q'' + Q/(LC) = 0` when
`ω² = 1/(LC)` (LC oscillation). -/
theorem lc_cos_satisfies (ω : ℝ) (t : ℝ) :
    deriv (deriv (fun s => Real.cos (ω * s))) t = -ω ^ 2 * Real.cos (ω * t) := by
  have h1 : ∀ s, deriv (fun u => Real.cos (ω * u)) s = -Real.sin (ω * s) * ω := by
    intro s
    have := ((HasDerivAt.const_mul ω (hasDerivAt_id s)).cos).deriv
    simpa using this
  have h3 : HasDerivAt (fun s => -Real.sin (ω * s) * ω)
      ((-Real.cos (ω * t) * (ω * 1)) * ω) t := by
    have := ((HasDerivAt.const_mul ω (hasDerivAt_id t)).sin.neg).mul_const ω
    convert this using 1
    · ext y
      simp
    · simp
  calc deriv (deriv (fun s => Real.cos (ω * s))) t
      = deriv (fun s => -Real.sin (ω * s) * ω) t := by
        congr 1
        ext s
        exact h1 s
    _ = (-Real.cos (ω * t) * (ω * 1)) * ω := by rw [h3.deriv]
    _ = -ω ^ 2 * Real.cos (ω * t) := by ring

/-- **LC circuit: the sine mode solves the ODE.** For angular frequency `ω`,
`Q(t) = sin(ωt)` satisfies `Q'' = -ω² Q`, i.e. the LC equation `Q'' + Q/(LC) = 0` when
`ω² = 1/(LC)` (LC oscillation). -/
theorem lc_sin_satisfies (ω : ℝ) (t : ℝ) :
    deriv (deriv (fun s => Real.sin (ω * s))) t = -ω ^ 2 * Real.sin (ω * t) := by
  have h1 : ∀ s, deriv (fun u => Real.sin (ω * u)) s = Real.cos (ω * s) * ω := by
    intro s
    have := ((HasDerivAt.const_mul ω (hasDerivAt_id s)).sin).deriv
    simpa using this
  have h3 : HasDerivAt (fun s => Real.cos (ω * s) * ω)
      ((-Real.sin (ω * t) * (ω * 1)) * ω) t := by
    have := (HasDerivAt.const_mul ω (hasDerivAt_id t)).cos |>.mul_const ω
    convert this using 1
    · ext y
      simp
    · simp
  calc deriv (deriv (fun s => Real.sin (ω * s))) t
      = deriv (fun s => Real.cos (ω * s) * ω) t := by
        congr 1
        ext s
        exact h1 s
    _ = (-Real.sin (ω * t) * (ω * 1)) * ω := by rw [h3.deriv]
    _ = -ω ^ 2 * Real.sin (ω * t) := by ring

/-!

## C. LC circuit: general solution by the energy method

-/

/-- **LC energy has zero derivative along solutions.** For a charge `Q` solving the LC
equation `Q'' = -ω² Q`, the energy-like quantity `E(t) = Q'(t)² + ω² Q(t)²` satisfies
`dE/dt = 0` (LC oscillation; the energy method). -/
theorem lc_energy_deriv_zero (ω : ℝ) (Q : ℝ → ℝ)
    (hQ : Differentiable ℝ Q) (hQ' : Differentiable ℝ (deriv Q))
    (hODE : ∀ t, deriv (deriv Q) t = -ω ^ 2 * Q t) (t : ℝ) :
    deriv (fun s => deriv Q s ^ 2 + ω ^ 2 * Q s ^ 2) t = 0 := by
  have hE : HasDerivAt (fun s => deriv Q s ^ 2 + ω ^ 2 * Q s ^ 2)
      (2 * deriv Q t * deriv (deriv Q) t + ω ^ 2 * (2 * Q t * deriv Q t)) t := by
    have := ((hQ' t).hasDerivAt.pow 2).add
      (HasDerivAt.const_mul (ω ^ 2) ((hQ t).hasDerivAt.pow 2))
    convert this using 1
    · simp
  rw [hE.deriv, hODE t]
  ring

/-- **LC energy is conserved.** Along any solution `Q'' = -ω² Q` the quantity
`Q'(t)² + ω² Q(t)²` is constant in time. -/
theorem lc_energy_conserved (ω : ℝ) (Q : ℝ → ℝ)
    (hQ : Differentiable ℝ Q) (hQ' : Differentiable ℝ (deriv Q))
    (hODE : ∀ t, deriv (deriv Q) t = -ω ^ 2 * Q t) :
    ∀ t, deriv Q t ^ 2 + ω ^ 2 * Q t ^ 2 = deriv Q 0 ^ 2 + ω ^ 2 * Q 0 ^ 2 := by
  intro t
  have hdiff : Differentiable ℝ (fun s => deriv Q s ^ 2 + ω ^ 2 * Q s ^ 2) :=
    (hQ'.pow 2).add ((differentiable_const _).mul (hQ.pow 2))
  exact is_const_of_deriv_eq_zero hdiff
    (fun s => lc_energy_deriv_zero ω Q hQ hQ' hODE s) t 0

/-- **LC uniqueness (zero energy).** A solution of `Q'' = -ω² Q` (with `ω ≠ 0`) whose
charge and current both vanish at `t = 0` vanishes identically. -/
theorem lc_zero_energy (ω : ℝ) (Q : ℝ → ℝ) (hω : ω ≠ 0)
    (hQ : Differentiable ℝ Q) (hQ' : Differentiable ℝ (deriv Q))
    (hODE : ∀ t, deriv (deriv Q) t = -ω ^ 2 * Q t)
    (hQ0 : Q 0 = 0) (hQ'0 : deriv Q 0 = 0) :
    ∀ t, Q t = 0 := by
  intro t
  have hE := lc_energy_conserved ω Q hQ hQ' hODE t
  rw [hQ0, hQ'0] at hE
  have h1 : deriv Q t ^ 2 + ω ^ 2 * Q t ^ 2 = 0 := by simpa using hE
  have h2 : ω ^ 2 * Q t ^ 2 = 0 := by
    have h3 : 0 ≤ deriv Q t ^ 2 := sq_nonneg _
    have h4 : 0 ≤ ω ^ 2 * Q t ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have h3 : Q t ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hω)
  have h4 : Q t * Q t = 0 := by rw [← pow_two, h3]
  exact (mul_eq_zero.mp h4).elim id id

/-- **LC uniqueness.** Two solutions of the LC equation `Q'' = -ω² Q` (ω ≠ 0) with the
same charge and current at `t = 0` coincide for all time (energy method on the
difference). -/
theorem lc_uniqueness (ω : ℝ) (Q₁ Q₂ : ℝ → ℝ) (hω : ω ≠ 0)
    (hQ₁ : Differentiable ℝ Q₁) (hQ₁' : Differentiable ℝ (deriv Q₁))
    (hQ₂ : Differentiable ℝ Q₂) (hQ₂' : Differentiable ℝ (deriv Q₂))
    (hODE₁ : ∀ t, deriv (deriv Q₁) t = -ω ^ 2 * Q₁ t)
    (hODE₂ : ∀ t, deriv (deriv Q₂) t = -ω ^ 2 * Q₂ t)
    (h0 : Q₁ 0 = Q₂ 0) (h0' : deriv Q₁ 0 = deriv Q₂ 0) :
    ∀ t, Q₁ t = Q₂ t := by
  intro t
  have hDODE : ∀ s, deriv (deriv (fun u => Q₁ u - Q₂ u)) s = -ω ^ 2 * (Q₁ s - Q₂ s) := by
    intro s
    have hD : deriv (fun u => Q₁ u - Q₂ u) = deriv Q₁ - deriv Q₂ := by
      ext u
      exact deriv_sub (hQ₁ u) (hQ₂ u)
    calc deriv (deriv (fun u => Q₁ u - Q₂ u)) s
        = deriv (deriv Q₁ - deriv Q₂) s := by rw [hD]
      _ = deriv (deriv Q₁) s - deriv (deriv Q₂) s := deriv_sub (hQ₁' s) (hQ₂' s)
      _ = -ω ^ 2 * Q₁ s - (-ω ^ 2 * Q₂ s) := by rw [hODE₁, hODE₂]
      _ = -ω ^ 2 * (Q₁ s - Q₂ s) := by ring
  have hD0 : (fun u => Q₁ u - Q₂ u) 0 = 0 := by simp [h0]
  have hD'0 : deriv (fun u => Q₁ u - Q₂ u) 0 = 0 := by
    rw [show deriv (fun u => Q₁ u - Q₂ u) 0 = deriv Q₁ 0 - deriv Q₂ 0 from
      deriv_sub (hQ₁ 0) (hQ₂ 0)]
    simp [h0']
  have hDdiff : Differentiable ℝ (fun u => Q₁ u - Q₂ u) := hQ₁.sub hQ₂
  have hD'diff : Differentiable ℝ (deriv (fun u => Q₁ u - Q₂ u)) := by
    have : deriv (fun u => Q₁ u - Q₂ u) = deriv Q₁ - deriv Q₂ := by
      ext u
      exact deriv_sub (hQ₁ u) (hQ₂ u)
    rw [this]
    exact hQ₁'.sub hQ₂'
  have hzero : (fun u => Q₁ u - Q₂ u) t = 0 :=
    lc_zero_energy ω (fun u => Q₁ u - Q₂ u) hω hDdiff hD'diff hDODE hD0 hD'0 t
  have hfinal : Q₁ t - Q₂ t = 0 := by simpa using hzero
  linarith

/-- **LC general solution.** Every solution of the LC equation `Q'' = -ω² Q` (ω ≠ 0) is
`Q(t) = Q(0) cos(ωt) + (Q'(0)/ω) sin(ωt)`. The proposed solution `S` is checked to solve
the same ODE with the same initial data as `Q`, so `lc_uniqueness` gives `Q = S`. -/
theorem lc_general_solution (ω : ℝ) (Q : ℝ → ℝ) (hω : ω ≠ 0)
    (hQ : Differentiable ℝ Q) (hQ' : Differentiable ℝ (deriv Q))
    (hODE : ∀ t, deriv (deriv Q) t = -ω ^ 2 * Q t) (t : ℝ) :
    Q t = Q 0 * Real.cos (ω * t) + deriv Q 0 / ω * Real.sin (ω * t) := by
  -- first derivatives of cos(ω·) and sin(ω·)
  have hcos1 : ∀ s, deriv (fun u => Real.cos (ω * u)) s = -Real.sin (ω * s) * ω := by
    intro s
    have := ((HasDerivAt.const_mul ω (hasDerivAt_id s)).cos).deriv
    simpa using this
  have hsin1 : ∀ s, deriv (fun u => Real.sin (ω * u)) s = Real.cos (ω * s) * ω := by
    intro s
    have := ((HasDerivAt.const_mul ω (hasDerivAt_id s)).sin).deriv
    simpa using this
  -- the proposed solution S and its first derivative S1
  set S := fun s => Q 0 * Real.cos (ω * s) + deriv Q 0 / ω * Real.sin (ω * s) with hS
  set S1 := fun s => -(Q 0 * ω) * Real.sin (ω * s) + deriv Q 0 * Real.cos (ω * s) with hS1
  -- deriv S = S1
  have hSS1 : deriv S = S1 := by
    ext s
    have hadd : S = (fun u => Q 0 * Real.cos (ω * u)) +
        (fun u => deriv Q 0 / ω * Real.sin (ω * u)) := by
      ext u
      simp [hS]
    rw [hadd, deriv_add (by fun_prop) (by fun_prop), deriv_const_mul_field,
      deriv_const_mul_field, hcos1, hsin1]
    simp only [hS1]
    field_simp [hω]
    <;> ring
  -- deriv S1 = -ω² · S
  have hSS1' : deriv S1 = fun s => -ω ^ 2 * S s := by
    ext s
    have hadd : S1 = (fun u => -(Q 0 * ω) * Real.sin (ω * u)) +
        (fun u => deriv Q 0 * Real.cos (ω * u)) := by
      ext u
      simp [hS1]
    rw [hadd, deriv_add (by fun_prop) (by fun_prop), deriv_const_mul_field,
      deriv_const_mul_field, hsin1, hcos1]
    simp only [hS]
    field_simp [hω]
    <;> ring
  -- S solves the ODE
  have hSODE : ∀ s, deriv (deriv S) s = -ω ^ 2 * S s := by
    intro s
    calc deriv (deriv S) s
        = deriv S1 s := by rw [hSS1]
      _ = -ω ^ 2 * S s := by rw [hSS1']
  -- S has the same initial data as Q
  have hSdiff : Differentiable ℝ S := by fun_prop
  have hS'diff : Differentiable ℝ (deriv S) := by
    rw [hSS1]
    fun_prop
  have hQ0 : Q 0 = S 0 := by simp [hS]
  have hQ'0 : deriv Q 0 = deriv S 0 := by
    rw [hSS1]
    simp [hS1]
  -- by uniqueness Q = S
  have hQS : ∀ s, Q s = S s :=
    lc_uniqueness ω Q S hω hQ hQ' hSdiff hS'diff hODE hSODE hQ0 hQ'0
  simpa [hS] using hQS t

end PhysicsLib