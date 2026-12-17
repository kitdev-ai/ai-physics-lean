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

end PhysicsLib