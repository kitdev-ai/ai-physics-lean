import Mathlib

/-!
# Newtonian mechanics of point masses in ℝⁿ

This file develops the elementary Newtonian mechanics of a point mass moving in `ℝⁿ =
EuclideanSpace ℝ (Fin n)`: the work-energy theorem in differential (power) form, conservation
of energy for conservative forces `F = -∇V`, and conservation of total momentum for an
isolated two-body system obeying Newton's third law. All statements are about trajectories
`t ↦ x(t)` with velocity `v = x'` and acceleration `a = v'` given as `HasDerivAt`
hypotheses, so no global existence theory for ODEs is needed.

Source: David Morin, *Introduction to Classical Mechanics*, Chapter 7: "Energy" (work-energy
theorem, conservative forces) and Chapter 5: "Momentum Conservation, I" (two-body momentum
conservation, Newton's third law).
-/

namespace PhysicsLib.ClassicalMechanics

open scoped InnerProductSpace RealInnerProductSpace Gradient
open MeasureTheory intervalIntegral Set

variable {n : ℕ}

/-- Kinetic energy of a point mass `m` moving with velocity `v` in `ℝⁿ`:
`T = m ⟨v, v⟩ / 2 = m ‖v‖² / 2`. Source: Morin, *Introduction to Classical Mechanics*,
Ch. 7 ("Energy"). -/
noncomputable def kineticEnergyN (m : ℝ) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  m / 2 * ⟪v, v⟫_ℝ

/-- The kinetic energy `m⟨v, v⟩/2` equals `m‖v‖²/2`. Source: Morin, *Introduction to
Classical Mechanics*, Ch. 7. -/
theorem kineticEnergyN_eq_norm_sq (m : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    kineticEnergyN m v = m / 2 * ‖v‖ ^ 2 := by
  simp only [kineticEnergyN, real_inner_self_eq_norm_sq]

/-- The kinetic energy of a non-negative mass is non-negative. Source: Morin,
*Introduction to Classical Mechanics*, Ch. 7. -/
theorem kineticEnergyN_nonneg {m : ℝ} (hm : 0 ≤ m) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ kineticEnergyN m v := by
  simp only [kineticEnergyN]
  refine mul_nonneg (div_nonneg hm (by norm_num)) real_inner_self_nonneg

section WorkEnergy

/-- **Work-energy theorem, differential form (the power equation).** If a point mass of mass
`m` moves with velocity `v` and acceleration `a` subject to a net force `F` (Newton's second
law `m a(t) = F(t)`), then the kinetic energy changes at the rate given by the power of the
force: `d/dt (m‖v‖²/2) = ⟨F(t), v(t)⟩`. Source: Morin, *Introduction to Classical
Mechanics*, Ch. 7 ("Energy"). -/
theorem work_energy_theorem (m : ℝ) (F v a : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hv : HasDerivAt v (a t) t) (hF : m • a t = F t) :
    deriv (fun s => kineticEnergyN m (v s)) t = ⟪F t, v t⟫_ℝ := by
  have h : HasDerivAt (fun s => kineticEnergyN m (v s))
      (m / 2 * (⟪v t, a t⟫_ℝ + ⟪a t, v t⟫_ℝ)) t :=
    (HasDerivAt.inner ℝ hv hv).const_mul (m / 2)
  rw [h.deriv]
  have h1 : m / 2 * (⟪v t, a t⟫_ℝ + ⟪a t, v t⟫_ℝ) = m * ⟪a t, v t⟫_ℝ := by
    rw [real_inner_comm (v t) (a t)]
    ring
  rw [h1, ← hF, real_inner_smul_left]

/-- **Work-energy theorem, integral form.** The work done by the net force `F` on a point mass
of mass `m` along its trajectory between times `t₁` and `t₂` equals the change in kinetic
energy: `∫ t in t₁..t₂, ⟨F(t), v(t)⟩ dt = m‖v(t₂)‖²/2 - m‖v(t₁)‖²/2`, where `v` is the
velocity with acceleration `a = v'` satisfying Newton's law `m a = F`, and `F`, `v` are
continuous. Source: Morin, *Introduction to Classical Mechanics*, Ch. 7 ("Energy"). -/
theorem work_energy_theorem_integral (m : ℝ) (F v a : ℝ → EuclideanSpace ℝ (Fin n))
    (hv : ∀ t, HasDerivAt v (a t) t) (hF : ∀ t, m • a t = F t)
    (hFc : Continuous F) (hvc : Continuous v) (t₁ t₂ : ℝ) :
    ∫ t in t₁..t₂, ⟪F t, v t⟫_ℝ
      = kineticEnergyN m (v t₂) - kineticEnergyN m (v t₁) := by
  have hderiv : deriv (fun t => kineticEnergyN m (v t)) = (fun t => ⟪F t, v t⟫_ℝ) :=
    funext fun t => work_energy_theorem m F v a t (hv t) (hF t)
  have hdiff : ∀ x ∈ uIcc t₁ t₂, DifferentiableAt ℝ (fun t => kineticEnergyN m (v t)) x :=
    fun x _ => ((HasDerivAt.inner ℝ (hv x) (hv x)).const_mul (m / 2)).differentiableAt
  have hcont : ContinuousOn (fun t => ⟪F t, v t⟫_ℝ) (uIcc t₁ t₂) :=
    (hFc.inner hvc).continuousOn
  exact intervalIntegral.integral_deriv_eq_sub' _ hderiv hdiff hcont

end WorkEnergy

section Conservative

/-- **Energy conservation for conservative forces.** A point mass of mass `m` moving in `ℝⁿ`
under a conservative force derived from the potential energy `V : ℝⁿ → ℝ` conserves its total
energy: Newton's law `m a(t) = -∇V(x(t))` (with `v = x'`, `a = v'`) implies that
`d/dt (m‖v(t)‖²/2 + V(x(t))) = 0`, i.e. the total energy `kineticEnergyN m (v t) + V (x t)`
has the same value at any two times. Source: Morin, *Introduction to Classical Mechanics*,
Ch. 7 ("Energy"). -/
theorem energy_conservation (m : ℝ) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (hV : Differentiable ℝ V) (x v a : ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hnewton : ∀ t, m • a t = -∇ V (x t)) :
    ∀ t₁ t₂, kineticEnergyN m (v t₁) + V (x t₁) = kineticEnergyN m (v t₂) + V (x t₂) := by
  intro t₁ t₂
  have hE : ∀ t, HasDerivAt (fun s => kineticEnergyN m (v s) + V (x s)) 0 t := by
    intro t
    -- kinetic part: d/dt (m⟨v,v⟩/2) = ⟨m a, v⟩
    have hke : HasDerivAt (fun s => kineticEnergyN m (v s)) (⟪m • a t, v t⟫_ℝ) t := by
      have h0 : HasDerivAt (fun s => kineticEnergyN m (v s))
          (m / 2 * (⟪v t, a t⟫_ℝ + ⟪a t, v t⟫_ℝ)) t :=
        (HasDerivAt.inner ℝ (hv t) (hv t)).const_mul (m / 2)
      convert h0 using 1
      · have h1 : m / 2 * (⟪v t, a t⟫_ℝ + ⟪a t, v t⟫_ℝ) = m * ⟪a t, v t⟫_ℝ := by
          rw [real_inner_comm (v t) (a t)]
          ring
        rw [h1, real_inner_smul_left]
    -- potential part: d/dt V(x(t)) = DV(x(t)) v(t) by the chain rule
    have hpot : HasDerivAt (fun s => V (x s)) (fderiv ℝ V (x t) (v t)) t :=
      HasFDerivAt.comp_hasDerivAt t (hV (x t)).hasFDerivAt (hx t)
    -- the two parts cancel: DV(y) w = ⟪∇V(y), w⟫ and m a = -∇V(x)
    have hz : ⟪m • a t, v t⟫_ℝ + fderiv ℝ V (x t) (v t) = 0 := by
      rw [hnewton t]
      have hf : fderiv ℝ V (x t) (v t) = ⟪∇ V (x t), v t⟫_ℝ := by
        rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
      rw [hf]
      simp
    have hsum := hke.add hpot
    rw [hz] at hsum
    exact hsum
  exact is_const_of_deriv_eq_zero
    (fun t => (hE t).differentiableAt) (fun t => (hE t).deriv) t₁ t₂

end Conservative

section TwoBody

/-- **Momentum conservation for an isolated two-body system.** Two point masses `m₁, m₂`
interacting only with each other exert forces `F₁₂` (on body 1) and `F₂₁` (on body 2) that
obey Newton's third law `F₂₁ = -F₁₂` (with `m₁ a₁ = F₁₂`, `m₂ a₂ = F₂₁`). Then the total
momentum `p(t) = m₁ v₁(t) + m₂ v₂(t)` is conserved: it has the same value at any two times.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 5 ("Momentum Conservation, I"). -/
theorem momentum_conservation_two_body (m₁ m₂ : ℝ)
    (v₁ v₂ a₁ a₂ F₁₂ F₂₁ : ℝ → EuclideanSpace ℝ (Fin n))
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hN₁ : ∀ t, m₁ • a₁ t = F₁₂ t) (hN₂ : ∀ t, m₂ • a₂ t = F₂₁ t)
    (hthird : ∀ t, F₂₁ t = -F₁₂ t) :
    ∀ t₁ t₂, m₁ • v₁ t₁ + m₂ • v₂ t₁ = m₁ • v₁ t₂ + m₂ • v₂ t₂ := by
  intro t₁ t₂
  have hp : ∀ t, HasDerivAt (fun s => m₁ • v₁ s + m₂ • v₂ s) 0 t := by
    intro t
    have h0 := (hv₁ t).const_smul m₁ |>.add ((hv₂ t).const_smul m₂)
    have hz : m₁ • a₁ t + m₂ • a₂ t = 0 := by
      rw [hN₁ t, hN₂ t, hthird t]
      abel
    rw [hz] at h0
    exact h0
  exact is_const_of_deriv_eq_zero
    (fun t => (hp t).differentiableAt) (fun t => (hp t).deriv) t₁ t₂

end TwoBody

section CenterOfMass

/-- **Uniform motion of the center of mass.** For an isolated two-body system (Newton's
third law), the center of mass `R = (m₁ x₁ + m₂ x₂) / (m₁ + m₂)` moves uniformly:
`R(t) = R(0) + t V`, where `V = (m₁ v₁(0) + m₂ v₂(0)) / (m₁ + m₂)` is the (constant)
velocity of the center of mass. This is the standard reduction of the two-body problem.
(The hypothesis `m₁ + m₂ ≠ 0` is the physical one — the total mass is nonzero — but the
proof does not invoke it, because Lean defines `0⁻¹ = 0`.)
Source: Morin, *Introduction to Classical Mechanics*, Ch. 5 ("Momentum Conservation, I"). -/
theorem center_of_mass_uniform_motion {n : ℕ} (m₁ m₂ : ℝ) (_hm : m₁ + m₂ ≠ 0)
    (x₁ x₂ v₁ v₂ a₁ a₂ F₁₂ F₂₁ : ℝ → EuclideanSpace ℝ (Fin n))
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t)
    (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hN₁ : ∀ t, m₁ • a₁ t = F₁₂ t) (hN₂ : ∀ t, m₂ • a₂ t = F₂₁ t)
    (hthird : ∀ t, F₂₁ t = -F₁₂ t) :
    ∀ t, (m₁ + m₂)⁻¹ • (m₁ • x₁ t + m₂ • x₂ t)
      = (m₁ + m₂)⁻¹ • (m₁ • x₁ 0 + m₂ • x₂ 0)
        + t • ((m₁ + m₂)⁻¹ • (m₁ • v₁ 0 + m₂ • v₂ 0)) := by
  intro t
  set V := (m₁ + m₂)⁻¹ • (m₁ • v₁ 0 + m₂ • v₂ 0) with hVdef
  -- the velocity of the center of mass is the constant V (total momentum is conserved)
  have hR : ∀ s, HasDerivAt (fun r => (m₁ + m₂)⁻¹ • (m₁ • x₁ r + m₂ • x₂ r)) V s := by
    intro s
    have h1 := ((hx₁ s).const_smul m₁ |>.add ((hx₂ s).const_smul m₂)).const_smul (m₁ + m₂)⁻¹
    have hp := momentum_conservation_two_body m₁ m₂ v₁ v₂ a₁ a₂ F₁₂ F₂₁
      hv₁ hv₂ hN₁ hN₂ hthird s 0
    convert h1 using 1
    · rw [hp]
  -- hence R(t) - t • V has zero derivative everywhere, so it is constant
  have hsub : ∀ s, HasDerivAt (fun r => (m₁ + m₂)⁻¹ • (m₁ • x₁ r + m₂ • x₂ r) - r • V)
      (V - (1 : ℝ) • V) s := by
    intro s
    convert (hR s).sub ((hasDerivAt_id (x := s)).smul_const V) using 1
    · ext r; simp
  have h0 : deriv (fun r => (m₁ + m₂)⁻¹ • (m₁ • x₁ r + m₂ • x₂ r) - r • V) t = 0 := by
    rw [(hsub t).deriv]
    simp
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hsub s).differentiableAt)
    (fun s => by rw [(hsub s).deriv]; simp) t 0
  have hfinal : (m₁ + m₂)⁻¹ • (m₁ • x₁ t + m₂ • x₂ t)
      = (m₁ + m₂)⁻¹ • (m₁ • x₁ 0 + m₂ • x₂ 0) + t • V := by
    have := congrArg (· + t • V) hconst
    simpa using this
  exact hfinal

end CenterOfMass

end PhysicsLib.ClassicalMechanics