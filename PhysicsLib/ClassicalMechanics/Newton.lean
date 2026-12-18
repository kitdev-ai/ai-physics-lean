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

section Virial

/-- **Virial theorem for a power-law potential, time-averaged form (one dimension).**
For a periodic one-dimensional motion of period `T` (positions `x`, velocity `v = x'`,
acceleration `a = v'`, with `a` continuous) of a particle of mass `m` in the power-law
potential `V(x) = α xⁿ` — Newton's law `m a = -n α xⁿ⁻¹` — the time averages over one
period satisfy

`m ⟨v²⟩ = n α ⟨xⁿ⟩`,  i.e.  `2⟨T_kin⟩ = n⟨V⟩`,

where `⟨f⟩ = (1/T) ∫₀ᵀ f dt`. Proof: `d/dt (x v) = v² + x a`, the time average of a total
derivative vanishes for periodic motion (`[x v]₀ᵀ = 0`), and `x (m a) = -n α xⁿ`.
(The three-dimensional radial form `2⟨T⟩ = ⟨x · ∇V⟩ = n⟨V⟩` follows componentwise.)
Source: Goldstein, *Classical Mechanics* (virial theorem); Landau & Lifshitz,
*Mechanics* (virial theorem). -/
theorem virial_theorem_powerlaw_periodic (m T : ℝ) (n : ℕ) (α : ℝ) (x v a : ℝ → ℝ)
    (hxv : ∀ t, HasDerivAt x (v t) t) (hva : ∀ t, HasDerivAt v (a t) t)
    (ha : Continuous a)
    (hper : ∀ t, x (t + T) = x t) (hper_v : ∀ t, v (t + T) = v t)
    (hnewton : ∀ t, m * a t = -(n : ℝ) * α * x t ^ (n - 1)) :
    m * ((1 / T) * ∫ t in (0)..T, v t ^ 2) = (n : ℝ) * α * ((1 / T) * ∫ t in (0)..T, x t ^ n) := by
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hxv t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hva t).continuousAt
  -- d/dt (x v) = v² + x a
  have hprod : ∀ t, HasDerivAt (fun s => x s * v s) (v t ^ 2 + x t * a t) t := by
    intro t
    have := (hxv t).mul (hva t)
    convert this using 1
    ring
  -- FTC over one period
  have hderiv : deriv (fun s => x s * v s) = (fun t => v t ^ 2 + x t * a t) :=
    funext fun t => (hprod t).deriv
  have hdiff : ∀ s ∈ uIcc (0 : ℝ) T, DifferentiableAt ℝ (fun t => x t * v t) s :=
    fun s _ => (hprod s).differentiableAt
  have hcont : ContinuousOn (fun t => v t ^ 2 + x t * a t) (uIcc (0 : ℝ) T) :=
    ((hvc.pow 2).add (hxc.mul ha)).continuousOn
  have hftc : ∫ t in (0)..T, (v t ^ 2 + x t * a t) = x T * v T - x 0 * v 0 :=
    intervalIntegral.integral_deriv_eq_sub' _ hderiv hdiff hcont
  -- the boundary term vanishes by periodicity
  have hbound : x T * v T - x 0 * v 0 = 0 := by
    have h1 : x T = x 0 := by simpa using hper 0
    have h2 : v T = v 0 := by simpa using hper_v 0
    rw [h1, h2]
    ring
  have hzero : ∫ t in (0)..T, (v t ^ 2 + x t * a t) = 0 := by
    rw [hftc, hbound]
  -- the power-law force law: m (v² + x a) = m v² - n α xⁿ
  have hid : ∀ t, m * (v t ^ 2 + x t * a t) = m * v t ^ 2 - (n : ℝ) * α * x t ^ n := by
    intro t
    have hn := hnewton t
    calc m * (v t ^ 2 + x t * a t)
        = m * v t ^ 2 + x t * (m * a t) := by ring
      _ = m * v t ^ 2 + x t * (-(n : ℝ) * α * x t ^ (n - 1)) := by rw [hn]
      _ = m * v t ^ 2 - (n : ℝ) * α * x t ^ n := by
          cases n with
          | zero => simp
          | succ k =>
              rw [show (k + 1 : ℕ) - 1 = k by omega]
              ring
  -- so ∫₀ᵀ (m v² - n α xⁿ) dt = 0
  have h5 : ∫ t in (0)..T, (m * v t ^ 2 - (n : ℝ) * α * x t ^ n) = 0 := by
    have hcong : (fun t => m * v t ^ 2 - (n : ℝ) * α * x t ^ n)
        = (fun t => m * (v t ^ 2 + x t * a t)) := funext fun t => (hid t).symm
    rw [hcong, intervalIntegral.integral_const_mul, hzero]
    ring
  -- linearity of the integral
  have hmv2 : IntervalIntegrable (fun t => m * v t ^ 2) volume 0 T := by
    have hc : Continuous (fun t : ℝ => m * v t ^ 2) :=
      (continuous_const.mul (hvc.pow 2) : Continuous (fun t : ℝ => (m : ℝ) * v t ^ 2))
    exact hc.intervalIntegrable 0 T
  have hnα : IntervalIntegrable (fun t => (n : ℝ) * α * x t ^ n) volume 0 T := by
    have hc : Continuous (fun t : ℝ => (n : ℝ) * α * x t ^ n) :=
      ((continuous_const.mul continuous_const).mul (hxc.pow n) :
        Continuous (fun t : ℝ => (n : ℝ) * α * x t ^ n))
    exact hc.intervalIntegrable 0 T
  have h6 : (m * ∫ t in (0)..T, v t ^ 2) - ((n : ℝ) * α * ∫ t in (0)..T, x t ^ n) = 0 := by
    have hsub : ∫ t in (0)..T, (m * v t ^ 2 - (n : ℝ) * α * x t ^ n)
        = (∫ t in (0)..T, m * v t ^ 2) - (∫ t in (0)..T, (n : ℝ) * α * x t ^ n) :=
      intervalIntegral.integral_sub hmv2 hnα
    have h1 : ∫ t in (0)..T, m * v t ^ 2 = m * ∫ t in (0)..T, v t ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
    have h2 : ∫ t in (0)..T, (n : ℝ) * α * x t ^ n
        = (n : ℝ) * α * ∫ t in (0)..T, x t ^ n := by
      rw [intervalIntegral.integral_const_mul]
    rw [h1, h2] at hsub
    rw [← hsub]
    exact h5
  have h7 : m * ∫ t in (0)..T, v t ^ 2 = (n : ℝ) * α * ∫ t in (0)..T, x t ^ n := by
    linarith
  calc m * ((1 / T) * ∫ t in (0)..T, v t ^ 2)
      = (1 / T) * (m * ∫ t in (0)..T, v t ^ 2) := by ring
    _ = (1 / T) * ((n : ℝ) * α * ∫ t in (0)..T, x t ^ n) := by rw [h7]
    _ = (n : ℝ) * α * ((1 / T) * ∫ t in (0)..T, x t ^ n) := by ring

/-- **Virial theorem, averaged kinetic/potential form.** For the same periodic
power-law motion, the time-averaged kinetic and potential energies satisfy

`2⟨T_kin⟩ = n⟨V⟩`

with `⟨T_kin⟩ = (1/T)∫₀ᵀ (m/2) v² dt` and `⟨V⟩ = (1/T)∫₀ᵀ α xⁿ dt`. This is
`virial_theorem_powerlaw_periodic` rewritten. Source: Goldstein, *Classical Mechanics*
(virial theorem); Landau & Lifshitz, *Mechanics* (virial theorem). -/
theorem virial_theorem_powerlaw_averaged (m T : ℝ) (n : ℕ) (α : ℝ) (x v a : ℝ → ℝ)
    (hxv : ∀ t, HasDerivAt x (v t) t) (hva : ∀ t, HasDerivAt v (a t) t)
    (ha : Continuous a)
    (hper : ∀ t, x (t + T) = x t) (hper_v : ∀ t, v (t + T) = v t)
    (hnewton : ∀ t, m * a t = -(n : ℝ) * α * x t ^ (n - 1)) :
    2 * ((1 / T) * ∫ t in (0)..T, m / 2 * v t ^ 2)
      = n * ((1 / T) * ∫ t in (0)..T, α * x t ^ n) := by
  have h1 := virial_theorem_powerlaw_periodic m T n α x v a hxv hva ha hper hper_v hnewton
  have h2 : ∫ t in (0)..T, m / 2 * v t ^ 2 = (m / 2) * ∫ t in (0)..T, v t ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
  have h3 : ∫ t in (0)..T, α * x t ^ n = α * ∫ t in (0)..T, x t ^ n := by
    rw [intervalIntegral.integral_const_mul]
  have h4 : 2 * ((1 / T) * ((m / 2) * ∫ t in (0)..T, v t ^ 2))
      = m * ((1 / T) * ∫ t in (0)..T, v t ^ 2) := by ring
  have h5 : (n : ℝ) * ((1 / T) * (α * ∫ t in (0)..T, x t ^ n))
      = (n : ℝ) * α * ((1 / T) * ∫ t in (0)..T, x t ^ n) := by ring
  rw [h2, h3, h4, h5]
  exact h1

end Virial

section GalileanInvariance

/-- **Acceleration invariance under a Galilean boost + translation.** The acceleration of
the boosted trajectory `x(t) + u t + c` equals the acceleration of `x`: the boost is
affine, so its second derivative vanishes. Auxiliary for Galilean invariance of Newton's
law. Source: Goldstein, *Classical Mechanics*, Ch. 1 (Galilean relativity); Morin,
*Introduction to Classical Mechanics*, Ch. 1. -/
lemma deriv_deriv_boost (x v a : ℝ → ℝ) (u c : ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t) (t : ℝ) :
    deriv (deriv (fun s => x s + u * s + c)) t = a t := by
  have hfun : deriv (fun s => x s + u * s + c) = (fun s => v s + u) := by
    funext s
    have h1 : HasDerivAt (fun s => x s + u * s + c) (v s + u) s := by
      have := ((hx s).add ((hasDerivAt_id s).const_mul u)).add (hasDerivAt_const s c)
      convert this using 1
      · ext r; simp
      · ring
    exact h1.deriv
  rw [hfun]
  have := ((hv t).add (hasDerivAt_const t u)).deriv
  convert this using 1
  ring

/-- **Galilean invariance of Newton's second law for pairwise central forces (boost +
translation).** Two particles of masses `m₁, m₂` in one dimension interacting through a
pairwise central force `F = f(x₁ - x₂)(x₁ - x₂)` (Newton's third law: equal and opposite),
with equations of motion `m₁ ẍ₁ = f(x₁-x₂)(x₁-x₂)` and `m₂ ẍ₂ = -f(x₁-x₂)(x₁-x₂)`: for any
boost velocity `u` and translation `c`, the boosted trajectories `xᵢ(t) + u t + c` also
solve Newton's law — accelerations and relative positions (hence forces) are unchanged
(`deriv_deriv_boost`, `(x₁+ut+c)-(x₂+ut+c) = x₁-x₂`). Together with the analogous
statement for spatial translations, this is Galilean relativity: Newton's law for
pairwise central forces is invariant under the Galilean group.
Source: Goldstein, *Classical Mechanics*, Ch. 1 (Galilean relativity); Morin,
*Introduction to Classical Mechanics*, Ch. 1; Newton, *Principia*, Corollary V. -/
theorem galilean_boost_invariance (m₁ m₂ : ℝ) (x₁ x₂ v₁ v₂ a₁ a₂ : ℝ → ℝ) (f : ℝ → ℝ)
    (u c : ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t)
    (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hnewton : ∀ t, m₁ * a₁ t = f (x₁ t - x₂ t) * (x₁ t - x₂ t) ∧
      m₂ * a₂ t = -f (x₁ t - x₂ t) * (x₁ t - x₂ t)) :
    ∀ t, m₁ * deriv (deriv (fun s => x₁ s + u * s + c)) t
        = f ((x₁ t + u * t + c) - (x₂ t + u * t + c))
          * ((x₁ t + u * t + c) - (x₂ t + u * t + c))
      ∧ m₂ * deriv (deriv (fun s => x₂ s + u * s + c)) t
        = -f ((x₁ t + u * t + c) - (x₂ t + u * t + c))
          * ((x₁ t + u * t + c) - (x₂ t + u * t + c)) := by
  intro t
  have hacc1 : deriv (deriv (fun s => x₁ s + u * s + c)) t = a₁ t :=
    deriv_deriv_boost x₁ v₁ a₁ u c hx₁ hv₁ t
  have hacc2 : deriv (deriv (fun s => x₂ s + u * s + c)) t = a₂ t :=
    deriv_deriv_boost x₂ v₂ a₂ u c hx₂ hv₂ t
  have hrel : (x₁ t + u * t + c) - (x₂ t + u * t + c) = x₁ t - x₂ t := by ring
  constructor
  · rw [hacc1, hrel]
    exact (hnewton t).1
  · rw [hacc2, hrel]
    exact (hnewton t).2

/-- **Translation invariance of Newton's second law for pairwise central forces.** The
pure spatial-translation special case (zero boost velocity) of `galilean_boost_invariance`:
shifting both trajectories by a constant `c` preserves Newton's law for pairwise central
forces, since the relative positions and accelerations are unchanged.
Source: Goldstein, *Classical Mechanics*, Ch. 1 (Galilean relativity); Morin,
*Introduction to Classical Mechanics*, Ch. 1. -/
theorem galilean_translation_invariance (m₁ m₂ : ℝ) (x₁ x₂ v₁ v₂ a₁ a₂ : ℝ → ℝ)
    (f : ℝ → ℝ) (c : ℝ)
    (hx₁ : ∀ t, HasDerivAt x₁ (v₁ t) t) (hv₁ : ∀ t, HasDerivAt v₁ (a₁ t) t)
    (hx₂ : ∀ t, HasDerivAt x₂ (v₂ t) t) (hv₂ : ∀ t, HasDerivAt v₂ (a₂ t) t)
    (hnewton : ∀ t, m₁ * a₁ t = f (x₁ t - x₂ t) * (x₁ t - x₂ t) ∧
      m₂ * a₂ t = -f (x₁ t - x₂ t) * (x₁ t - x₂ t)) :
    ∀ t, m₁ * deriv (deriv (fun s => x₁ s + c)) t
        = f ((x₁ t + c) - (x₂ t + c)) * ((x₁ t + c) - (x₂ t + c))
      ∧ m₂ * deriv (deriv (fun s => x₂ s + c)) t
        = -f ((x₁ t + c) - (x₂ t + c)) * ((x₁ t + c) - (x₂ t + c)) := by
  intro t
  have h := galilean_boost_invariance m₁ m₂ x₁ x₂ v₁ v₂ a₁ a₂ f 0 c
    hx₁ hv₁ hx₂ hv₂ hnewton t
  simp only [zero_mul, add_zero] at h
  exact h

/-- **Total momentum is conserved for an N-particle system with pairwise forces obeying
Newton's third law.** For particles indexed by a finite type `ι` with masses `m i`,
positions `x i`, velocities `v i`, accelerations `a i`, and pairwise forces `F i j`
(force on `i` from `j`) satisfying Newton's second law `m i a i = ∑ j, F i j` and
Newton's third law `F i j = -F j i`, the total momentum `P = ∑ i, m i v i` is constant:

`dP/dt = ∑ i, m i a i = ∑ i ∑ j, F i j = 0`

(the double sum cancels pairwise by the third law). Source: Goldstein, *Classical
Mechanics*, Ch. 1 and Ch. 9; Morin, *Introduction to Classical Mechanics*, Ch. 6. -/
theorem total_momentum_conserved_nparticles {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (v a : ι → ℝ → ℝ) (F : ι → ι → ℝ → ℝ)
    (hva : ∀ i t, HasDerivAt (v i) (a i t) t)
    (hnewton : ∀ i t, m i * a i t = ∑ j, F i j t)
    (hthird : ∀ i j t, F i j t = -F j i t) :
    ∀ t₁ t₂, ∑ i, m i * v i t₁ = ∑ i, m i * v i t₂ := by
  intro t₁ t₂
  -- the double sum of pairwise forces vanishes by the third law
  have hsum0 : ∀ t, ∑ i, m i * a i t = 0 := by
    intro t
    have h1 : ∑ i, m i * a i t = ∑ i, ∑ j, F i j t := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hnewton i t]
    have h5 : ∑ i, ∑ j, F i j t = -(∑ i, ∑ j, F i j t) := by
      calc ∑ i, ∑ j, F i j t
          = ∑ i, ∑ j, F j i t := by rw [Finset.sum_comm]
        _ = ∑ i, ∑ j, -F i j t := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hthird j i t]
        _ = -(∑ i, ∑ j, F i j t) := by simp [Finset.sum_neg_distrib]
    linarith
  -- deriv of the total momentum
  have hP : ∀ t, deriv (fun s => ∑ i, m i * v i s) t = ∑ i, m i * a i t := by
    intro t
    have h1 : deriv (fun s => ∑ i, m i * v i s) t
        = ∑ i, deriv (fun s => m i * v i s) t :=
      deriv_fun_sum (fun i _ => ((hva i t).const_mul (m i)).differentiableAt)
    rw [h1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact ((hva i t).const_mul (m i)).deriv
  have hPzero : ∀ t, deriv (fun s => ∑ i, m i * v i s) t = 0 := by
    intro t
    rw [hP]
    exact hsum0 t
  have hPdiff : Differentiable ℝ (fun s => ∑ i, m i * v i s) := by
    intro t
    have := (HasDerivAt.sum (u := Finset.univ)
      (fun i _ => (hva i t).const_mul (m i))).differentiableAt
    convert this using 1
    ext s
    simp
  exact is_const_of_deriv_eq_zero hPdiff hPzero t₁ t₂

end GalileanInvariance

end PhysicsLib.ClassicalMechanics