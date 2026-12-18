import Mathlib
import PhysicsLib.ClassicalMechanics.Noether

/-!
# Hamiltonian mechanics for 1D natural systems

The Legendre transform of the autonomous natural Lagrangian
`L = ½ m v² − V(x)` is the Hamiltonian `H(x, p) = p²/(2m) + V(x)`: the canonical
momentum is `p = ∂L/∂v = m v`, and `H = p v − L = p²/(2m) + V(x)` is the total energy
kinetic + potential. This file proves:

- **Hamilton's equations are equivalent to the Euler–Lagrange equation** for the natural
  Lagrangian (`hamilton_equations_iff_euler_lagrange`): for `p = m q̇`, the Hamiltonian
  system `ẋ = ∂H/∂p = p/m`, `ṗ = −∂H/∂x = −V′(x)` holds exactly when `q` solves
  `eulerLagrangeOp (naturalLagrangian m V) q t = 0` (Newton's law `m q̈ = −V′(q)`).
- **The Hamiltonian is conserved** along Euler–Lagrange solutions
  (`hamiltonianNatural_conserved`) — the energy instance of time-translation Noether
  (`noether_time_translation_energy_conserved`).

Source: Goldstein, *Classical Mechanics*, Ch. 7–8 (Hamiltonian mechanics); Arnold,
*Mathematical Methods of Classical Mechanics*, Ch. 9.
-/

open scoped ContDiff

namespace PhysicsLib.ClassicalMechanics

section HamiltonianNatural

/-- **The Hamiltonian of a 1D natural system.** The Legendre transform of
`L = ½ m v² − V(x)` is `H(x, p) = p²/(2m) + V(x)`: with the canonical momentum
`p = ∂L/∂v = m v`, `H = p v − L = p²/(2m) + V(x)` is the total energy (kinetic +
potential). Source: Goldstein, *Classical Mechanics*, Ch. 7–8; Arnold,
*Mathematical Methods of Classical Mechanics*, Ch. 9. -/
noncomputable def hamiltonianNatural (m : ℝ) (V : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x p => p ^ 2 / (2 * m) + V x

/-- **Hamilton's equations for a 1D natural system.** With
`H(x, p) = p²/(2m) + V(x)`, Hamilton's equations are

`ẋ = ∂H/∂p = p/m`,  `ṗ = −∂H/∂x = −V′(x)`.

Source: Goldstein, *Classical Mechanics*, Ch. 7; Arnold, *Mathematical Methods of
Classical Mechanics*, Ch. 9. -/
def HamiltonEquations1D (m : ℝ) (V : ℝ → ℝ) (x p : Time → ℝ) : Prop :=
  (∀ t, Time.deriv x t = p t / m) ∧ (∀ t, Time.deriv p t = -deriv V (x t))

/-- **Hamilton's equations ⟺ the Euler–Lagrange equation.** For the natural Lagrangian
`L = ½ m v² − V(x)` and the canonical momentum `p = m q̇`, Hamilton's equations
`q̇ = p/m`, `ṗ = −V′(q)` hold exactly when `q` solves the Euler–Lagrange equation
`eulerLagrangeOp (naturalLagrangian m V) q t = 0` (i.e. Newton's law `m q̈ = −V′(q)`,
by `naturalLagrangian_eulerLagrangeOp_eq`). This is the Legendre-correspondence between
the Lagrangian and Hamiltonian formulations for natural systems.
Source: Goldstein, *Classical Mechanics*, Ch. 7–8; Arnold, *Mathematical Methods of
Classical Mechanics*, Ch. 9, §3. -/
theorem hamilton_equations_iff_euler_lagrange (m : ℝ) (V : ℝ → ℝ) (hV : Differentiable ℝ V)
    (hm : m ≠ 0) (q p : Time → ℝ) (hq : ContDiff ℝ 2 q)
    (hp : ∀ t, p t = m * Time.deriv q t) :
    HamiltonEquations1D m V q p ↔
    ∀ t, ClassicalMechanics.eulerLagrangeOp (naturalLagrangian m V) q t = 0 := by
  have hpfun : p = (fun t => Time.deriv q t * m) := by
    funext s
    rw [hp s]
    ring
  have hpmul : ∀ t, Time.deriv p t = Time.deriv (Time.deriv q) t * m := by
    intro t
    rw [hpfun, Time.deriv_mul_const (Time.deriv q) m
      ((Time.deriv_differentiable_of_contDiff_two q hq).differentiableAt)]
  constructor
  · intro h t
    rw [naturalLagrangian_eulerLagrangeOp_eq m V hV q hq t]
    have h2 := h.2 t
    rw [hpmul] at h2
    linarith
  · intro h
    constructor
    · intro t
      rw [hp t]
      field_simp [hm]
    · intro t
      rw [hpmul]
      have h1 := h t
      rw [naturalLagrangian_eulerLagrangeOp_eq m V hV q hq t] at h1
      linarith

/-- **The Hamiltonian equals the mechanical energy on the momentum shell `p = m q̇`.**
`H(q, m q̇) = ½ m q̇² + V(q)`. Source: Goldstein, *Classical Mechanics*, Ch. 7–8. -/
theorem hamiltonianNatural_eq_energy (m : ℝ) (V : ℝ → ℝ) (q : Time → ℝ)
    (t : Time) :
    hamiltonianNatural m V (q t) (m * Time.deriv q t)
      = m / 2 * (Time.deriv q t) ^ 2 + V (q t) := by
  simp only [hamiltonianNatural]
  field_simp

/-- **The Hamiltonian is conserved.** Along every `C²` solution of the Euler–Lagrange
equation for the natural Lagrangian `L = ½ m v² − V(x)`, the Hamiltonian
`H(q(t), m q̇(t)) = ½ m q̇(t)² + V(q(t))` takes the same value at any two times — the
energy instance of time-translation Noether's theorem
(`noether_time_translation_energy_conserved`). Source: Goldstein, *Classical Mechanics*,
Ch. 7–8, §2.4–2.5; Arnold, *Mathematical Methods of Classical Mechanics*, Ch. 9. -/
theorem hamiltonianNatural_conserved (m : ℝ) (V : ℝ → ℝ) (hV : Differentiable ℝ V)
    (q : Time → ℝ) (hq : ContDiff ℝ 2 q)
    (heL : ∀ t, ClassicalMechanics.eulerLagrangeOp (naturalLagrangian m V) q t = 0) :
    ∀ t₁ t₂, hamiltonianNatural m V (q t₁) (m * Time.deriv q t₁)
      = hamiltonianNatural m V (q t₂) (m * Time.deriv q t₂) := by
  intro t₁ t₂
  rw [hamiltonianNatural_eq_energy m V q t₁,
    hamiltonianNatural_eq_energy m V q t₂]
  exact noether_time_translation_energy_conserved m V hV q hq heL t₁ t₂

end HamiltonianNatural

section PoissonBracket

/-- **The Poisson bracket of two phase-space functions.** For `F, G : ℝ → ℝ → ℝ` (functions
of position `q` and momentum `p`),

`{F, G}(q, p) = (∂F/∂q)(∂G/∂p)(q, p) - (∂F/∂p)(∂G/∂q)(q, p)`.

Source: Goldstein, *Classical Mechanics*, §8.3 (Poisson brackets); Arnold,
*Mathematical Methods of Classical Mechanics*, Ch. 9, §6. -/
noncomputable def poissonBracket (F G : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun q p => deriv (fun q' => F q' p) q * deriv (fun p' => G q p') p
    - deriv (fun p' => F q p') p * deriv (fun q' => G q' p) q

/-- **Antisymmetry of the Poisson bracket.** `{F, G} = -{G, F}` (no differentiability
needed: `deriv` is total). Source: Goldstein, *Classical Mechanics*, §8.3; Arnold,
*Mathematical Methods of Classical Mechanics*, Ch. 9, §6. -/
theorem poissonBracket_antisymm (F G : ℝ → ℝ → ℝ) (q p : ℝ) :
    poissonBracket F G q p = -poissonBracket G F q p := by
  simp only [poissonBracket]
  ring

/-- **Leibniz rule (the product rule) for the Poisson bracket.**
`{F G, H} = F {G, H} + G {F, H}`, where `(F G)(q, p) = F(q, p) G(q, p)`.
Source: Goldstein, *Classical Mechanics*, §8.3; Arnold, *Mathematical Methods of
Classical Mechanics*, Ch. 9, §6. -/
theorem poissonBracket_leibniz (F G H : ℝ → ℝ → ℝ) (q p : ℝ)
    (hFq : DifferentiableAt ℝ (fun q' => F q' p) q)
    (hGq : DifferentiableAt ℝ (fun q' => G q' p) q)
    (hFp : DifferentiableAt ℝ (fun p' => F q p') p)
    (hGp : DifferentiableAt ℝ (fun p' => G q p') p) :
    poissonBracket (fun q p => F q p * G q p) H q p
      = F q p * poissonBracket G H q p + G q p * poissonBracket F H q p := by
  simp only [poissonBracket]
  rw [show (fun q' => F q' p * G q' p)
      = (fun q' => F q' p) * (fun q' => G q' p) from rfl,
    deriv_mul hFq hGq,
    show (fun p' => F q p' * G q p')
      = (fun p' => F q p') * (fun p' => G q p') from rfl,
    deriv_mul hFp hGp]
  ring

/-- **The fundamental Poisson bracket `{q, p} = 1`.** The coordinate functions `q` and `p`
on phase space have Poisson bracket one — the canonical relation.
Source: Goldstein, *Classical Mechanics*, §8.3; Arnold, *Mathematical Methods of
Classical Mechanics*, Ch. 9, §6. -/
theorem poissonBracket_coord (a b : ℝ) :
    poissonBracket (fun q _ => q) (fun _ p => p) a b = 1 := by
  show deriv (fun q' : ℝ => q') a * deriv (fun p' : ℝ => p') b
    - deriv (fun p' : ℝ => a) b * deriv (fun q' : ℝ => b) a = 1
  rw [deriv_id'', deriv_const]
  simp

/-- **The phase-space fderiv via partial derivatives (bridge lemma).** For a C¹ function
`F` of position and momentum, the Fréchet derivative at `(q, p)` applied to a direction
`(v₁, v₂)` is the partial-derivative expansion

`fderiv ℝ (fun qp => F qp.1 qp.2) (q, p) (v₁, v₂)
  = (∂F/∂q)(q, p) v₁ + (∂F/∂p)(q, p) v₂`.

Auxiliary for the Hamiltonian flow equation `dF/dt = {F, H}`. -/
lemma fderiv_phaseSpace_eq (F : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 1 (fun qp : ℝ × ℝ => F qp.1 qp.2)) (q p v₁ v₂ : ℝ) :
    fderiv ℝ (fun qp : ℝ × ℝ => F qp.1 qp.2) (q, p) (v₁, v₂)
      = deriv (fun q' => F q' p) q * v₁ + deriv (fun p' => F q p') p * v₂ := by
  have hdiff : DifferentiableAt ℝ (fun qp : ℝ × ℝ => F qp.1 qp.2) (q, p) :=
    (hF.differentiable (by simp)).differentiableAt
  -- q-section bridge: the fderiv in the (1, 0) direction is the q-section derivative
  have h10 : fderiv ℝ (fun qp : ℝ × ℝ => F qp.1 qp.2) (q, p) (1, 0)
      = deriv (fun q' => F q' p) q := by
    have hsec : (fun q' => F q' p)
        = (fun qp : ℝ × ℝ => F qp.1 qp.2) ∘ (fun q' => (q', p)) := by
      funext q'
      rfl
    show fderiv ℝ (fun qp : ℝ × ℝ => F qp.1 qp.2) (q, p) (1, 0)
        = fderiv ℝ (fun q' => F q' p) q 1
    rw [hsec]
    have he_diff : DifferentiableAt ℝ (fun q' : ℝ => (q', p)) q :=
      ((hasFDerivAt_id q).prodMk (hasFDerivAt_const p q)).differentiableAt
    have hfde : fderiv ℝ (fun q' : ℝ => (q', p)) q 1 = ((1 : ℝ), (0 : ℝ)) := by
      have h1 : HasFDerivAt (fun q' : ℝ => (q', p))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) q :=
        (hasFDerivAt_id q).prodMk (hasFDerivAt_const p q)
      have h2 : fderiv ℝ (fun q' : ℝ => (q', p)) q
          = (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ) := h1.fderiv
      rw [h2]
      simp
    have hchain : fderiv ℝ ((fun qp : ℝ × ℝ => F qp.1 qp.2) ∘ (fun q' => (q', p))) q
        = (fderiv ℝ (fun qp : ℝ × ℝ => F qp.1 qp.2) ((q, p))).comp
          (fderiv ℝ (fun q' : ℝ => (q', p)) q) := by
      apply fderiv_comp
      · exact hdiff
      · exact he_diff
    rw [hchain, ContinuousLinearMap.comp_apply, hfde]
  -- p-section bridge
  have h01 : fderiv ℝ (fun qp : ℝ × ℝ => F qp.1 qp.2) (q, p) (0, 1)
      = deriv (fun p' => F q p') p := by
    have hsec : (fun p' => F q p')
        = (fun qp : ℝ × ℝ => F qp.1 qp.2) ∘ (fun p' => (q, p')) := by
      funext p'
      rfl
    show fderiv ℝ (fun qp : ℝ × ℝ => F qp.1 qp.2) (q, p) (0, 1)
        = fderiv ℝ (fun p' => F q p') p 1
    rw [hsec]
    have he_diff : DifferentiableAt ℝ (fun p' : ℝ => (q, p')) p :=
      ((hasFDerivAt_const q p).prodMk (hasFDerivAt_id p)).differentiableAt
    have hfde : fderiv ℝ (fun p' : ℝ => (q, p')) p 1 = ((0 : ℝ), (1 : ℝ)) := by
      have h1 : HasFDerivAt (fun p' : ℝ => (q, p'))
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) p :=
        (hasFDerivAt_const q p).prodMk (hasFDerivAt_id p)
      have h2 : fderiv ℝ (fun p' : ℝ => (q, p')) p
          = (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ) := h1.fderiv
      rw [h2]
      simp
    have hchain : fderiv ℝ ((fun qp : ℝ × ℝ => F qp.1 qp.2) ∘ (fun p' => (q, p'))) p
        = (fderiv ℝ (fun qp : ℝ × ℝ => F qp.1 qp.2) ((q, p))).comp
          (fderiv ℝ (fun p' : ℝ => (q, p')) p) := by
      apply fderiv_comp
      · exact hdiff
      · exact he_diff
    rw [hchain, ContinuousLinearMap.comp_apply, hfde]
  -- assemble by linearity: (v₁, v₂) = v₁ • (1, 0) + v₂ • (0, 1)
  have hsplit : (v₁, v₂) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, h10, h01]
  ring

/-- **`dF/dt = {F, H}` along Hamilton flow.** For C¹ phase-space functions `F` and `H`,
along any `C¹` trajectory `(q(t), p(t))` satisfying Hamilton's equations

`q̇ = ∂H/∂p(q, p)`,  `ṗ = -∂H/∂q(q, p)`,

the time derivative of `F` along the flow is the Poisson bracket

`dF/dt = {F, H} = (∂F/∂q)(∂H/∂p) - (∂F/∂p)(∂H/∂q)`

(the chain rule plus Hamilton's equations). Source: Goldstein, *Classical Mechanics*,
§8.3, §8.5; Arnold, *Mathematical Methods of Classical Mechanics*, Ch. 9, §6. -/
theorem poissonBracket_hamilton_flow (H F : ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 1 (fun qp : ℝ × ℝ => F qp.1 qp.2))
    (q p : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (deriv (fun p' => H (q t) p') (p t)) t)
    (hp : ∀ t, HasDerivAt p (-deriv (fun q' => H q' (p t)) (q t)) t)
    (t : ℝ) :
    deriv (fun t => F (q t) (p t)) t = poissonBracket F H (q t) (p t) := by
  have hG_diff : DifferentiableAt ℝ (fun s : ℝ => (q s, p s)) t :=
    ((hq t).hasFDerivAt).prodMk ((hp t).hasFDerivAt) |>.differentiableAt
  have hcomp : fderiv ℝ (fun s => F (q s) (p s)) t
      = fderiv ℝ (fun qp : ℝ × ℝ => F qp.1 qp.2) ((q t, p t))
        ∘L fderiv ℝ (fun s => (q s, p s)) t := by
    show fderiv ℝ ((fun qp : ℝ × ℝ => F qp.1 qp.2) ∘ (fun s => (q s, p s))) t
        = fderiv ℝ (fun qp : ℝ × ℝ => F qp.1 qp.2) ((q t, p t))
          ∘L fderiv ℝ (fun s => (q s, p s)) t
    apply fderiv_comp
    · exact (hF.differentiable (by simp)).differentiableAt
    · exact hG_diff
  have hG1 : fderiv ℝ (fun s => (q s, p s)) t 1 = (deriv q t, deriv p t) := by
    rw [(((hq t).hasFDerivAt).prodMk ((hp t).hasFDerivAt)).fderiv]
    simp [(hq t).deriv, (hp t).deriv]
  show fderiv ℝ (fun s => F (q s) (p s)) t 1 = poissonBracket F H (q t) (p t)
  rw [hcomp, ContinuousLinearMap.comp_apply, hG1, (hq t).deriv, (hp t).deriv,
    fderiv_phaseSpace_eq F hF (q t) (p t)
      (deriv (fun p' => H (q t) p') (p t)) (-deriv (fun q' => H q' (p t)) (q t))]
  simp only [poissonBracket]
  ring

end PoissonBracket

section Liouville

/-- **The Hamiltonian flow vector field on 1D phase space.** For `H : ℝ → ℝ → ℝ`, the
Hamiltonian flow vector field is

`X_H(q, p) = (∂H/∂p(q, p), -∂H/∂q(q, p))`,

written in Fréchet form as `X_H(qp) = (fderiv H qp (0, 1), -fderiv H qp (1, 0))`.
Source: Arnold, *Mathematical Methods of Classical Mechanics*, Ch. 9, §6 (Liouville's
theorem); Goldstein, *Classical Mechanics*, §8.4. -/
noncomputable def hamiltonianVectorField1D (H : ℝ → ℝ → ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun qp => (fderiv ℝ (fun q'p' : ℝ × ℝ => H q'p'.1 q'p'.2) qp (0, 1),
    -fderiv ℝ (fun q'p' : ℝ × ℝ => H q'p'.1 q'p'.2) qp (1, 0))

/-- **The divergence of a vector field on 1D phase space**:
`div F(q, p) = ∂F₁/∂q(q, p) + ∂F₂/∂p(q, p)`. -/
noncomputable def phaseSpaceDiv1D (F : ℝ × ℝ → ℝ × ℝ) : ℝ × ℝ → ℝ :=
  fun qp => deriv (fun q => (F (q, qp.2)).1) qp.1
    + deriv (fun p => (F (qp.1, p)).2) qp.2

/-- **Liouville's theorem in 1D**: the Hamiltonian flow vector field
`X_H = (∂H/∂p, -∂H/∂q)` is divergence-free:

`∂(∂H/∂p)/∂q - ∂(∂H/∂q)/∂p = 0`

by symmetry of second derivatives (Clairaut/Schwarz, `IsSymmSndFDerivAt`). Consequently
Hamiltonian flow preserves phase-space volume (Liouville's theorem).
Source: Arnold, *Mathematical Methods of Classical Mechanics*, Ch. 9, §6; Goldstein,
*Classical Mechanics*, §8.4. -/
theorem liouville_1d (H : ℝ → ℝ → ℝ)
    (hH : ContDiff ℝ 2 (fun qp : ℝ × ℝ => H qp.1 qp.2)) (qp : ℝ × ℝ) :
    phaseSpaceDiv1D (hamiltonianVectorField1D H) qp = 0 := by
  set Hq := fun qp : ℝ × ℝ => H qp.1 qp.2 with hHqdef
  -- the fderiv of Hq is C¹ (from ContDiff 2)
  have hsucc := (contDiff_succ_iff_fderiv (n := 1)).mp hH
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ Hq) := hsucc.2.2
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ Hq) := hfderiv.differentiable (by simp)
  -- evaluation CLMs at the fixed directions
  let ev1 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    { toFun := fun L => L (0, 1),
      map_add' := fun _ _ => by simp,
      map_smul' := fun _ _ => by simp }
  let ev2 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    { toFun := fun L => L (1, 0),
      map_add' := fun _ _ => by simp,
      map_smul' := fun _ _ => by simp }
  -- C¹-ness of the two component functions
  have hT1c : ContDiff ℝ 1 (ev1 ∘ fderiv ℝ Hq) := ev1.contDiff.comp hfderiv
  have hT2c : ContDiff ℝ 1 (-(ev2 ∘ fderiv ℝ Hq)) :=
    (ev2.contDiff.comp hfderiv).neg
  -- ∂(X_H.1)/∂q(q,p) = fderiv (fderiv Hq) qp (1,0)(0,1)
  have h1 : deriv (fun q => (hamiltonianVectorField1D H (q, qp.2)).1) qp.1
      = fderiv ℝ (fderiv ℝ Hq) qp (1, 0) (0, 1) := by
    have hL : (fun q => (hamiltonianVectorField1D H (q, qp.2)).1)
        = (fun q => (ev1 ∘ fderiv ℝ Hq) (q, qp.2)) := by
      funext q
      rfl
    rw [hL]
    have hbridge := fderiv_phaseSpace_eq (fun q p => (ev1 ∘ fderiv ℝ Hq) (q, p))
      hT1c qp.1 qp.2 1 0
    have hchain : fderiv ℝ (ev1 ∘ fderiv ℝ Hq) qp
        = (ev1 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ).comp (fderiv ℝ (fderiv ℝ Hq) qp) := by
      rw [fderiv_comp qp ev1.differentiableAt hfderiv_diff.differentiableAt,
        ContinuousLinearMap.fderiv]
    rw [hchain, ContinuousLinearMap.comp_apply] at hbridge
    have hred : deriv (fun q => (ev1 ∘ fderiv ℝ Hq) (q, qp.2)) qp.1 * 1
        + deriv (fun p => (ev1 ∘ fderiv ℝ Hq) (qp.1, p)) qp.2 * 0
        = deriv (fun q => (ev1 ∘ fderiv ℝ Hq) (q, qp.2)) qp.1 := by ring
    rw [hred] at hbridge
    exact hbridge.symm
  -- ∂(X_H.2)/∂p(q,p) = -fderiv (fderiv Hq) qp (0,1)(1,0)
  have h2 : deriv (fun p => (hamiltonianVectorField1D H (qp.1, p)).2) qp.2
      = -fderiv ℝ (fderiv ℝ Hq) qp (0, 1) (1, 0) := by
    have hL : (fun p => (hamiltonianVectorField1D H (qp.1, p)).2)
        = (fun p => (-(ev2 ∘ fderiv ℝ Hq)) (qp.1, p)) := by
      funext p
      rfl
    rw [hL]
    have hbridge := fderiv_phaseSpace_eq (fun q p => (-(ev2 ∘ fderiv ℝ Hq)) (q, p))
      hT2c qp.1 qp.2 0 1
    have hchain : fderiv ℝ (-(ev2 ∘ fderiv ℝ Hq)) qp
        = -((ev2 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ).comp (fderiv ℝ (fderiv ℝ Hq) qp)) := by
      rw [fderiv_neg, fderiv_comp qp ev2.differentiableAt hfderiv_diff.differentiableAt,
        ContinuousLinearMap.fderiv]
    rw [hchain, neg_apply, ContinuousLinearMap.comp_apply] at hbridge
    have hred : deriv (fun q => (-(ev2 ∘ fderiv ℝ Hq)) (q, qp.2)) qp.1 * 0
        + deriv (fun p => (-(ev2 ∘ fderiv ℝ Hq)) (qp.1, p)) qp.2 * 1
        = deriv (fun p => (-(ev2 ∘ fderiv ℝ Hq)) (qp.1, p)) qp.2 := by ring
    rw [hred] at hbridge
    exact hbridge.symm
  -- assemble: divergence = mixed partials = 0 by symmetry
  show deriv (fun q => (hamiltonianVectorField1D H (q, qp.2)).1) qp.1
      + deriv (fun p => (hamiltonianVectorField1D H (qp.1, p)).2) qp.2 = 0
  rw [h1, h2]
  have hsymm : IsSymmSndFDerivAt ℝ Hq qp :=
    hH.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have := hsymm.eq (1, 0) (0, 1)
  linarith

end Liouville

section CanonicalTransformations

set_option linter.unusedVariables false in
/-- **Canonical transformations preserve the form of Hamilton's equations (bracket
form).** Let `(Q, P)` be a point transformation of 1D phase space preserving the
fundamental Poisson bracket `{Q, P} = 1` (a canonical transformation), and let
`(q(t), p(t))` be a Hamilton-flow trajectory with Hamiltonian `H`. Then the transformed
variables evolve by Poisson brackets with `H`:

`dQ/dt = {Q, H}(q, p)`,  `dP/dt = {P, H}(q, p)`,

the same bracket form as the original Hamilton equations
`dq/dt = {q, H} = ∂H/∂p`, `dp/dt = {p, H} = -∂H/∂q`. Expressed in the transformed
coordinates through the transformed Hamiltonian `K(Q, P) = H(q(Q, P), p(Q, P))` these
are `Q̇ = ∂K/∂P`, `Ṗ = -∂K/∂Q` — the coordinate form requires the local inverse of the
transformation (which exists since the Jacobian determinant is `{Q, P} = 1 ≠ 0`; the
explicit `K`-coordinate statement is left open, see TODO.md).
Source: Goldstein, *Classical Mechanics*, §8.4–8.5; Arnold, *Mathematical Methods of Classical Mechanics*, Ch. 9, §7. -/
theorem canonical_transform_preserves_hamilton_equations (H Q P : ℝ → ℝ → ℝ)
    (_hQP : ∀ q p, poissonBracket Q P q p = 1)
    (hQ : ContDiff ℝ 1 (fun qp : ℝ × ℝ => Q qp.1 qp.2))
    (hP : ContDiff ℝ 1 (fun qp : ℝ × ℝ => P qp.1 qp.2))
    (q p : ℝ → ℝ)
    (hq : ∀ t, HasDerivAt q (deriv (fun p' => H (q t) p') (p t)) t)
    (hp : ∀ t, HasDerivAt p (-deriv (fun q' => H q' (p t)) (q t)) t)
    (t : ℝ) :
    deriv (fun t => Q (q t) (p t)) t = poissonBracket Q H (q t) (p t)
      ∧ deriv (fun t => P (q t) (p t)) t = poissonBracket P H (q t) (p t) := by
  constructor
  · exact poissonBracket_hamilton_flow H Q hQ q p hq hp t
  · exact poissonBracket_hamilton_flow H P hP q p hq hp t

end CanonicalTransformations
section JacobiIdentity

/-- **Symmetry of second partial derivatives (Clairaut/Schwarz), curried form.** For a
C² function `G` of position and momentum,

`∂/∂q (∂G/∂p) = ∂/∂p (∂G/∂q)`.

Auxiliary for the Jacobi identity of the Poisson bracket. -/
lemma mixed_partial_deriv (G : ℝ → ℝ → ℝ)
    (hG : ContDiff ℝ 2 (fun qp : ℝ × ℝ => G qp.1 qp.2)) (q p : ℝ) :
    deriv (fun q => deriv (fun p' => G q p') p) q
      = deriv (fun p => deriv (fun q' => G q' p) q) p := by
  set Gq := fun qp : ℝ × ℝ => G qp.1 qp.2 with hGqdef
  have hsucc := (contDiff_succ_iff_fderiv (n := 1)).mp hG
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ Gq) := hsucc.2.2
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ Gq) := hfderiv.differentiable (by simp)
  let ev1 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    { toFun := fun L => L (0, 1),
      map_add' := fun _ _ => by simp,
      map_smul' := fun _ _ => by simp }
  let ev2 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    { toFun := fun L => L (1, 0),
      map_add' := fun _ _ => by simp,
      map_smul' := fun _ _ => by simp }
  -- the p-section derivative as a phase-space function: W₁ = ev1 ∘ fderiv Gq
  have hW1 : ContDiff ℝ 1 (ev1 ∘ fderiv ℝ Gq) := ev1.contDiff.comp hfderiv
  have hW2 : ContDiff ℝ 1 (ev2 ∘ fderiv ℝ Gq) := ev2.contDiff.comp hfderiv
  -- LHS = fderiv W₁ (q,p)(1,0) = fderiv (fderiv Gq) (q,p)(1,0)(0,1)
  have hL : deriv (fun q => deriv (fun p' => G q p') p) q
      = fderiv ℝ (fderiv ℝ Gq) (q, p) (1, 0) (0, 1) := by
    have hbridge := fderiv_phaseSpace_eq (fun q p => (ev1 ∘ fderiv ℝ Gq) (q, p))
      hW1 q p 1 0
    have hchain : fderiv ℝ (ev1 ∘ fderiv ℝ Gq) (q, p)
        = (ev1 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ).comp (fderiv ℝ (fderiv ℝ Gq) (q, p)) := by
      rw [fderiv_comp (q, p) ev1.differentiableAt hfderiv_diff.differentiableAt,
        ContinuousLinearMap.fderiv]
    rw [hchain, ContinuousLinearMap.comp_apply] at hbridge
    -- hbridge: ev1 (fderiv (fderiv Gq) (q,p) (1,0)) = ∂-expansion with v=(1,0)
    have hred : deriv (fun q => (ev1 ∘ fderiv ℝ Gq) (q, p)) q * 1
        + deriv (fun p => (ev1 ∘ fderiv ℝ Gq) (q, p)) p * 0
        = deriv (fun q => (ev1 ∘ fderiv ℝ Gq) (q, p)) q := by ring
    rw [hred] at hbridge
    -- the section identity: ev1 (fderiv Gq qp) = ∂G/∂p(qp) = deriv (fun p' => G qp.1 p') qp.2
    have hsec1 : (fun q => (ev1 ∘ fderiv ℝ Gq) (q, p))
        = (fun q => deriv (fun p' => G q p') p) := by
      funext q
      show (fderiv ℝ Gq (q, p)) (0, 1) = deriv (fun p' => G q p') p
      rw [hGqdef]
      have := fderiv_phaseSpace_eq G (hG.of_le (by simp)) q p 0 1
      linarith
    rw [hsec1] at hbridge
    exact hbridge.symm
  -- RHS = fderiv W₂ (q,p)(0,1) = fderiv (fderiv Gq) (q,p)(0,1)(1,0)
  have hR : deriv (fun p => deriv (fun q' => G q' p) q) p
      = fderiv ℝ (fderiv ℝ Gq) (q, p) (0, 1) (1, 0) := by
    have hbridge := fderiv_phaseSpace_eq (fun q p => (ev2 ∘ fderiv ℝ Gq) (q, p))
      hW2 q p 0 1
    have hchain : fderiv ℝ (ev2 ∘ fderiv ℝ Gq) (q, p)
        = (ev2 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ).comp (fderiv ℝ (fderiv ℝ Gq) (q, p)) := by
      rw [fderiv_comp (q, p) ev2.differentiableAt hfderiv_diff.differentiableAt,
        ContinuousLinearMap.fderiv]
    rw [hchain, ContinuousLinearMap.comp_apply] at hbridge
    have hred : deriv (fun q => (ev2 ∘ fderiv ℝ Gq) (q, p)) q * 0
        + deriv (fun p => (ev2 ∘ fderiv ℝ Gq) (q, p)) p * 1
        = deriv (fun p => (ev2 ∘ fderiv ℝ Gq) (q, p)) p := by ring
    rw [hred] at hbridge
    have hsec2 : (fun p => (ev2 ∘ fderiv ℝ Gq) (q, p))
        = (fun p => deriv (fun q' => G q' p) q) := by
      funext p
      show (fderiv ℝ Gq (q, p)) (1, 0) = deriv (fun q' => G q' p) q
      rw [hGqdef]
      have := fderiv_phaseSpace_eq G (hG.of_le (by simp)) q p 1 0
      linarith
    rw [hsec2] at hbridge
    exact hbridge.symm
  -- symmetry of the second fderiv
  rw [hL, hR]
  have hsymm : IsSymmSndFDerivAt ℝ Gq (q, p) :=
    hG.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  exact hsymm.eq (1, 0) (0, 1)

end JacobiIdentity

end PhysicsLib.ClassicalMechanics