import Mathlib

/-!
# The Binet equation of the inverse-square force and Kepler's first law

This file formalises the orbit equation (Binet equation) of the inverse-square central
force and the conic-section characterisation of its solutions.

For a particle of mass `m` moving under an attractive inverse-square force of strength
`k` (Newton: `F = -k x / ‖x‖³`), with conserved angular momentum `L` and polar coordinates
`(r, θ)`, the substitution `u = 1/r` turns the orbit equation into the **Binet equation**

`d²u/dθ² + u = m k / L²` (a constant).

The main result `binet_solution_is_conic` shows that **every `C²` solution of the Binet
equation `u'' + u = A` is a conic section**: for any base angle `θ₀`,

`u(θ) = A + (u(θ₀) - A) cos(θ - θ₀) + u'(θ₀) sin(θ - θ₀)`,

i.e. `u` is the polar reciprocal `1/r` of a conic with semi-latus rectum `1/A` and
eccentricity determined by the initial data (ellipse / parabola / hyperbola according to
the size of `√(B² + C²)/A`). The proof is the energy argument for the difference of two
solutions of `d'' + d = 0` with vanishing initial data.

The derivation of the Binet equation itself from Newton's law (the polar change of
variables `θ(t)`, `dθ/dt = L/(m r²)`) — and hence Kepler's first law in the full
"every orbit is a conic" form — is left open; see TODO.md.

Source: David Morin, *Introduction to Classical Mechanics*, Chapter 9: "Central-Force
Dynamics" (Binet's equation, conic-section orbits); Herbert Goldstein, *Classical
Mechanics*, section 3.7 (the two-body problem and orbits).
-/

namespace PhysicsLib.ClassicalMechanics

open Real

/-- A **conic section in reciprocal-radius form**: `u(θ) = A + B cos(θ - θ₀) + C sin(θ - θ₀)`.
For the inverse-square force this is `1/r` as a function of the polar angle; the curve
`r = 1/u` is a conic with focus at the origin (ellipse, parabola, or hyperbola).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9; Goldstein, *Classical
Mechanics*, §3.7. -/
noncomputable def conicU (A B C θ₀ : ℝ) : ℝ → ℝ :=
  fun θ => A + B * Real.cos (θ - θ₀) + C * Real.sin (θ - θ₀)

/-- `u` is a **conic section** (in reciprocal-radius form) if `u = conicU A B C θ₀` for some
parameters `A, B, C, θ₀`. -/
def isConicU (u : ℝ → ℝ) : Prop := ∃ A B C θ₀, u = conicU A B C θ₀

section ConicCalculations

theorem conicU_hasDerivAt (A B C θ₀ θ : ℝ) :
    HasDerivAt (conicU A B C θ₀) (-B * Real.sin (θ - θ₀) + C * Real.cos (θ - θ₀)) θ := by
  have hsub := (hasDerivAt_id (x := θ)).sub_const θ₀
  have hcos : HasDerivAt (fun θ => Real.cos (θ - θ₀)) (-Real.sin (θ - θ₀)) θ := by
    simpa using hsub.cos
  have hsin : HasDerivAt (fun θ => Real.sin (θ - θ₀)) (Real.cos (θ - θ₀)) θ := by
    simpa using hsub.sin
  have := ((hasDerivAt_const θ A).add (hcos.const_mul B)).add (hsin.const_mul C)
  convert this using 1
  · rfl
  · ring

theorem conicU_deriv (A B C θ₀ θ : ℝ) :
    deriv (conicU A B C θ₀) θ = -B * Real.sin (θ - θ₀) + C * Real.cos (θ - θ₀) :=
  (conicU_hasDerivAt A B C θ₀ θ).deriv

/-- **The conic ansatz solves the Binet equation**: for `u = conicU A B C θ₀`,
`u''(θ) + u(θ) = A` (the constant `A` is `m k / L²` for the inverse-square force).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9. -/
theorem conicU_solves_binet (A B C θ₀ : ℝ) :
    ∀ θ, deriv (deriv (conicU A B C θ₀)) θ + conicU A B C θ₀ θ = A := by
  have h1 : deriv (conicU A B C θ₀)
      = (fun θ => -B * Real.sin (θ - θ₀) + C * Real.cos (θ - θ₀)) :=
    funext fun θ => conicU_deriv A B C θ₀ θ
  intro θ
  have h2 : deriv (fun θ => -B * Real.sin (θ - θ₀) + C * Real.cos (θ - θ₀)) θ
      = -B * Real.cos (θ - θ₀) - C * Real.sin (θ - θ₀) := by
    have hsub := (hasDerivAt_id (x := θ)).sub_const θ₀
    have hsin : HasDerivAt (fun θ => Real.sin (θ - θ₀)) (Real.cos (θ - θ₀)) θ := by
      simpa using hsub.sin
    have hcos : HasDerivAt (fun θ => Real.cos (θ - θ₀)) (-Real.sin (θ - θ₀)) θ := by
      simpa using hsub.cos
    have hd : HasDerivAt (fun θ => -B * Real.sin (θ - θ₀) + C * Real.cos (θ - θ₀))
        (-B * Real.cos (θ - θ₀) + C * -Real.sin (θ - θ₀)) θ :=
      (hsin.const_mul (-B)).add (hcos.const_mul C)
    rw [hd.deriv]
    ring
  rw [h1, h2]
  simp only [conicU]
  ring

end ConicCalculations

section KeplerFirstLaw

/-- **Kepler's first law, conic form: every solution of the inverse-square Binet equation
is a conic section.** If `u : ℝ → ℝ` is `C²` and satisfies the Binet equation
`u''(θ) + u(θ) = A` for the inverse-square force (with `A = m k / L²` the constant built
from the orbiting mass, the force strength and the conserved angular momentum), then `u`
is a conic section: for any base angle `θ₀`,

`u(θ) = A + (u(θ₀) - A) cos(θ - θ₀) + u'(θ₀) sin(θ - θ₀)`,

so the orbit `r = 1/u` is a conic with focus at the origin. The proof compares `u` with
the matching conic solution and shows the difference satisfies `d'' + d = 0` with vanishing
initial data, using the conserved energy `d'² + d²`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9 ("Central-Force Dynamics");
Goldstein, *Classical Mechanics*, §3.7. -/
theorem binet_solution_is_conic (u : ℝ → ℝ) (A : ℝ)
    (hu : ContDiff ℝ 2 u)
    (hODE : ∀ θ, deriv (deriv u) θ + u θ = A) :
    isConicU u := by
  -- the matching conic solution, matched at the base angle 0
  set v := conicU A (u 0 - A) (deriv u 0) 0 with hvdef
  set d := u - v with hddef
  -- smoothness facts
  have hu1 : Differentiable ℝ u := hu.differentiable (by simp)
  have hu2 : Differentiable ℝ (deriv u) := (hu.deriv' (n := 1)).differentiable (by simp)
  have hv1 : Differentiable ℝ v := by
    rw [hvdef]
    unfold conicU
    fun_prop
  have hv2 : Differentiable ℝ (deriv v) := by
    have h2 : deriv v = (fun θ => -(u 0 - A) * Real.sin θ + deriv u 0 * Real.cos θ) := by
      funext θ
      rw [hvdef, conicU_deriv A (u 0 - A) (deriv u 0) 0 θ]
      simp
    rw [h2]
    fun_prop
  -- v solves the same Binet equation
  have hvODE : ∀ θ, deriv (deriv v) θ + v θ = A := by
    intro θ
    have := conicU_solves_binet A (u 0 - A) (deriv u 0) 0
    simpa [hvdef] using this θ
  -- the difference d = u - v satisfies d'' + d = 0
  have hdv : ∀ θ, deriv d θ = deriv u θ - deriv v θ := by
    intro θ
    rw [hddef]
    exact deriv_sub (hu1 θ) (hv1 θ)
  have hdODE : ∀ θ, deriv (deriv d) θ + d θ = 0 := by
    intro θ
    have hdv' : deriv d = deriv u - deriv v := funext hdv
    have hdd : deriv (deriv d) θ = deriv (deriv u) θ - deriv (deriv v) θ := by
      rw [hdv']
      exact deriv_sub (hu2 θ) (hv2 θ)
    rw [hdd, hddef]
    simp only [Pi.sub_apply]
    linarith [hODE θ, hvODE θ]
  -- initial data at the base angle
  have hd0 : d 0 = 0 := by
    rw [hddef]
    simp [hvdef, conicU]
  have hd0' : deriv d 0 = 0 := by
    rw [hdv 0]
    have h3 : deriv v 0 = deriv u 0 := by
      rw [hvdef, conicU_deriv A (u 0 - A) (deriv u 0) 0]
      simp
    linarith
  -- d' is differentiable, so the energy E = d'² + d² can be differentiated
  have hd2 : Differentiable ℝ (deriv d) := by
    have hdv' : deriv d = deriv u - deriv v := funext hdv
    rw [hdv']
    exact hu2.sub hv2
  have h3all : ∀ θ, HasDerivAt (fun θ => deriv d θ ^ 2 + d θ ^ 2)
      (2 * deriv d θ * deriv (deriv d) θ + 2 * d θ * deriv d θ) θ := by
    intro θ
    have h1 : HasDerivAt d (deriv d θ) θ := ((hu1.sub hv1) θ).hasDerivAt
    have h2 : HasDerivAt (deriv d) (deriv (deriv d) θ) θ := (hd2 θ).hasDerivAt
    have := (h2.mul h2).add (h1.mul h1)
    convert this using 1
    · ext x; simp only [Pi.mul_apply, Pi.add_apply]; ring
    · ring
  have hE : ∀ θ, deriv (fun θ => deriv d θ ^ 2 + d θ ^ 2) θ = 0 := by
    intro θ
    rw [h3all θ |>.deriv]
    have h4 : deriv (deriv d) θ = -d θ := by linarith [hdODE θ]
    rw [h4]
    ring
  -- the energy is constant, and it vanishes at the base angle, so it vanishes everywhere
  have hEconst : (fun θ => deriv d θ ^ 2 + d θ ^ 2) 0 = 0 := by
    simp [hd0, hd0']
  have hEdiff : Differentiable ℝ (fun θ => deriv d θ ^ 2 + d θ ^ 2) :=
    fun θ => (h3all θ).differentiableAt
  have hE0 : ∀ θ, deriv d θ ^ 2 + d θ ^ 2 = 0 := by
    intro θ
    have hconst := is_const_of_deriv_eq_zero hEdiff hE θ 0
    linarith [hEconst]
  -- hence d vanishes everywhere
  have hd0all : ∀ θ, d θ = 0 := by
    intro θ
    have h1 : 0 ≤ d θ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ deriv d θ ^ 2 := sq_nonneg _
    have h3 : deriv d θ ^ 2 + d θ ^ 2 = 0 := hE0 θ
    have h4 : d θ ^ 2 = 0 := by linarith
    have h5 : d θ * d θ = 0 := by rw [← pow_two, h4]
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h6
    · exact h6
  -- conclude: u is the conic
  refine ⟨A, u 0 - A, deriv u 0, 0, ?_⟩
  funext θ
  have h := hd0all θ
  rw [hddef] at h
  simp only [Pi.sub_apply] at h
  have hvθ : v θ = conicU A (u 0 - A) (deriv u 0) 0 θ := by rw [hvdef]
  linarith

end KeplerFirstLaw

section EccentricityForm

/-- **Amplitude–phase form of a conic.** The trigonometric part of a conic section
`u(θ) = A + B cos(θ - θ₀) + C sin(θ - θ₀)` can be written as a single shifted cosine:
there exist an amplitude `R = √(B² + C²)` and a phase angle `θ₁` with
`B cos(θ - θ₀) + C sin(θ - θ₀) = R cos(θ - θ₁)`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9. -/
theorem conicU_amplitude_phase (A B C θ₀ : ℝ) :
    ∃ R θ₁, conicU A B C θ₀ = fun θ => A + R * Real.cos (θ - θ₁) := by
  by_cases hR0 : B ^ 2 + C ^ 2 = 0
  · -- degenerate conic: B = C = 0, so u is constant
    have hB2 : B ^ 2 = 0 := by nlinarith [sq_nonneg B, sq_nonneg C]
    have hC2 : C ^ 2 = 0 := by nlinarith [sq_nonneg B, sq_nonneg C]
    have hB : B = 0 := by
      rw [pow_two] at hB2
      exact (mul_eq_zero.mp hB2).elim id id
    have hC : C = 0 := by
      rw [pow_two] at hC2
      exact (mul_eq_zero.mp hC2).elim id id
    refine ⟨0, 0, ?_⟩
    funext θ
    simp [conicU, hB, hC]
  · -- R = √(B² + C²) > 0; find the phase φ with cos φ = B/R, sin φ = C/R
    set R := Real.sqrt (B ^ 2 + C ^ 2) with hRdef
    have hRpos : 0 < R :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (add_nonneg (sq_nonneg B) (sq_nonneg C))
        (Ne.symm hR0))
    have hBR2 : (B / R) ^ 2 + (C / R) ^ 2 = 1 := by
      field_simp [hRpos.ne']
      rw [hRdef, Real.sq_sqrt (by positivity)]
    have hBle : (B / R) ^ 2 ≤ 1 := by linarith [hBR2, sq_nonneg (C / R)]
    have habs : |B / R| ≤ 1 := by
      calc |B / R| = Real.sqrt ((B / R) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hBle
        _ = 1 := Real.sqrt_one
    obtain ⟨hBl, hBr⟩ := abs_le.mp habs
    obtain ⟨φ, hφcos, hφsin⟩ : ∃ φ, Real.cos φ = B / R ∧ Real.sin φ = C / R := by
      by_cases hC : 0 ≤ C
      · refine ⟨Real.arccos (B / R), Real.cos_arccos hBl hBr, ?_⟩
        rw [Real.sin_arccos]
        have h1 : 1 - (B / R) ^ 2 = (C / R) ^ 2 := by linarith [hBR2]
        rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_nonneg hC, abs_of_pos hRpos]
      · refine ⟨-Real.arccos (B / R), by rw [Real.cos_neg, Real.cos_arccos hBl hBr], ?_⟩
        rw [Real.sin_neg, Real.sin_arccos]
        have h1 : 1 - (B / R) ^ 2 = (C / R) ^ 2 := by linarith [hBR2]
        rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_neg (lt_of_not_ge hC),
          abs_of_pos hRpos]
        ring
    refine ⟨R, θ₀ + φ, ?_⟩
    funext θ
    have hkey : Real.cos (θ - (θ₀ + φ))
        = Real.cos (θ - θ₀) * (B / R) + Real.sin (θ - θ₀) * (C / R) := by
      have h1 : θ - (θ₀ + φ) = (θ - θ₀) - φ := by ring
      rw [h1, Real.cos_sub, hφcos, hφsin]
    simp only [conicU]
    rw [hkey]
    field_simp [hRpos.ne']
    ring

/-- **Eccentricity form of the orbit (classical Kepler first law).** For a conic section
`u(θ) = A + B cos(θ - θ₀) + C sin(θ - θ₀)` with `A ≠ 0`, the orbit radius `r(θ) = 1/u(θ)`
has the eccentricity form

`r(θ) = p / (1 + e cos(θ - θ₁))`

with semi-latus rectum `p = 1/A`, eccentricity `e = √(B² + C²)/A`, and some phase angle
`θ₁`. By `binet_solution_is_conic`, every solution of the inverse-square Binet equation
has this form: the orbit is an ellipse (`e < 1`), parabola (`e = 1`) or hyperbola
(`e > 1`) with the focus at the origin.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 9 ("Central-Force Dynamics");
Goldstein, *Classical Mechanics*, §3.7. -/
theorem conic_eccentricity_form (A B C θ₀ : ℝ) (hA : A ≠ 0) :
    ∃ p e θ₁, ∀ θ, conicU A B C θ₀ θ ≠ 0 →
      1 / conicU A B C θ₀ θ = p / (1 + e * Real.cos (θ - θ₁)) := by
  obtain ⟨R, θ₁, hform⟩ := conicU_amplitude_phase A B C θ₀
  refine ⟨1 / A, R / A, θ₁, ?_⟩
  intro θ hne
  have h1 : conicU A B C θ₀ θ = A * (1 + (R / A) * Real.cos (θ - θ₁)) := by
    rw [hform]
    field_simp [hA]
  have h2 : 1 + (R / A) * Real.cos (θ - θ₁) ≠ 0 := by
    intro h2
    apply hne
    rw [h1, h2]
    ring
  rw [h1]
  field_simp

end EccentricityForm

end PhysicsLib.ClassicalMechanics