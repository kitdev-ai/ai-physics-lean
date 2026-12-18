import Mathlib

/-!
# Rigid-body basics: moment of inertia and the parallel-axis theorem

This file develops, for a discrete system of point masses `m i` at positions `p i` in a real
inner product space `E`, the two basic rigid-body quantities: the moment of inertia about a
point, `I(a) = ∑ i, m i ‖p i - a‖²` (for a lamina rotating about axes perpendicular to its
plane this is the usual moment of inertia about the axis through `a`), and the total mass
`M = ∑ i, m i` with center of mass `c = M⁻¹ • ∑ i, m i • p i`.

The headline result is the **parallel-axis (Huygens–Steiner) theorem**
`I(a) = I(c) + M ‖a - c‖²`: the moment of inertia about any point equals the moment of
inertia about the center of mass plus the point-mass term for the total mass at distance
`‖a - c‖`. A corollary: the moment of inertia is minimal at the center of mass.

This is the discrete point-mass ("basics") treatment; the continuous-body version via the
inertia tensor is developed in Physlib (`Physlib.ClassicalMechanics.RigidBody`, with
`inertiaTensorAbout_eq_centerOfMass_add_pointMass` there).

Source: David Morin, *Introduction to Classical Mechanics*, Chapter 12: "Perfect Shapes and
Rotational Dynamics" (parallel-axis theorem).
-/

namespace PhysicsLib.ClassicalMechanics

open scoped InnerProductSpace

/-- **Total mass** of a discrete system of point masses: `M = ∑ i, m i`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 12. -/
noncomputable def totalMass {ι : Type*} [Fintype ι] (m : ι → ℝ) : ℝ := ∑ i, m i

theorem totalMass_nonneg {ι : Type*} [Fintype ι] {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) :
    0 ≤ totalMass m :=
  Finset.sum_nonneg (fun i _ => hm i)

variable {E : Type*} [NormedAddCommGroup E]

/-- **Moment of inertia** of a discrete system of point masses: masses `m i` at positions
`p i` in `E`, about the point `a`:
`I(a) = ∑ i, m i ‖p i - a‖²`. For a lamina in a plane rotating about axes perpendicular to
the plane, this is the moment of inertia about the axis through `a`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 12. -/
noncomputable def momentOfInertia {ι : Type*} [Fintype ι] (m : ι → ℝ) (p : ι → E) (a : E) : ℝ :=
  ∑ i, m i * ‖p i - a‖ ^ 2

/-- The moment of inertia of a system with non-negative masses is non-negative.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 12. -/
theorem momentOfInertia_nonneg {ι : Type*} [Fintype ι] {m : ι → ℝ} {p : ι → E}
    (hm : ∀ i, 0 ≤ m i) (a : E) : 0 ≤ momentOfInertia m p a := by
  simp only [momentOfInertia]
  refine Finset.sum_nonneg (fun i _ => ?_)
  exact mul_nonneg (hm i) (sq_nonneg _)

variable [InnerProductSpace ℝ E]

/-- **Center of mass** of a discrete system of point masses:
`c = M⁻¹ • ∑ i, m i • p i` with total mass `M`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 12. -/
noncomputable def centerOfMass {ι : Type*} [Fintype ι] (m : ι → ℝ) (p : ι → E) : E :=
  (totalMass m)⁻¹ • ∑ i, m i • p i

section Basic

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {p : ι → E}

/-- **Mass-weighted displacements from the center of mass cancel**:
`∑ i, m i • (p i - c) = 0` when the total mass is nonzero. This is the defining property
of the center of mass and the engine of the parallel-axis theorem.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 12. -/
theorem sum_mass_smul_sub_centerOfMass (hM : totalMass m ≠ 0) :
    ∑ i, m i • (p i - centerOfMass m p) = 0 := by
  calc ∑ i, m i • (p i - centerOfMass m p)
      = ∑ i, (m i • p i - m i • centerOfMass m p) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact smul_sub _ _ _
    _ = (∑ i, m i • p i) - ∑ i, m i • centerOfMass m p := by
        rw [Finset.sum_sub_distrib]
    _ = (∑ i, m i • p i) - totalMass m • centerOfMass m p := by
        rw [totalMass, ← Finset.sum_smul]
    _ = 0 := by
        have h1 : totalMass m • centerOfMass m p = ∑ i, m i • p i := by
          rw [centerOfMass, smul_smul]
          simp [hM]
        rw [h1, sub_self]

end Basic

section ParallelAxis

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {p : ι → E}

/-- **Parallel-axis (Huygens–Steiner) theorem.** For a discrete system of point masses with
nonzero total mass, the moment of inertia about any point `a` equals the moment of inertia
about the center of mass `c` plus `M ‖a - c‖²`, the point-mass term for the total mass at
the distance between the two points:
`I(a) = I(c) + M ‖a - c‖²`. Source: Morin, *Introduction to Classical Mechanics*,
Ch. 12 ("Perfect Shapes and Rotational Dynamics"). -/
theorem parallel_axis_theorem (hM : totalMass m ≠ 0) (a : E) :
    momentOfInertia m p a
      = momentOfInertia m p (centerOfMass m p) + totalMass m * ‖a - centerOfMass m p‖ ^ 2 := by
  have hkey : ∀ i, ‖p i - a‖ ^ 2
      = ‖p i - centerOfMass m p‖ ^ 2
        - 2 * ⟪p i - centerOfMass m p, a - centerOfMass m p⟫_ℝ
        + ‖a - centerOfMass m p‖ ^ 2 := by
    intro i
    have h : p i - a = (p i - centerOfMass m p) - (a - centerOfMass m p) := by abel
    rw [h, norm_sub_sq_real]
  calc momentOfInertia m p a
      = ∑ i, m i * (‖p i - centerOfMass m p‖ ^ 2
          - 2 * ⟪p i - centerOfMass m p, a - centerOfMass m p⟫_ℝ
          + ‖a - centerOfMass m p‖ ^ 2) := by
        simp only [momentOfInertia]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hkey i]
    _ = (∑ i, m i * ‖p i - centerOfMass m p‖ ^ 2
          + ∑ i, m i * ‖a - centerOfMass m p‖ ^ 2)
        - ∑ i, 2 * (m i * ⟪p i - centerOfMass m p, a - centerOfMass m p⟫_ℝ) := by
        have hexpand : ∑ i, m i * (‖p i - centerOfMass m p‖ ^ 2
            - 2 * ⟪p i - centerOfMass m p, a - centerOfMass m p⟫_ℝ
            + ‖a - centerOfMass m p‖ ^ 2)
            = ∑ i, (m i * ‖p i - centerOfMass m p‖ ^ 2
              + m i * ‖a - centerOfMass m p‖ ^ 2
              - 2 * (m i * ⟪p i - centerOfMass m p, a - centerOfMass m p⟫_ℝ)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
        rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = (momentOfInertia m p (centerOfMass m p)
          + totalMass m * ‖a - centerOfMass m p‖ ^ 2)
        - 2 * ⟪∑ i, m i • (p i - centerOfMass m p), a - centerOfMass m p⟫_ℝ := by
        have h1 : ∑ i, m i * ‖p i - centerOfMass m p‖ ^ 2
            = momentOfInertia m p (centerOfMass m p) := rfl
        have h2 : ∑ i, m i * ‖a - centerOfMass m p‖ ^ 2
            = totalMass m * ‖a - centerOfMass m p‖ ^ 2 := by
          rw [totalMass, ← Finset.sum_mul]
        have h3 : ∑ i, 2 * (m i * ⟪p i - centerOfMass m p, a - centerOfMass m p⟫_ℝ)
            = 2 * ⟪∑ i, m i • (p i - centerOfMass m p), a - centerOfMass m p⟫_ℝ := by
          calc ∑ i, 2 * (m i * ⟪p i - centerOfMass m p, a - centerOfMass m p⟫_ℝ)
              = ∑ i, 2 * ⟪m i • (p i - centerOfMass m p), a - centerOfMass m p⟫_ℝ := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [← real_inner_smul_left]
            _ = 2 * ∑ i, ⟪m i • (p i - centerOfMass m p), a - centerOfMass m p⟫_ℝ := by
                rw [← Finset.mul_sum]
            _ = 2 * ⟪∑ i, m i • (p i - centerOfMass m p), a - centerOfMass m p⟫_ℝ := by
                rw [← sum_inner]
        rw [h1, h2, h3]
    _ = momentOfInertia m p (centerOfMass m p) + totalMass m * ‖a - centerOfMass m p‖ ^ 2 := by
        rw [sum_mass_smul_sub_centerOfMass hM]
        simp

/-- **The moment of inertia is minimal at the center of mass.** For non-negative masses and
nonzero total mass, `I(c) ≤ I(a)` for every point `a` (a corollary of the parallel-axis
theorem, since `M ‖a - c‖² ≥ 0`). Source: Morin, *Introduction to Classical Mechanics*,
Ch. 12. -/
theorem momentOfInertia_centerOfMass_min (hM : totalMass m ≠ 0) (hm : ∀ i, 0 ≤ m i) (a : E) :
    momentOfInertia m p (centerOfMass m p) ≤ momentOfInertia m p a := by
  rw [parallel_axis_theorem hM a]
  have hM' : 0 ≤ totalMass m := totalMass_nonneg hm
  have hsq : 0 ≤ ‖a - centerOfMass m p‖ ^ 2 := sq_nonneg _
  linarith [mul_nonneg hM' hsq]

end ParallelAxis

section PerpendicularAxis

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {p : ι → EuclideanSpace ℝ (Fin 3)}

/-- **Moment of inertia about the origin in coordinates.** For point masses in
`EuclideanSpace ℝ (Fin 3)`, `I(0) = ∑ i, m i (x i² + y i² + z i²)` (the squared distance
`‖p i‖²` in coordinates). Auxiliary for the perpendicular-axis theorem.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 12. -/
theorem momentOfInertia_origin_eq_sum_sq :
    momentOfInertia m p 0 = ∑ i, m i * (p i 0 ^ 2 + p i 1 ^ 2 + p i 2 ^ 2) := by
  simp only [momentOfInertia]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- **Parallel-axis theorem for two parallel reference points.** The moments of inertia
about any two points `a`, `b` differ by the point-mass term for the total mass between
them and the center of mass:

`I(a) = I(b) + M (‖a - c‖² - ‖b - c‖²)`.

This is the general two-point form of the parallel-axis (Huygens–Steiner) theorem,
obtained by subtracting `parallel_axis_theorem` at `b` from that at `a`.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 12. -/
theorem parallel_axis_two_points (hM : totalMass m ≠ 0) (a b : EuclideanSpace ℝ (Fin 3)) :
    momentOfInertia m p a
      = momentOfInertia m p b
        + totalMass m * (‖a - centerOfMass m p‖ ^ 2 - ‖b - centerOfMass m p‖ ^ 2) := by
  rw [parallel_axis_theorem hM a, parallel_axis_theorem hM b]
  ring

/-- **Perpendicular-axis theorem for a finite planar point-mass system.** For point masses
in the xy-plane of `ℝ³` (`p i 2 = 0`), the moment of inertia about the z-axis (which for
a planar system equals the moment about the origin, `I(0)`) is the sum of the moments of
inertia about the two in-plane coordinate axes:

`I_z = I_x + I_y`,  with `I_z = I(0) = ∑ i, m i (x i² + y i²)`,
`I_x = ∑ i, m i (y i² + z i²)`, `I_y = ∑ i, m i (x i² + z i²)`.

Source: Morin, *Introduction to Classical Mechanics*, Ch. 12; Goldstein, *Classical
Mechanics*, §1.2. -/
theorem perpendicular_axis_theorem (hplane : ∀ i, p i 2 = 0) :
    momentOfInertia m p 0
      = ∑ i, m i * (p i 1 ^ 2 + p i 2 ^ 2) + ∑ i, m i * (p i 0 ^ 2 + p i 2 ^ 2) := by
  rw [momentOfInertia_origin_eq_sum_sq]
  have hsum : ∑ i, m i * (p i 0 ^ 2 + p i 1 ^ 2 + p i 2 ^ 2)
      = ∑ i, (m i * (p i 1 ^ 2 + p i 2 ^ 2) + m i * (p i 0 ^ 2 + p i 2 ^ 2)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hplane i]
    ring
  rw [hsum, Finset.sum_add_distrib]

end PerpendicularAxis

section RotationFixedAxis

variable {ι : Type*} [Fintype ι]

/-- **Rotational kinetic energy `½Iω²`.** Point masses `m i` at perpendicular distances
`d i` from a fixed rotation axis, rotating rigidly with angular velocity `ω`, move with
tangential speed `ω · d i`; the total kinetic energy is

`T = Σ i, (m i / 2) (ω d i)² = (Σ i, m i d i²) ω² / 2 = ½ I ω²`,

with `I = Σ i, m i d i²` the moment of inertia about the axis.
Source: Morin, *Introduction to Classical Mechanics*, Ch. 11 ("Rotational Dynamics");
Goldstein, *Classical Mechanics*, §1.2. -/
theorem rotational_kinetic_energy (m d : ι → ℝ) (ω : ℝ) :
    ∑ i, m i / 2 * (ω * d i) ^ 2 = (∑ i, m i * d i ^ 2) * ω ^ 2 / 2 := by
  calc ∑ i, m i / 2 * (ω * d i) ^ 2
      = ∑ i, (m i * d i ^ 2) * (ω ^ 2 / 2) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
    _ = (∑ i, m i * d i ^ 2) * (ω ^ 2 / 2) := by rw [Finset.sum_mul]
    _ = (∑ i, m i * d i ^ 2) * ω ^ 2 / 2 := by ring

/-- **`L = Iω` for point masses rotating about a fixed axis.** The angular momentum of a
point mass `m i` at perpendicular distance `d i` from the rotation axis, moving with
tangential speed `ω d i`, about the axis is `m i d i (ω d i) = m i d i² ω` (impact
parameter times tangential momentum); the total angular momentum about the axis is

`L = Σ i, m i d i (ω d i) = (Σ i, m i d i²) ω = I ω`.

Source: Morin, *Introduction to Classical Mechanics*, Ch. 11; Goldstein, *Classical
Mechanics*, §1.2. -/
theorem rotational_angular_momentum (m d : ι → ℝ) (ω : ℝ) :
    ∑ i, m i * d i * (ω * d i) = (∑ i, m i * d i ^ 2) * ω := by
  calc ∑ i, m i * d i * (ω * d i)
      = ∑ i, (m i * d i ^ 2) * ω := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
    _ = (∑ i, m i * d i ^ 2) * ω := by rw [Finset.sum_mul]

/-- **Rotational kinetic energy of planar point masses about the z-axis.** For point masses
in the xy-plane of `ℝ³` rotating rigidly about the z-axis with angular velocity `ω`, the
tangential speed of mass `i` is `ω √(xᵢ² + yᵢ²)` and

`T = ½ I ω²`,  with `I = momentOfInertia m p 0` the moment of inertia about the z-axis
(equal to the moment about the origin for a planar system).
Source: Morin, *Introduction to Classical Mechanics*, Ch. 11; Goldstein, *Classical
Mechanics*, §1.2. -/
theorem rotational_kinetic_energy_point_masses {m : ι → ℝ}
    {p : ι → EuclideanSpace ℝ (Fin 3)} (hplane : ∀ i, p i 2 = 0) (ω : ℝ) :
    ∑ i, m i / 2 * (ω * Real.sqrt (p i 0 ^ 2 + p i 1 ^ 2)) ^ 2
      = momentOfInertia m p 0 * ω ^ 2 / 2 := by
  have h1 : ∑ i, m i / 2 * (ω * Real.sqrt (p i 0 ^ 2 + p i 1 ^ 2)) ^ 2
      = ∑ i, m i * (p i 0 ^ 2 + p i 1 ^ 2) * ω ^ 2 / 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [h1]
  have h2 : ∑ i, m i * (p i 0 ^ 2 + p i 1 ^ 2) * ω ^ 2 / 2
      = (∑ i, m i * (p i 0 ^ 2 + p i 1 ^ 2)) * ω ^ 2 / 2 := by
    have hsum : ∑ i, m i * (p i 0 ^ 2 + p i 1 ^ 2) * ω ^ 2 / 2
        = ∑ i, (m i * (p i 0 ^ 2 + p i 1 ^ 2)) * (ω ^ 2 / 2) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [hsum, ← Finset.sum_mul]
    ring
  rw [h2]
  have h3 : ∑ i, m i * (p i 0 ^ 2 + p i 1 ^ 2) = momentOfInertia m p 0 := by
    rw [momentOfInertia_origin_eq_sum_sq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hplane i]
    ring
  rw [h3]

end RotationFixedAxis

end PhysicsLib.ClassicalMechanics