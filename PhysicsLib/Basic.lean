import Mathlib

/-! # PhysicsLib: shared basics -/

namespace PhysicsLib

/-- Kinetic energy `m v² / 2` of a point mass. -/
noncomputable def kineticEnergy (m v : ℝ) : ℝ := m * v ^ 2 / 2

theorem kineticEnergy_nonneg {m : ℝ} (hm : 0 ≤ m) (v : ℝ) : 0 ≤ kineticEnergy m v := by
  unfold kineticEnergy; positivity

end PhysicsLib
