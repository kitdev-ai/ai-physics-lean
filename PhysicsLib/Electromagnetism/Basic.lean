import Mathlib
import Physlib.Electromagnetism.Dynamics.Basic

/-!
# Electromagnetism in vacuum: SI-unit setup

This file collects the SI-unit constants used throughout `PhysicsLib.Electromagnetism`,
built on Physlib's `FreeSpace` structure (free-space permittivity `ε₀`, permeability `μ₀`,
and the derived speed of light `c`).

Main references:
* D. J. Griffiths, *Introduction to Electrodynamics*, 4th edn., Cambridge University
  Press, 2013, Ch. 2 (electrostatics), Ch. 7–9 (magnetostatics and electromagnetic waves).
* J. D. Jackson, *Classical Electrodynamics*, 3rd edn., Wiley, 1998, Ch. 5–6.
-/

namespace PhysicsLib

open Electromagnetism

/-- Coulomb's constant `k_e = 1 / (4 π ε₀)`, which relates the electric field of a point
charge `q` to `q / (4 π ε₀ r²)` in SI units (Griffiths, *Introduction to Electrodynamics*,
§2.2). -/
noncomputable def coulombConstant (𝓕 : FreeSpace) : ℝ := 1 / (4 * Real.pi * 𝓕.ε₀)

/-- Coulomb's constant is positive, since `ε₀ > 0`. -/
lemma coulombConstant_pos (𝓕 : FreeSpace) : 0 < coulombConstant 𝓕 := by
  unfold coulombConstant
  apply one_div_pos.mpr
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) 𝓕.ε₀_pos

/-- Coulomb's constant is nonzero. -/
lemma coulombConstant_ne_zero (𝓕 : FreeSpace) : coulombConstant 𝓕 ≠ 0 :=
  ne_of_gt (coulombConstant_pos 𝓕)

end PhysicsLib