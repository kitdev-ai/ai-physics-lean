import Mathlib

/-!
# The Lorentz force does no work

The Lorentz force on a charge `q` moving with velocity `v` through electric and magnetic
fields `E`, `B` is
`F = q (E + v × B)`
(Griffiths, *Introduction to Electrodynamics*, 4th edn.; Jackson, *Classical
Electrodynamics*, 3rd edn.). The magnetic part is always
perpendicular to the velocity, `(v × B) · v = 0`, so the rate at which the field does
work on the charge is
`F · v = q (E · v)`:
only the electric field changes the particle's energy.

Vectors are Cartesian components `Fin 3 → ℝ`; `crossProduct` and `⬝ᵥ` (`dotProduct`)
are Mathlib's.

Main references:
* D. J. Griffiths, *Introduction to Electrodynamics*, 4th edn., Cambridge University
  Press, 2013 (Lorentz force; magnetic force does no work).
* J. D. Jackson, *Classical Electrodynamics*, 3rd edn., Wiley, 1998 (Lorentz force and
  equation of motion).
-/

namespace PhysicsLib

/-- The Lorentz force on a charge `q` with velocity `v` in electric field `E` and
magnetic field `B`: `F = q (E + v × B)` (Griffiths, *Introduction to Electrodynamics*,
Lorentz force; Jackson, *Classical Electrodynamics*). -/
noncomputable def lorentzForce (q : ℝ) (E v B : Fin 3 → ℝ) : Fin 3 → ℝ :=
  q • (E + crossProduct v B)

/-- **The magnetic force is perpendicular to the velocity**: `(v × B) · v = 0`
(Mathlib's `dot_self_cross`, after commuting the dot product). -/
theorem magnetic_force_perp_velocity (v B : Fin 3 → ℝ) :
    (crossProduct v B) ⬝ᵥ v = 0 := by
  rw [dotProduct_comm, dot_self_cross]

/-- **The Lorentz force does no work through its magnetic part**: the power delivered
to a charge by the Lorentz force is `F · v = q (E · v)`; the magnetic term drops out
because `(v × B) · v = 0`. -/
theorem lorentzForce_dot_velocity (q : ℝ) (E v B : Fin 3 → ℝ) :
    (lorentzForce q E v B) ⬝ᵥ v = q * (E ⬝ᵥ v) := by
  simp only [lorentzForce]
  rw [dotProduct_comm, dotProduct_smul, dotProduct_add, dot_self_cross]
  simp only [add_zero, smul_eq_mul, dotProduct_comm]

end PhysicsLib