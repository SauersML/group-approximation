import Mathlib
import GroupApproximation.LochNess.Circles

/-!
# Temporary copy

Parts of `Surface.lean`, copied so that the files in `HalfPlane/` can be checked before the
originals are ready. This copy goes away when they land.
-/

namespace GroupApproximation.LochNess

/-- The points `(z, w)` with `w ^ 2 = sin (π z)`. -/
abbrev Surface : Type := {q : ℂ × ℂ // q.2 ^ 2 = Complex.sin (Real.pi * q.1)}

/-- The coordinate `z` on the surface. -/
def zCoord (q : Surface) : ℂ := q.1.1

/-- The coordinate `w` on the surface. -/
def wCoord (q : Surface) : ℂ := q.1.2

theorem wCoord_sq (q : Surface) : wCoord q ^ 2 = Complex.sin (Real.pi * zCoord q) := q.2

theorem continuous_zCoord : Continuous zCoord := continuous_fst.comp continuous_subtype_val

theorem continuous_wCoord : Continuous wCoord := continuous_snd.comp continuous_subtype_val

/-- The point `(0, 0)`. -/
def basePoint : Surface := ⟨(0, 0), by simp⟩

end GroupApproximation.LochNess
