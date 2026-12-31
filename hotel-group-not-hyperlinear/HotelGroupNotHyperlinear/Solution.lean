/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HotelGroupNotHyperlinear.Distance
public import HotelGroupNotHyperlinear.TenLetters
public import HotelGroupNotHyperlinear.End

/-!
# The proof of the main theorem

The group is `Ten.TenGroup 64`: ten letters and finitely many relations. In every good model of it
the matrix of the element `c` stays away from `-1` (`ManyRooms.away`), and `c ≠ 1` because it turns
the coin of the hotel. So the group is not hyperlinear, hence not sofic, and not MF.
-/

@[expose] public section

namespace HotelGroupNotHyperlinear

open Proof.Silent

/-- There is a finitely presented group that is not sofic, not hyperlinear and not MF. -/
theorem main_result : ∃ (G : Type) (_ : Group G),
    Group.IsFinitelyPresented G ∧ ¬ IsSofic G ∧ ¬ IsHyperlinear G ∧ ¬ IsMF G := by
  have A := (Ten.tenRooms 64).away
  have hc := Ten.tenRooms_c_ne_one 64
  have hH := not_isHyperlinear A hc
  exact ⟨Ten.TenGroup 64, inferInstance, Ten.tenGroup_finitely_presented 64,
    fun h => hH h.isHyperlinear, hH, not_isMF A.awayOp hc⟩

end HotelGroupNotHyperlinear
