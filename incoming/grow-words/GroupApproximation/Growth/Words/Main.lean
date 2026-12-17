import GroupApproximation.Growth.Words.Chains
import GroupApproximation.Growth.Words.Connection
import GroupApproximation.Growth.Words.Separation
import GroupApproximation.Growth.Words.Count

/-!
# The statements on words of flips hold

Proofs of the statements in `Statement.lean`: connection, chains, paths at distance at most two,
oscillation, numbers of paths and flips, separation. The mathematics is elementary; it is the combinatorial part of
the comparison of two flips with the same surroundings in a height process with reversible moves.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Words

variable (V : Type*) [AddCommGroupWithOne V] [DecidableEq V]

theorem connectionStatement : ConnectionStatement V :=
  fun _ _ _ _ _ _ _ _ hV ha ha' hy hy' hf hf' ho => connection hV ha ha' hy hy' hf hf' ho

theorem chainStatement : ChainStatement V :=
  fun _ _ _ hh hg hle hpar hB => exists_flipChain hh hg hle hpar hB

theorem energyStatement : EnergyStatement V := by
  intro E _ G B C h g hh hg hle hle2 hpar hB hC
  exact norm_sub_sq_le G hh hg hle hle2 hpar hB hC

theorem oscStatement : OscStatement V := by
  intro E _ G W o F h g hF hh hg hpar hho hgo
  exact norm_sub_le_sum_flips G hF hh hg hpar hho hgo

theorem countStatement : CountStatement V :=
  fun _ _ o hV => ⟨pathClass_finite hV o, pathClass_ncard_le hV o, flips_finite hV o,
    flips_ncard_le hV o⟩

theorem separationStatement : SeparationStatement V :=
  fun _ _ _ _ _ _ _ hV hh hg ha hle hpar hne h0 h1 hy hf =>
    separation hV hh hg ha hle hpar hne h0 h1 hy hf

end GroupApproximation.Growth.Words
