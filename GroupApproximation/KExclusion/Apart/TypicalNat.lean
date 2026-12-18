import GroupApproximation.KExclusion.Apart.NearlyShort
import GroupApproximation.KExclusion.Price.FlatEnd
import GroupApproximation.KExclusion.Price.Mean
import GroupApproximation.KExclusion.Price.Merge
import GroupApproximation.KExclusion.Price.Starts

set_option autoImplicit false

/-!
# The place where two families meet is typical, from few contacts alone

`typicalMeeting_of_fewContacts`: let `K` be a natural number and `0 < p < K`.  If two families have
few contacts (`FewContacts`), then the place where they meet first is typical (`TypicalMeeting`).
The other hypotheses of `HeightsArePrices.typicalMeeting` are theorems.
-/

namespace GroupApproximation.KExclusion.Price

/-- **If there are few contacts, then the place where two families meet is typical.** -/
theorem typicalMeeting_of_fewContacts (K : ℕ) {p : ℝ} (hp : 0 < p) (hpK : p < K)
    (hF : FewContacts K p) : TypicalMeeting K p := by
  have H : HeightsArePrices K p := heightsArePrices hp.le hpK.le
  have hM : FlatMoments K p := flatMoments K hp.le hpK.le
  exact H.typicalMeeting hp hpK hM (earlyMeeting K hp hpK hM) hF (H.typicalPrices ⟨hp, hpK⟩)

end GroupApproximation.KExclusion.Price
