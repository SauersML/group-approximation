import GroupApproximation.Growth.Frame.Statement
import GroupApproximation.Growth.Line.Box
import GroupApproximation.Growth.Line.Chain
import GroupApproximation.Growth.Line.Continuation
import GroupApproximation.Growth.Line.Process

/-!
# From boxes to the line

`boxesFollow`: for finitely many times up to a fixed one, the means in a large box are close to those
of every process on the line that grows by the same rule from the same start.  How large the box must
be depends on the sites and on the bounds, but not on the start, the slopes at the ends or the
functions.

The proof is an induction on the number of times.  Take the difference of the two means as a function
of the length of the last interval of time.  Each derivative puts one more generator before the last
function, in the box and on the line (`hasDerivWithinAt_chain`, `hasDerivWithinAt_mean`).  The powers of
the generators have a bound that does not depend on the box (`IsShort.gen_pow_le`), and in a large box
they agree (`exists_agree`).  At length zero the last two functions become one, so there every
derivative is small by induction, and `small_of_small_at_zero` does the rest.

That the generator on functions of finitely many heights determines an infinite particle system is
classical; see T. M. Liggett, *Interacting particle systems*, Springer 1985, chapter I.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Nat NNReal

namespace GroupApproximation.Growth

universe u

namespace Line

theorem boxes_follow (m : ℕ) {c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (t₀ : ℝ) (n : ℕ) :
    ∀ (S : Finset ℤ) (B ε : ℝ), 0 ≤ B → 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (a b : ℝ) (h₀ : Front) (l : List ((Front → ℝ) × ℝ)) (G : Front → ℝ) (Ω : Type u)
        (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → Front), GrowsFrom P m c k h₀ X →
        l.length = n → (∀ F ∈ G :: l.map Prod.fst, (∀ h, |F h| ≤ B) ∧ Sees S F) →
        (∀ g ∈ l, 0 ≤ g.2 ∧ g.2 ≤ t₀) →
        |chain (grow N m a b c k) l G h₀ - ∫ ω, lineChain X 0 l G ω ∂P| ≤ ε := by
  have hp : 0 ≤ 1 + c := by linarith
  induction n with
  | zero =>
    intro S B ε _ hε
    refine ⟨0, fun N _ a b h₀ l G Ω _ P X hX hl _ _ ↦ ?_⟩
    obtain _ | ⟨g, l⟩ := l
    · have := hX.prob
      have h1 : ∫ ω, lineChain X 0 [] G ω ∂P = G h₀ := by
        have h2 : (fun ω ↦ lineChain X 0 [] G ω) =ᵐ[P] fun _ ↦ G h₀ := by
          filter_upwards [hX.start] with ω hω
          change G (X (0 : ℝ).toNNReal ω) = G h₀
          rw [Real.toNNReal_zero, hω]
        rw [integral_congr_ae h2, integral_const, probReal_univ, one_smul]
      rw [h1]
      change |G h₀ - G h₀| ≤ ε
      rw [sub_self, abs_zero]
      exact hε.le
    · exact absurd hl (Nat.succ_ne_zero _)
  | succ n ih =>
    intro S B ε hB hε
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = clocksAt m * (2 * (1 + c + c + k)) * (S.card + (m + 3 : ℕ)) :=
      ⟨_, rfl⟩
    have hA0 : 0 ≤ A := by
      rw [hA]
      positivity
    obtain ⟨j₀, η, hη, small⟩ := small_of_small_at_zero (C := 2 * (B ^ (n + 1) * B)) (a := A)
      (by positivity) hA0 t₀ hε
    -- at length zero of the last interval every derivative is small, by induction
    have h1 : ∀ j : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (a b : ℝ) (h₀ : Front) (l : List ((Front → ℝ) × ℝ))
        (F G : Front → ℝ) (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → Front),
        GrowsFrom P m c k h₀ X → l.length = n →
        (∀ F' ∈ G :: F :: l.map Prod.fst, (∀ h, |F' h| ≤ B) ∧ Sees S F') →
        (∀ g ∈ l, 0 ≤ g.2 ∧ g.2 ≤ t₀) →
        |chain (grow N m a b c k) (l ++ [(F, 0)]) (((grow N m a b c k).gen ^ j) G) h₀ -
          ∫ ω, lineChain X 0 (l ++ [(F, 0)]) ((lineGen m (1 + c) c k)^[j] G) ω ∂P| ≤ η := by
      intro j
      obtain ⟨S', N₁, h2⟩ := exists_agree m hp hc hk S j
      obtain ⟨N₂, h3⟩ := ih (S ∪ S') (max B (B * (B * (A ^ j * (j ! : ℝ))))) η
        (hB.trans (le_max_left _ _)) hη
      refine ⟨max N₁ N₂, fun N hN a b h₀ l F G Ω _ P X hX hl hF ht ↦ ?_⟩
      obtain ⟨hG1, hG2⟩ := hF G List.mem_cons_self
      obtain ⟨hF1, hF2⟩ := hF F (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨h4, h5⟩ := h2 G hG2
      have h6 : ∀ h, |(lineGen m (1 + c) c k)^[j] G h| ≤ B * (A ^ j * (j ! : ℝ)) := by
        rw [hA]
        exact lineGen_pow_le m hp hc hk hG2 hG1 j
      have h7 : ∫ ω, lineChain X 0 (l ++ [(F, 0)]) ((lineGen m (1 + c) c k)^[j] G) ω ∂P =
          ∫ ω, lineChain X 0 l (fun h ↦ F h * (lineGen m (1 + c) c k)^[j] G h) ω ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ lineChain_append_zero X F _ ω l 0)
      rw [h5 N ((le_max_left _ _).trans hN) a b, chain_append_zero (Rings.tame_of_bounded h6), h7]
      refine h3 N ((le_max_right _ _).trans hN) a b h₀ l _ Ω _ P X hX hl (fun F' hF' ↦ ?_) ht
      rcases List.mem_cons.1 hF' with rfl | h8
      · refine ⟨fun h ↦ ?_, hF2.mul h4⟩
        change |F h * (lineGen m (1 + c) c k)^[j] G h| ≤ _
        rw [abs_mul]
        exact (mul_le_mul (hF1 h) (h6 h) (abs_nonneg _) hB).trans (le_max_right _ _)
      · obtain ⟨h9, h10⟩ := hF F' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h8))
        exact ⟨fun h ↦ (h9 h).trans (le_max_left _ _), h10.mono Finset.subset_union_left⟩
    choose N₁ hN₁ using h1
    refine ⟨(Finset.range j₀).sup N₁, fun N hN a b h₀ l G Ω _ P X hX hl hF ht ↦ ?_⟩
    -- the last interval
    have hne : l ≠ [] := fun e ↦ by simp [e] at hl
    obtain ⟨l', ⟨F, t⟩, rfl⟩ : ∃ l' g, l = l' ++ [g] :=
      ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hl' : l'.length = n := by simpa using hl
    have hF' : ∀ F' ∈ G :: F :: l'.map Prod.fst, (∀ h, |F' h| ≤ B) ∧ Sees S F' := by
      intro F' h2
      refine hF F' ?_
      rw [List.map_append, List.mem_cons, List.mem_append]
      rcases List.mem_cons.1 h2 with h3 | h3
      · exact Or.inl h3
      · rcases List.mem_cons.1 h3 with h4 | h4
        · exact Or.inr (Or.inr (by simp [h4]))
        · exact Or.inr (Or.inl h4)
    have htl : 0 ≤ t ∧ t ≤ t₀ := ht (F, t) (by simp)
    have ht' : ∀ g ∈ l', 0 ≤ g.2 ∧ g.2 ≤ t₀ := fun g hg ↦ ht g (List.mem_append_left _ hg)
    obtain ⟨hG1, hG2⟩ := hF' G List.mem_cons_self
    have hF1 := (hF' F (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hlb : ∀ g ∈ l', (∀ h, |g.1 h| ≤ B) ∧ 0 ≤ g.2 := fun g hg ↦
      ⟨(hF' g.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨g, hg, rfl⟩)))).1,
        (ht' g hg).1⟩
    have hR : (grow N m a b c k).Nonneg := boxRule_nonneg hp hc hk
    -- the bounds for the powers of the two generators
    have hb1 : ∀ j h, |((grow N m a b c k).gen ^ j) G h| ≤ B * (A ^ j * (j ! : ℝ)) := fun j h ↦ by
      rw [hA]
      exact (boxRule_short N m a b hp hc hk).gen_pow_le hG2 hG1 j h
    have hb2 : ∀ j h, |(lineGen m (1 + c) c k)^[j] G h| ≤ B * (A ^ j * (j ! : ℝ)) := fun j h ↦ by
      rw [hA]
      exact lineGen_pow_le m hp hc hk hG2 hG1 j h
    have hfew : ∀ j, FewSites ((lineGen m (1 + c) c k)^[j] G) := fun j ↦ by
      obtain ⟨S', _, h2⟩ := exists_agree m hp hc hk S j
      exact ⟨⟨_, hb2 j⟩, S', (h2 G hG2).1⟩
    -- what happens on the line before the last interval
    obtain ⟨L, σ, hσ, hL1, hL2, hL3⟩ := exists_list X F l' 0 le_rfl fun g hg ↦ (ht' g hg).1
    have hL4 : ∀ g ∈ L, FewSites g.1 ∧ (g.2 : ℝ) ≤ σ := fun g hg ↦ by
      obtain ⟨h2, h3⟩ := hL2 g hg
      obtain ⟨h4, h5⟩ := hF' g.1 (List.mem_cons_of_mem _ h2)
      exact ⟨⟨⟨B, h4⟩, S, h5⟩, h3⟩
    have hD : ∀ ω, |past X L ω| ≤ B ^ (n + 1) := fun ω ↦ by
      have h2 := abs_past_le (X := X) hB L
        (fun g hg ↦ (hF' g.1 (List.mem_cons_of_mem _ (hL2 g hg).1)).1) ω
      rwa [hL1, hl'] at h2
    have hmean : ∀ j s, ∫ ω, lineChain X 0 (l' ++ [(F, s)]) ((lineGen m (1 + c) c k)^[j] G) ω ∂P =
        mean P X L ((lineGen m (1 + c) c k)^[j] G) (σ + s) := fun j s ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ hL3 s _ ω)
    -- the difference of the two means and its derivatives
    obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ → ℝ, ∀ j s, u j s =
        chain (grow N m a b c k) (l' ++ [(F, s)]) (((grow N m a b c k).gen ^ j) G) h₀ -
          mean P X L ((lineGen m (1 + c) c k)^[j] G) (σ + s) := ⟨_, fun _ _ ↦ rfl⟩
    have hderiv : ∀ j < j₀, ∀ s, 0 ≤ s → HasDerivWithinAt (u j) (u (j + 1) s) (Ici 0) s := by
      intro j _ s hs
      rw [funext (hu j), hu, pow_succ', Module.End.mul_apply, Function.iterate_succ_apply']
      exact (hasDerivWithinAt_chain hR hlb hB hF1 (hb1 j) h₀ hs).sub
        (hasDerivWithinAt_mean hX hσ hD hL4 (fun i ↦ by
          rw [← Function.iterate_add_apply]
          exact hfew (i + j)) hs)
    have hbound : ∀ j ≤ j₀, ∀ s, 0 ≤ s →
        |u j s| ≤ 2 * (B ^ (n + 1) * B) * (A ^ j * (j ! : ℝ)) := by
      intro j _ s hs
      have h2 : ∀ g ∈ l' ++ [(F, s)], (∀ h, |g.1 h| ≤ B) ∧ 0 ≤ g.2 := by
        intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · exact hlb g hg
        · rw [List.mem_singleton.1 hg]
          exact ⟨hF1, hs⟩
      have h3 := abs_chain_le hR _ h2 (hb1 j) h₀
      have h4 : (l' ++ [(F, s)]).length = n + 1 := by simp [hl']
      rw [h4] at h3
      have h5 := abs_mean_le hX hD (hb2 j) (σ + s)
      rw [hu]
      calc _ ≤ _ := Rings.abs_sub_le_add _ _
        _ ≤ B ^ (n + 1) * (B * (A ^ j * (j ! : ℝ))) + B ^ (n + 1) * (B * (A ^ j * (j ! : ℝ))) :=
          add_le_add h3 h5
        _ = 2 * (B ^ (n + 1) * B) * (A ^ j * (j ! : ℝ)) := by ring
    have hzero : ∀ j < j₀, |u j 0| ≤ η := by
      intro j hj
      rw [hu, ← hmean j 0]
      exact hN₁ j N ((Finset.le_sup (Finset.mem_range.2 hj)).trans hN) a b h₀ l' F G Ω _ P X hX hl'
        hF' ht'
    have h2 := small u hderiv hbound hzero t htl.1 htl.2
    rw [hu, ← hmean 0 t, pow_zero] at h2
    exact h2

end Line

/-- **From boxes to the line.** -/
theorem boxesFollow : BoxesFollow.{u} := by
  intro m c k ε t₀ n A hc hk hε
  exact Line.boxes_follow m hc hk t₀ n A 1 ε zero_le_one hε

end GroupApproximation.Growth
