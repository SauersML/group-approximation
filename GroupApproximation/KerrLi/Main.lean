import GroupApproximation.KerrLi.Ascending
import GroupApproximation.KerrLi.EqualOrders
import GroupApproximation.KerrLi.Fibonacci
import GroupApproximation.KerrLi.FreeModels
import GroupApproximation.KerrLi.KazhdanCentralizer
import GroupApproximation.Kazhdan.KazhdanFiniteGeneration

/-!
# Sofic groups without an ergodic commutant

D. Kerr, H. Li, *Combinatorial independence and sofic entropy*, arXiv:1208.2464v2,
Question 5.14, and B. Hayes, S. Kunnawalkam Elayavalli, arXiv:2306.04713v2, Conjecture 1. The
answer to both is no, for every free ultrafilter. The definitions are in `Defs.lean`.

The proof rests on the ideas of V. Alekseev and A. Thom, *Centralizers of sofic approximations of
Kazhdan groups*, arXiv:2608.05362v1 (August 2026), Theorems 3.1 and A, which are about groups with
property (T). `central_of_ergodicCentralizer` uses the same ideas for a group that only contains
such a group; its conclusion is about commuting elements, not that the group is LEF. What is needed
from their paper is proved in `KazhdanCentralizer.lean` and `FreeModels.lean`, after the work of Kun
and of Kun and Thom; nothing is assumed. Alekseev and Thom also draw a consequence of Conjecture 1
for groups with property (T), and note that it does not contradict the conjecture.

There is a shorter way from print, which is not used here: a sofic group of Y. Jeong, *On the
Ergodic Connes Embedding Problem*, arXiv:2611.41739v1 (30 November 2026), Section 5, together with
Theorem 3.1 of Alekseev and Thom, gives the negative answer in about ten lines. This was seen only
after the proof in this folder was written.
-/

open Filter GroupApproximation
open scoped Topology

namespace KerrLi

variable {𝔉 : Ultrafilter ℕ} {d : ℕ → ℕ+}

/-- A smaller set has a larger centralizer, so ergodicity passes to it. -/
theorem ErgodicCentralizer.mono {H H' : Set (UniversalSofic 𝔉 d)}
    (h : ErgodicCentralizer 𝔉 d H) (hle : H' ⊆ H) : ErgodicCentralizer 𝔉 d H' := by
  obtain ⟨μ, hμ, hZ⟩ := h
  exact ⟨μ, hμ, fun Z hZm hinv ↦
    hZ Z hZm fun τ hτ ↦ hinv τ (Subgroup.centralizer_le hle hτ)⟩

/-- The Loeb measure exists and is unique. -/
theorem existsUnique_isLoebMeasure (𝔉 : Ultrafilter ℕ) (h𝔉 : (𝔉 : Filter ℕ) ≤ cofinite)
    (d : ℕ → ℕ+) : ∃! μ : MeasureTheory.Measure (Space 𝔉 d), IsLoebMeasure 𝔉 d μ :=
  existsUnique_loeb h𝔉 d

/-- **The relative theorem.** Let `B` be an infinite countable group with property (T) in `G`,
and let `t` conjugate `B` into itself. If some embedding of `G` in the metric ultraproduct has an
ergodic centralizer, then an element of `B` that commutes with `t B t⁻¹` is central in `B`. -/
theorem central_of_ergodicCentralizer {B G : Type} [Group B] [Countable B] [Infinite B]
    [Group G] [Countable G] (hT : HasKazhdanPropertyT.{0, 0} B) (φ : B →* B) (ι : B →* G)
    (hι : Function.Injective ι) (t : G) (ht : ∀ b, t * ι b * t⁻¹ = ι (φ b))
    (π : G →* UniversalSofic 𝔉 d) (hπ : Function.Injective π)
    (herg : ErgodicCentralizer 𝔉 d (Set.range π)) (b : B) (hb : ∀ c, Commute b (φ c)) (c : B) :
    Commute b c := by
  classical
  have : Infinite G := Infinite.of_injective ι hι
  obtain ⟨S, hone, hsymm, hgen⟩ :=
    KazhdanFiniteGeneration.exists_symmetric_generating_finset B hT
  obtain ⟨A, ρ, hρ0, hρ, hue⟩ := exists_sequence_of_ergodic hπ herg (S.image ι)
  have hue' : UniformlyErgodic (A.comap ι hι) S ρ := by
    intro δ hδ
    obtain ⟨η, hη, h⟩ := hue δ hδ
    refine ⟨η, hη, h.mono fun n hn Y h1 h2 ↦ ?_⟩
    obtain ⟨v, hv1, hv2⟩ := hn Y h1 h2
    exact ⟨v, fun s hs ↦ hv1 (ι s) (Finset.mem_image_of_mem ι hs), hv2⟩
  obtain ⟨C⟩ := nonempty_centralizerModel hT (A.comap ι hι) S hone hsymm hgen ρ hρ0 hρ
  have ht' : ∀ b : B, Vanishing fun n ↦ hammingDistance (A.model n)
      (A.map n t * A.map n (ι b)) (A.map n (ι (φ b)) * A.map n t) := by
    intro b ε hε
    have hrel : t * ι b = ι (φ b) * t := by rw [← ht b, inv_mul_cancel_right]
    obtain ⟨N₁, hN₁⟩ := A.asymptoticallyMultiplicative t (ι b) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := A.asymptoticallyMultiplicative (ι (φ b)) t (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [abs_of_nonneg (hammingDistance_nonnegative _ _ _)]
    have h1 := hN₁ n ((le_max_left _ _).trans hn)
    have h2 := hN₂ n ((le_max_right _ _).trans hn)
    rw [hrel, hammingDistance_comm] at h1
    have h3 := hammingDistance_triangle (A.model n) (A.map n t * A.map n (ι b))
      (A.map n (ι (φ b) * t)) (A.map n (ι (φ b)) * A.map n t)
    refine lt_of_le_of_lt h3 ?_
    linarith
  obtain ⟨M⟩ := exists_freeModel φ (A.comap ι hι) (fun n ↦ A.map n t) ht' S ρ hρ0 hue' C
  exact central_of_freeModel hT φ M b hb c

/-- There is a finitely generated sofic group `G` such that for every group `L` that contains
`G`, every free ultrafilter and all degrees `d_i`, no embedding of `L` into the metric
ultraproduct of the groups `Sym(d_i)` has an ergodic centralizer. -/
theorem exists_sofic_without_ergodicCentralizer :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsSofic G ∧
      ∀ (L : Type) (_ : Group L) (j : G →* L), Function.Injective j →
      ∀ 𝔉 : Ultrafilter ℕ, (𝔉 : Filter ℕ) ≤ cofinite →
      ∀ (d : ℕ → ℕ+) (π : L →* UniversalSofic 𝔉 d), Function.Injective π →
        ¬ ErgodicCentralizer 𝔉 d (Set.range π) := by
  obtain ⟨B, _, φ, hφ, _, _, hT, hLEF, g, c, hg, hgc⟩ := exists_example
  obtain ⟨G, _, ι, t, hι, ht, hfg, hsof⟩ :=
    exists_ascending (KazhdanFiniteGeneration.fg_of_hasKazhdanPropertyT B hT) hLEF φ hφ
  have : Countable G := countable_of_fg hfg
  refine ⟨G, inferInstance, hfg, isSofic_of_library hsof,
    fun L _ j hj 𝔉 _ d π hπ herg ↦ hgc ?_⟩
  refine central_of_ergodicCentralizer hT φ ι hι t ht (π.comp j) (hπ.comp hj)
    (herg.mono ?_) g hg c
  rintro _ ⟨x, rfl⟩
  exact ⟨j x, rfl⟩

/-- A sequence as in the definition of Kerr and Li gives an embedding in the metric
ultraproduct. -/
theorem exists_hom_of_isSoficSequence {G : Type} [Group G] (h𝔉 : (𝔉 : Filter ℕ) ≤ cofinite)
    {σ : ∀ i, G → Equiv.Perm (Fin (d i))} (hσ : IsSoficSequence d σ) :
    ∃ π : G →* UniversalSofic 𝔉 d, Function.Injective π ∧
      ∀ g, π g = QuotientGroup.mk fun i ↦ σ i g := by
  have hle : (𝔉 : Filter ℕ) ≤ atTop := by rwa [← Nat.cofinite_eq_atTop]
  have hmul : ∀ g h : G, (QuotientGroup.mk fun i ↦ σ i (g * h) : UniversalSofic 𝔉 d) =
      QuotientGroup.mk (fun i ↦ σ i g) * QuotientGroup.mk fun i ↦ σ i h := by
    intro g h
    rw [← QuotientGroup.mk_mul]
    refine QuotientGroup.eq.2 ?_
    change Tendsto (fun i ↦ proportion fun k ↦ ((σ i (g * h))⁻¹ * (σ i g * σ i h)) k ≠ k) 𝔉 (𝓝 0)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hσ.1 g h).mono_left hle)
    rw [sub_self] at h1
    refine h1.congr fun i ↦ ?_
    rw [← proportion_not (d i).pos]
    congr 1
    funext k
    refine propext (not_congr ?_)
    exact ((Equiv.Perm.inv_eq_iff_eq (f := σ i (g * h))).trans eq_comm).symm
  refine ⟨MonoidHom.mk' (fun g ↦ QuotientGroup.mk fun i ↦ σ i g) hmul, ?_, fun g ↦ rfl⟩
  intro g h hgh
  by_contra hne
  have h1 := tendsto_of_mk_eq (𝔉 := 𝔉) (τ := fun i ↦ σ i g) (τ' := fun i ↦ σ i h) hgh
  exact zero_ne_one (tendsto_nhds_unique h1 ((hσ.2 g h hne).mono_left hle))

/-- **The answer to Question 5.14 of Kerr and Li is no**, for every free ultrafilter. -/
theorem kerr_li_question_5_14 (𝔉 : Ultrafilter ℕ) (h𝔉 : (𝔉 : Filter ℕ) ≤ cofinite) :
    ¬ ∀ (G : Type) [Group G] [Countable G], IsSofic G →
      ∃ (d : ℕ → ℕ+) (σ : ∀ i, G → Equiv.Perm (Fin (d i))),
        IsSoficApproximationSequence d σ ∧
        ErgodicCentralizer 𝔉 d
          (Set.range fun g : G ↦ (QuotientGroup.mk fun i ↦ σ i g : UniversalSofic 𝔉 d)) := by
  intro h
  obtain ⟨G, _, hfg, hsof, hno⟩ := exists_sofic_without_ergodicCentralizer
  have : Countable G := countable_of_fg hfg
  obtain ⟨d, σ, hσ, herg⟩ := h G hsof
  obtain ⟨π, hπ, hπσ⟩ := exists_hom_of_isSoficSequence h𝔉 hσ.1
  refine hno G inferInstance (MonoidHom.id G) Function.injective_id 𝔉 h𝔉 d π hπ
    (herg.mono ?_)
  rintro _ ⟨g, rfl⟩
  exact ⟨g, (hπσ g).symm⟩

/-- **Conjecture 1 of Hayes and Kunnawalkam Elayavalli is false**, for every free
ultrafilter. -/
theorem hayes_kunnawalkam_elayavalli_conjecture_1 (𝔉 : Ultrafilter ℕ)
    (h𝔉 : (𝔉 : Filter ℕ) ≤ cofinite) :
    ¬ ∀ (G : Type) [Group G] [Countable G], IsSofic G →
      ∃ π : G →* UniversalSofic 𝔉 Nat.succPNat, Function.Injective π ∧
        ErgodicCentralizer 𝔉 Nat.succPNat (Set.range π) := by
  intro h
  obtain ⟨G, _, hfg, hsof, hno⟩ := exists_sofic_without_ergodicCentralizer
  have : Countable G := countable_of_fg hfg
  obtain ⟨π, hπ, herg⟩ := h G hsof
  exact hno G inferInstance (MonoidHom.id G) Function.injective_id 𝔉 h𝔉 _ π hπ herg

end KerrLi
