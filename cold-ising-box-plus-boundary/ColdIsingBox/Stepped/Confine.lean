/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Blocks
public import ColdIsingBox.Stepped.Chain
public import ColdIsingBox.Stepped.GlueWalls
public import ColdIsingBox.Stepped.GlueGroup
public import ColdIsingBox.Stepped.Relevance
public import ColdIsingBox.Ising.Walls.Count

/-!
# Walls stay near the infinite wall

Two general facts for the count of blocks.  A linked finite set has small diameter, and in a group
every wall is near the first one.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

/-- **A linked finite set has small diameter**: if `f` changes by at most one along a link, its
values on the set differ by less than the number of elements. -/
theorem abs_sub_lt_card {α : Type*} (w : Finset α) (R : α → α → Prop) (f : α → ℤ)
    (step : ∀ a b, R a b → |f a - f b| ≤ 1) {p q : α} (hp : p ∈ w)
    (path : Relation.ReflTransGen (fun a b ↦ R a b ∧ b ∈ w) p q) :
    |f p - f q| < w.card := by
  have mem : ∀ z, Relation.ReflTransGen (fun a b ↦ R a b ∧ b ∈ w) p z →
      ∀ t : ℤ, (f p ≤ t ∧ t ≤ f z ∨ f z ≤ t ∧ t ≤ f p) → t ∈ w.image f := by
    intro z h
    induction h with
    | refl =>
      intro t ht
      exact mem_image.2 ⟨p, hp, by omega⟩
    | @tail b c _ l ih =>
      intro t ht
      have := abs_le.1 (step b c l.1)
      by_cases e : t = f c
      · exact mem_image.2 ⟨c, l.2, e.symm⟩
      · exact ih t (by omega)
  have sub : Finset.Icc (min (f p) (f q)) (max (f p) (f q)) ⊆ w.image f := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    exact mem q path t (by omega)
  have c := (card_le_card sub).trans card_image_le
  rw [Int.card_Icc] at c
  have := abs_cases (f p - f q)
  omega

/-- Two pieces with a common vertex have base cells which differ by at most one. -/
theorem abs_base_sub_le {S : Set (Piece 2)} {p q : Piece 2} (h : Walls.Linked S p q)
    (i : Fin 2) : |Walls.base p i - Walls.base q i| ≤ 1 := by
  obtain ⟨-, -, v, hp, hq⟩ := h
  have a := Walls.base_le hp i
  have b := Walls.base_le hq i
  rw [abs_le]
  omega

variable {ι : Type*}

/-- **In a group every wall is near the first one.** -/
theorem near_of_group (B : Finset ι) (n : ι → Cell 2 → ℕ) {b₀ : ι} (h₀ : b₀ ∈ B)
    (chain : ∀ c ∈ B, Relation.ReflTransGen (Groups.Link n (Groups.root 2) B) b₀ c) (D M : ℕ)
    (diam : ∀ c ∈ B, c ≠ b₀ → ∀ u u', n c u ≠ 0 → n c u' ≠ 0 → Groups.gap u u' ≤ D)
    (hM : ∀ u, Groups.root 2 (Groups.load n B u) ≤ M) :
    ∀ c ∈ B, ∀ u, n c u ≠ 0 →
      ∃ u₀, n b₀ u₀ ≠ 0 ∧ Groups.gap u u₀ ≤ (B.card - 1) * (D + 2 * M) := by
  have main : ∀ m : ℕ, ∃ S ⊆ B, b₀ ∈ S ∧ (S = B ∨ m + 1 ≤ S.card) ∧
      ∀ c ∈ S, ∀ u, n c u ≠ 0 →
        ∃ u₀, n b₀ u₀ ≠ 0 ∧ Groups.gap u u₀ ≤ (S.card - 1) * (D + 2 * M) := by
    intro m
    induction m with
    | zero =>
      refine ⟨{b₀}, singleton_subset_iff.2 h₀, mem_singleton_self _, Or.inr (by simp),
        fun c hc u hu ↦ ?_⟩
      rw [mem_singleton.1 hc] at hu
      refine ⟨u, hu, ?_⟩
      rw [Groups.gap_self]
      exact Nat.zero_le _
    | succ m ih =>
      obtain ⟨S, sub, b0S, size, prop⟩ := ih
      by_cases all : S = B
      · exact ⟨S, sub, b0S, Or.inl all, prop⟩
      have big : m + 1 ≤ S.card := size.resolve_left all
      obtain ⟨c, cB, cS⟩ : ∃ c ∈ B, c ∉ S := by
        by_contra h
        push Not at h
        exact all (Subset.antisymm sub h)
      have exit : ∀ z, Relation.ReflTransGen (Groups.Link n (Groups.root 2) B) b₀ z → z ∉ S →
          ∃ b ∈ S, ∃ c' ∉ S, Groups.Link n (Groups.root 2) B b c' := by
        intro z h
        induction h with
        | refl => exact fun h ↦ absurd b0S h
        | @tail b c _ l ih' =>
          intro hc
          by_cases hb : b ∈ S
          · exact ⟨b, hb, c, hc, l⟩
          · exact ih' hb
      obtain ⟨b, bS, c', c'S, l⟩ := exit c (chain c cB) cS
      obtain ⟨-, c'B, u, u', nu, nu', d⟩ := l
      have ne : c' ≠ b₀ := fun e ↦ c'S (e ▸ b0S)
      have card : (insert c' S).card = S.card + 1 := card_insert_of_notMem c'S
      refine ⟨insert c' S, insert_subset c'B sub, mem_insert_of_mem b0S,
        Or.inr (by omega), fun e he x hx ↦ ?_⟩
      have step : (insert c' S).card - 1 = (S.card - 1) + 1 := by omega
      rw [step, add_mul, one_mul]
      rcases mem_insert.1 he with ee | ee
      · rw [ee] at hx
        obtain ⟨u₀, n0, g0⟩ := prop b bS u nu
        refine ⟨u₀, n0, ?_⟩
        have g1 := diam c' c'B ne x u' hx nu'
        have g2 : Groups.gap u' u ≤ 2 * M := by
          have a := hM u
          have a' := hM u'
          have : dist u' u ≤ (2 * M : ℕ) := by
            rw [dist_comm]
            push_cast
            linarith
          rw [Groups.dist_eq_gap] at this
          exact_mod_cast this
        have tri : Groups.gap x u₀ ≤ Groups.gap x u' + Groups.gap u' u + Groups.gap u u₀ := by
          have := dist_triangle4 x u' u u₀
          simp only [Groups.dist_eq_gap] at this
          exact_mod_cast this
        omega
      · obtain ⟨u₀, n0, g0⟩ := prop e ee x hx
        exact ⟨u₀, n0, by omega⟩
  obtain ⟨S, sub, -, size, prop⟩ := main B.card
  have all : S = B := by
    refine size.resolve_right fun h ↦ ?_
    have := card_le_card sub
    omega
  rw [all] at prop
  exact prop

/-- Closeness of two walls is symmetric. -/
theorem link_symm {B : Finset ι} {n : ι → Cell 2 → ℕ} {b c : ι}
    (h : Groups.Link n (Groups.root 2) B b c) : Groups.Link n (Groups.root 2) B c b := by
  obtain ⟨hb, hc, u, u', nu, nu', d⟩ := h
  exact ⟨hc, hb, u', u, nu', nu, by rw [dist_comm, add_comm]; exact d⟩

/-- In a group every wall is reached from every wall. -/
theorem reach_of_isStd {B : Finset ι} {n : ι → Cell 2 → ℕ}
    (h : Groups.IsStd n (Groups.root 2) B) {b₀ c : ι} (h₀ : b₀ ∈ B) (hc : c ∈ B) :
    Relation.ReflTransGen (Groups.Link n (Groups.root 2) B) b₀ c := by
  obtain ⟨b, -, hB⟩ := h
  refine Relation.ReflTransGen.trans ?_ ((hB c).1 hc)
  have p := (hB b₀).1 h₀
  clear h₀
  induction p with
  | refl => exact .refl
  | tail _ l ih => exact .head (link_symm l) ih

variable {s : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col}

/-- **The finite walls of a field are near the infinite one.** -/
theorem near_rest (g : OneGroup a) (n₀ : rest a ∈ insert (rest a) (family a)) (D M : ℕ)
    (diam : ∀ c ∈ family a, ∀ u u', Groups.plaqs c u ≠ 0 → Groups.plaqs c u' ≠ 0 →
      Groups.gap u u' ≤ D)
    (hM : ∀ u, Groups.root 2 (Groups.load Groups.plaqs (insert (rest a) (family a)) u) ≤ M) :
    ∀ c ∈ family a, ∀ u, Groups.plaqs c u ≠ 0 → ∃ u₀, Groups.plaqs (rest a) u₀ ≠ 0 ∧
      Groups.gap u u₀ ≤ (family a).card * (D + 2 * M) := by
  intro c hc u hu
  have card : (insert (rest a) (family a)).card - 1 ≤ (family a).card := by
    have := card_insert_le (rest a) (family a)
    omega
  obtain ⟨u₀, n0, g0⟩ := near_of_group (insert (rest a) (family a)) Groups.plaqs n₀
    (fun c hc ↦ reach_of_isStd g n₀ hc) D M
    (fun c hc ne ↦ diam c ((mem_insert.1 hc).resolve_left ne)) hM c (mem_insert_of_mem hc) u hu
  exact ⟨u₀, n0, g0.trans (Nat.mul_le_mul_right _ card)⟩

/-- The loaded cells of a standard wall are close to each other. -/
theorem gap_le_of_standard {c : Cell 2 → Col} (h : IsStandard c) (fin : (bad c).Finite)
    {u u' : Cell 2} (hu : Groups.plaqs c u ≠ 0) (hu' : Groups.plaqs c u' ≠ 0) :
    Groups.gap u u' ≤ (bad c).ncard + 2 := by
  have loaded : ∀ v, Groups.plaqs c v ≠ 0 →
      ∃ p ∈ bad c, ∀ i, |v i - Walls.base p i| ≤ 1 := by
    intro v hv
    obtain ⟨q, -, hb, hn⟩ := Set.nonempty_of_ncard_ne_zero hv
    obtain ⟨z, ⟨p, hp, hz⟩, hzv⟩ := hn
    rw [Set.mem_singleton_iff.1 hp] at hz
    refine ⟨q.under, hb, fun i ↦ ?_⟩
    have a1 := Walls.base_le hz i
    have a2 : v i ≤ z i ∧ z i ≤ v i + 1 := hzv i
    rw [abs_le]
    omega
  obtain ⟨p, hp, cp⟩ := loaded u hu
  obtain ⟨p', hp', cp'⟩ := loaded u' hu'
  obtain ⟨p₀, -, hw⟩ := h.wall
  have from₀ : ∀ q ∈ bad c, Relation.ReflTransGen (Walls.Linked (bad c)) p₀ q := by
    intro q hq
    have : q ∈ {y | Relation.ReflTransGen (Walls.Linked (bad c)) p₀ y} := hw ▸ hq
    exact this
  have symm : ∀ x y : Piece 2, Walls.Linked (bad c) x y → Walls.Linked (bad c) y x := by
    rintro x y ⟨hx, hy, v, vx, vy⟩
    exact ⟨hy, hx, v, vy, vx⟩
  have path : Relation.ReflTransGen (Walls.Linked (bad c)) p p' := by
    refine Relation.ReflTransGen.trans ?_ (from₀ p' hp')
    have a := from₀ p hp
    clear hp cp
    induction a with
    | refl => exact .refl
    | tail _ l ih => exact .head (symm _ _ l) ih
  have path' : Relation.ReflTransGen
      (fun x y ↦ Walls.Linked (bad c) x y ∧ y ∈ fin.toFinset) p p' :=
    Relation.ReflTransGen.mono (fun x y l ↦ ⟨l, fin.mem_toFinset.2 l.2.1⟩) _ _ path
  refine Groups.gap_le_iff.2 fun i ↦ ?_
  have d := abs_sub_lt_card fin.toFinset (Walls.Linked (bad c)) (fun q ↦ Walls.base q i)
    (fun _ _ l ↦ abs_base_sub_le l i) (fin.mem_toFinset.2 hp) path'
  rw [← Set.ncard_eq_toFinset_card _ fin] at d
  have a1 := abs_le.1 (cp i)
  have a2 := abs_le.1 (cp' i)
  have := abs_cases (Walls.base p i - Walls.base p' i)
  omega

/-- The bad pieces of one time are at most one more than its excess. -/
theorem card_tpieces_le (h : NearPath s σ a) (t : ℤ) :
    ((finite_tpieces h t).toFinset.card : ℤ) ≤ texc s a t + 1 := by
  rw [texc_eq h, sub_add_cancel, card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun p hp ↦ ?_
  rw [mem_toFinset_tpieces h t p] at hp
  exact_mod_cast one_le_pexc h hp.1

/-- **The finite walls of a block are small**: together they have at most as many pieces as the
excess and the duration of the block. -/
theorem card_finite_walls_le {r N₀ : ℕ} (B : Block r N₀ s) :
    ∑ w ∈ finWalls B.b, (w.ncard : ℤ) ≤ B.exc + B.n := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have fw := B.good.few
  have h := B.good.near
  have inside : ∀ w ∈ finWalls B.b, ∀ p ∈ w, p ∈ (range B.n).biUnion fun t : ℕ ↦
      (finite_tpieces h t).toFinset := by
    intro w hw p hp
    rw [P.mem_finWalls fw] at hw
    have bp : p ∈ bad B.b := P.subset hw.1 hp
    have t0 : 0 ≤ ptime s p ∧ ptime s p < B.n := by
      by_contra c
      refine infinite_of_straight fw h hw.1 hp (B.straight _ ?_) hw.2
      omega
    refine mem_biUnion.2 ⟨(ptime s p).toNat, mem_range.2 (by omega), ?_⟩
    rw [mem_toFinset_tpieces h _ p]
    exact ⟨bp, by omega⟩
  have fin : ∀ w ∈ finWalls B.b, w.Finite := fun w hw ↦ ((P.mem_finWalls fw).1 hw).2
  obtain ⟨f, hf⟩ : ∃ f : Set (Piece 2) → Finset (Piece 2),
      ∀ w, f w = ((range B.n).biUnion fun t : ℕ ↦ (finite_tpieces h t).toFinset).filter
        (· ∈ w) := ⟨_, fun _ ↦ rfl⟩
  have card : ∀ w ∈ finWalls B.b, w.ncard = (f w).card := by
    intro w hw
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    rw [hf, mem_coe, mem_filter]
    exact ⟨fun hp ↦ ⟨inside w hw p hp, hp⟩, fun h ↦ h.2⟩
  have disj : Set.PairwiseDisjoint (finWalls B.b : Set (Set (Piece 2))) f := by
    intro w hw w' hw' ne
    change Disjoint (f w) (f w')
    rw [disjoint_left]
    intro p hp hp'
    rw [hf, mem_filter] at hp hp'
    have a1 := ((P.mem_finWalls fw).1 (mem_coe.1 hw)).1
    have a2 := ((P.mem_finWalls fw).1 (mem_coe.1 hw')).1
    exact ne ((Decompose.eq_class a1 hp.2).trans (Decompose.eq_class a2 hp'.2).symm)
  have total : ∑ w ∈ finWalls B.b, w.ncard ≤
      ∑ t ∈ range B.n, (finite_tpieces h t).toFinset.card := by
    rw [sum_congr rfl card, ← card_biUnion disj]
    refine (card_le_card fun p hp ↦ ?_).trans card_biUnion_le
    obtain ⟨w, -, hp⟩ := mem_biUnion.1 hp
    rw [hf, mem_filter] at hp
    exact hp.1
  have cast : ∑ w ∈ finWalls B.b, (w.ncard : ℤ) ≤
      ∑ t ∈ range B.n, ((finite_tpieces h t).toFinset.card : ℤ) := by exact_mod_cast total
  have each : ∀ t ∈ range B.n, ((finite_tpieces h (t : ℤ)).toFinset.card : ℤ) ≤
      texc s B.b (t : ℤ) + 1 := fun t _ ↦ card_tpieces_le h (t : ℤ)
  have sum : ∑ t ∈ range B.n, (texc s B.b (t : ℤ) + 1) = B.exc + B.n := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rfl
  exact cast.trans ((sum_le_sum each).trans_eq sum)

/-- **A block is confined**: every loaded cell of a finite wall is near a loaded cell of the
infinite wall, at a distance bounded by the excess, the duration and the root of the largest
load. -/
theorem block_confined {r N₀ : ℕ} (B : Block r N₀ s) (E M : ℕ) (hE : B.exc + B.n ≤ E)
    (hM : ∀ u, Groups.root 2 (Groups.plaqs B.b u) ≤ M) :
    ∀ c ∈ family B.b, ∀ u, Groups.plaqs c u ≠ 0 → ∃ u₀, Groups.plaqs (rest B.b) u₀ ≠ 0 ∧
      Groups.gap u u₀ ≤ E * (E + 2 + 2 * M) := by
  have P : Facts 2 := facts_of_two_le le_rfl
  have fw := B.good.few
  have ha : IsConfig (diagH s B.σ) B.b := ⟨B.good.near.column, B.good.near.finite⟩
  have small : ∑ w ∈ finWalls B.b, w.ncard ≤ E := by
    have := (card_finite_walls_le B).trans hE
    exact_mod_cast this
  have one : ∀ w ∈ finWalls B.b, 1 ≤ w.ncard := by
    intro w hw
    rw [P.mem_finWalls fw] at hw
    exact (Set.ncard_pos hw.2).2 (P.nonempty hw.1)
  have walls : (finWalls B.b).card ≤ E := by
    rw [card_eq_sum_ones]
    exact (sum_le_sum one).trans small
  have card : (family B.b).card ≤ E := by
    unfold family
    exact card_image_le.trans walls
  have n₀ : rest B.b ∈ insert (rest B.b) (family B.b) := mem_insert_self _ _
  have diam : ∀ c ∈ family B.b, ∀ u u', Groups.plaqs c u ≠ 0 → Groups.plaqs c u' ≠ 0 →
      Groups.gap u u' ≤ E + 2 := by
    intro c hc u u' hu hu'
    have std := (isFamily_family P ha fw).standard c hc
    unfold family at hc
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hc
    have hw' := (P.mem_finWalls fw).1 hw
    have e : bad (single B.b w) = w := P.bad_single ha hw'.1 hw'.2
    have size : w.ncard ≤ E :=
      (single_le_sum (f := Set.ncard) (fun _ _ ↦ Nat.zero_le _) hw).trans small
    have := gap_le_of_standard std (e.symm ▸ hw'.2) hu hu'
    rw [e] at this
    omega
  have load : ∀ u, Groups.root 2 (Groups.load Groups.plaqs
      (insert (rest B.b) (family B.b)) u) ≤ M := by
    intro u
    rw [load_config ha fw u]
    exact hM u
  intro c hc u hu
  obtain ⟨u₀, n0, g⟩ := near_rest B.good.group n₀ (E + 2) M diam load c hc u hu
  exact ⟨u₀, n0, g.trans (Nat.mul_le_mul_right _ card)⟩

/-- The loads of a block are bounded by its excess. -/
theorem plaqs_block_le {r N₀ : ℕ} (B : Block r N₀ s) (u : Cell 2) :
    (Groups.plaqs B.b u : ℤ) ≤ B.exc + 33 := by
  have h := B.good.near
  have split : (Groups.plaqs B.b u : ℤ) =
      ∑ p ∈ badAround B.b u, pexc B.b p + ∑ p ∈ badAround B.b u, flatCount p := by
    rw [plaqs_eq_sum h, Nat.cast_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ by unfold pexc; ring
  have flats : ∑ p ∈ badAround B.b u, flatCount p ≤ 27 := by
    have c : (badAround B.b u).card ≤ 27 := (card_filter_le _ _).trans (card_around u)
    refine (sum_le_sum (g := fun _ ↦ (1 : ℤ)) fun p _ ↦ ?_).trans ?_
    · cases p <;> simp [flatCount]
    · rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast c
  obtain ⟨I, hI⟩ : ∃ I : Finset ℤ, I = Finset.Icc (tm s u - 3) (tm s u + 2) := ⟨_, rfl⟩
  have sub : badAround B.b u ⊆ I.biUnion fun t ↦ (finite_tpieces h t).toFinset := by
    intro p hp
    rw [mem_badAround] at hp
    refine mem_biUnion.2 ⟨ptime s p, ?_, (mem_toFinset_tpieces h _ p).2 ⟨hp.1, rfl⟩⟩
    rw [hI, Finset.mem_Icc]
    exact ptime_near hp.2
  have disj : (I : Set ℤ).PairwiseDisjoint fun t ↦ (finite_tpieces h t).toFinset := by
    intro t _ t' _ ne
    change Disjoint (finite_tpieces h t).toFinset (finite_tpieces h t').toFinset
    rw [disjoint_left]
    intro p hp hp'
    rw [mem_toFinset_tpieces h _ p] at hp hp'
    exact ne (hp.2.symm.trans hp'.2)
  have exc : ∑ p ∈ badAround B.b u, pexc B.b p ≤ ∑ t ∈ I, (texc s B.b t + 1) := by
    refine (sum_le_sum_of_subset_of_nonneg sub fun p hp _ ↦ ?_).trans_eq ?_
    · obtain ⟨t, -, hp⟩ := mem_biUnion.1 hp
      rw [mem_toFinset_tpieces h _ p] at hp
      exact le_trans zero_le_one (one_le_pexc h hp.1)
    · rw [sum_biUnion disj]
      exact sum_congr rfl fun t _ ↦ by rw [texc_eq h, sub_add_cancel]
  have window : ∑ t ∈ I, texc s B.b t ≤ B.exc := by
    have e : B.exc = ∑ t ∈ Finset.Ico (0 : ℤ) B.n, texc s B.b t := by
      unfold Block.exc
      refine sum_bij (fun (i : ℕ) _ ↦ (i : ℤ)) (fun i hi ↦ ?_) (fun i _ k _ e ↦ ?_)
        (fun t ht ↦ ?_) fun i _ ↦ rfl
      · rw [mem_range] at hi
        rw [Finset.mem_Ico]
        omega
      · omega
      · rw [Finset.mem_Ico] at ht
        exact ⟨t.toNat, mem_range.2 (by omega), by omega⟩
    have zero : ∑ t ∈ I, texc s B.b t = ∑ t ∈ I.filter (· ∈ Finset.Ico (0 : ℤ) B.n),
        texc s B.b t := by
      refine (sum_subset (filter_subset _ _) fun t ht n ↦ B.straight t ?_).symm
      rw [mem_filter, Finset.mem_Ico] at n
      by_contra c
      exact n ⟨ht, by omega⟩
    rw [zero, e]
    exact sum_le_sum_of_subset_of_nonneg (fun t ht ↦ (mem_filter.1 ht).2)
      fun t _ _ ↦ texc_nonneg h t
  have six : I.card = 6 := by
    rw [hI, Int.card_Icc]
    omega
  rw [sum_add_distrib, sum_const, six, nsmul_eq_mul, mul_one] at exc
  push_cast at exc
  omega

/-- **A block is confined**, with constants which depend on the excess and duration only. -/
theorem block_confined' {r N₀ : ℕ} (B : Block r N₀ s) (E : ℕ) (hE : B.exc + B.n ≤ E) :
    ∀ c ∈ family B.b, ∀ u, Groups.plaqs c u ≠ 0 → ∃ u₀, Groups.plaqs (rest B.b) u₀ ≠ 0 ∧
      Groups.gap u u₀ ≤ E * (E + 2 + 2 * (E + 33)) := by
  refine block_confined B E (E + 33) hE fun u ↦ ?_
  rw [root_two]
  have le : Groups.plaqs B.b u ≤ E + 33 := by
    have := plaqs_block_le B u
    omega
  have sq : Groups.plaqs B.b u ≤ (E + 33) ^ 2 := le.trans (Nat.le_self_pow two_ne_zero _)
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  exact_mod_cast sq

end ColdIsing.Stepped
