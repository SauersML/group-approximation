import GroupApproximation.NearGrowth.Space

/-!
# The growth of the near action on the tree of tiles

One needs `2 ^ n - 1` letters to go from one open end of a tile of size `n` to the other one
(`within_ends`), and one more letter to enter each of the three next tiles. So the first ends of the
`3 ^ j` tiles of depth `j` are all at distance at most `2 ^ ν 0 + ... + 2 ^ ν (j - 1)` from the
root. This gives a lower bound for the growth (`exists_nearAction_growth`).
-/

open Filter

namespace NearGrowth

open Letter (act perm)

variable {ν : ℕ → ℕ}

/-! ## A near Schreier graph -/

/-- The four generators of Grigorchuk's group are different. -/
theorem gen_injective : Function.Injective gen := by
  have key : ∀ s t : Letter,
      act s (fun _ ↦ false) 0 = act t (fun _ ↦ false) 0 →
      act s (fun _ ↦ false) 1 = act t (fun _ ↦ false) 1 →
      act s (fun i ↦ decide (i = 0)) 2 = act t (fun i ↦ decide (i = 0)) 2 → s = t := by
    decide
  intro s t h
  have h' : perm s = perm t := congrArg Subtype.val h
  have h'' : ∀ x n, act s x n = act t x n := fun x n ↦
    congrFun (congrFun (congrArg (fun g : Equiv.Perm (ℕ → Bool) ↦ ⇑g) h') x) n
  exact key s t (h'' _ _) (h'' _ _) (h'' _ _)

theorem closure_range_gen : Subgroup.closure (Set.range gen) = ⊤ := by
  have h : Set.range gen =
      ((↑) : grigorchukGroup → Equiv.Perm (ℕ → Bool)) ⁻¹' (Set.range perm) := by
    ext g
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, rfl⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, Subtype.ext hs⟩
  rw [h]
  exact Subgroup.closure_closure_coe_preimage

/-- The permutations `sigma hν s` as representatives. -/
noncomputable def lift (hν : ∀ j, 1 ≤ ν j) : grigorchukGroup → CofiniteBijection (Space ν) :=
  Function.extend gen (fun s ↦ .ofPerm (sigma hν s)) fun _ ↦ .one _

theorem lift_gen (hν : ∀ j, 1 ≤ ν j) (s : Letter) :
    lift hν (gen s) = .ofPerm (sigma hν s) := gen_injective.extend_apply _ _ _

/-- The graph of the four permutations. -/
noncomputable def graph (hν : ∀ j, 1 ≤ ν j) : SimpleGraph (Space ν) :=
  schreierGraph (Set.range gen) (lift hν)

theorem isNearSchreierGraph (hν : ∀ j, 1 ≤ ν j) {α : NearAction grigorchukGroup (Space ν)}
    (hα : ∀ s, α (gen s) = ofPermHom _ (sigma hν s)) : IsNearSchreierGraph α (graph hν) := by
  refine ⟨Set.range gen, Set.finite_range _, closure_range_gen, lift hν, ?_, rfl⟩
  rintro _ ⟨s, rfl⟩
  rw [lift_gen]
  exact (hα s).symm

theorem within_sigma (hν : ∀ j, 1 ≤ ν j) (s : Letter) (p : Space ν) :
    Within (graph hν) 1 p (sigma hν s p) := by
  by_cases h : p = sigma hν s p
  · exact (congrArg (Within (graph hν) 1 p) h).mp (.refl _ _ _)
  · refine .of_adj ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h, Or.inl ⟨gen s, ⟨s, rfl⟩, ?_, ?_⟩⟩)
    · rw [lift_gen]
      exact Set.mem_univ _
    · exact congrArg (fun f : CofiniteBijection (Space ν) ↦ f p) (lift_gen hν s)

/-! ## Inside a tile -/

/-- One step inside the first `n` terms of a sequence. -/
def TileStep (n : ℕ) (z z' : ℕ → Bool) : Prop :=
  ∃ s : Letter, (s = .a ∨ ∃ k, k + 1 < n ∧ FirstZero k z) ∧ act s z = z'

theorem TileStep.symm {n : ℕ} {z z' : ℕ → Bool} (h : TileStep n z z') : TileStep n z' z := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨s, ?_, Letter.act_act_apply s z⟩
  by_cases ha : s = .a
  · exact Or.inl ha
  · obtain ⟨k, hk, hz⟩ := hs.resolve_left ha
    exact Or.inr ⟨k, hk, firstZero_act ha hz⟩

/-- The graph of the steps inside the first `n` terms. -/
def tile (n : ℕ) : SimpleGraph (ℕ → Bool) := SimpleGraph.fromRel (TileStep n)

theorem TileStep.within {n : ℕ} {z z' : ℕ → Bool} (h : TileStep n z z') :
    Within (tile n) 1 z z' := by
  by_cases e : z = z'
  · exact (congrArg (Within (tile n) 1 z) e).mp (.refl _ _ _)
  · exact .of_adj ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e, Or.inl h⟩)

theorem tile_mono {m n : ℕ} (hmn : m ≤ n) : tile m ≤ tile n := by
  have key : ∀ z z', TileStep m z z' → TileStep n z z' := by
    rintro z z' ⟨s, hs, e⟩
    refine ⟨s, hs.imp_right ?_, e⟩
    rintro ⟨k, hk, hz⟩
    exact ⟨k, hk.trans_le hmn, hz⟩
  intro z z' h
  have h' := (SimpleGraph.fromRel_adj _ _ _).1 h
  exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨h'.1, h'.2.imp (key _ _) (key _ _)⟩

/-- In a tile of size `n + 1` one comes from the first end to the second end in `2 ^ (n + 1) - 1`
steps. The terms after the tile do not matter. -/
theorem within_ends (n : ℕ) : ∀ z : ℕ → Bool, (∀ i, i < n + 1 → z i = true) →
    Within (tile (n + 1)) (2 ^ (n + 1) - 1) z (cut (n + 1) z) := by
  induction n with
  | zero =>
    intro z hz
    have h0 : z 0 = true := hz 0 Nat.one_pos
    have e : act .a z = cut (0 + 1) z := by
      funext i
      rw [act_a_apply, cut]
      by_cases hi : i = 0
      · subst hi
        rw [if_pos rfl, if_pos rfl, h0, Bool.not_true]
      · rw [if_neg hi, if_neg (by omega)]
    have h1 : Within (tile (0 + 1)) 1 z (cut (0 + 1) z) := TileStep.within ⟨.a, Or.inl rfl, e⟩
    exact h1.mono (by norm_num)
  | succ n ih =>
    intro z hz
    have hle : tile (n + 1) ≤ tile (n + 1 + 1) := tile_mono (Nat.le_succ _)
    have h1 := (ih z fun i hi ↦ hz i (by omega)).of_le hle
    have hfz : FirstZero n (cut (n + 1) z) := by
      constructor
      · intro i hi
        rw [cut_of_ne (by omega)]
        exact hz i (by omega)
      · exact cut_of_eq rfl z
    obtain ⟨s, hs, hsk⟩ : ∃ s : Letter, s ≠ .a ∧ n % 3 ≠ (kind s : ℕ) := by
      by_cases h : n % 3 = 0
      · exact ⟨.b, by decide, by rw [h]; decide⟩
      · exact ⟨.d, by decide, h⟩
    have e : act s (cut (n + 1) z) = cut (n + 1) (cut (n + 1 + 1) z) := by
      funext i
      rw [act_of_firstZero n s _ hs hfz, cut, cut, cut]
      by_cases hi : i = n + 1
      · have h3 : z i = true := hz i (by omega)
        rw [if_pos ⟨hi, hsk⟩, if_neg (by omega), if_neg (by omega), if_pos (by omega), h3,
          Bool.not_true]
      · rw [if_neg fun h : i = n + 1 ∧ n % 3 ≠ (kind s : ℕ) ↦ hi h.1]
        by_cases hi' : i + 1 = n + 1
        · rw [if_pos hi', if_pos hi']
        · rw [if_neg hi', if_neg hi', if_neg (by omega)]
    have h2 : Within (tile (n + 1 + 1)) 1 (cut (n + 1) z) (cut (n + 1) (cut (n + 1 + 1) z)) :=
      TileStep.within ⟨s, Or.inr ⟨n, by omega, hfz⟩, e⟩
    have h3 := (ih (cut (n + 1 + 1) z) fun i hi ↦ by
      rw [cut_of_ne (by omega)]
      exact hz i (by omega)).of_le hle
    have h4 := (h1.trans h2).trans h3.symm
    refine h4.mono ?_
    have h5 : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) * 2 := pow_succ 2 (n + 1)
    have h6 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    rw [h5]
    generalize 2 ^ (n + 1) = P at h6 ⊢
    omega

/-- The sequence `z` with its first `n` terms replaced by `1`. -/
def fill (n : ℕ) (z : ℕ → Bool) (i : ℕ) : Bool := if i < n then true else z i

/-- Each word of a tile is connected with the first end. -/
theorem exists_within_fill (n : ℕ) (z : ℕ → Bool) : ∃ k, Within (tile n) k z (fill n z) := by
  induction n with
  | zero =>
    have e : fill 0 z = z := funext fun i ↦ if_neg (Nat.not_lt_zero i)
    rw [e]
    exact ⟨0, .refl _ _ _⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    have hk' := hk.of_le (tile_mono (Nat.le_succ n))
    cases hz : z n with
    | true =>
      have e : fill n z = fill (n + 1) z := by
        funext i
        rw [fill, fill]
        by_cases hi : i = n
        · rw [if_neg (by omega), if_pos (by omega), hi, hz]
        · by_cases hi' : i < n
          · rw [if_pos hi', if_pos (by omega)]
          · rw [if_neg hi', if_neg (by omega)]
      rw [e] at hk'
      exact ⟨k, hk'⟩
    | false =>
      have e : fill n z = cut (n + 1) (fill (n + 1) z) := by
        funext i
        rw [cut, fill, fill]
        by_cases hi : i = n
        · rw [if_neg (by omega), if_pos (by omega), hi, hz]
        · by_cases hi' : i < n
          · rw [if_pos hi', if_neg (by omega), if_pos (by omega)]
          · rw [if_neg hi', if_neg (by omega), if_neg (by omega)]
      rw [e] at hk'
      exact ⟨_, hk'.trans (within_ends n (fill (n + 1) z) fun i hi ↦ if_pos hi).symm⟩

/-! ## From the tiles to the whole graph -/

theorem TileStep.within_graph (hν : ∀ j, 1 ≤ ν j) {e : List (Fin 3)} {n : ℕ}
    (hn : n ≤ ν e.length) {z z' : ℕ → Bool} (h : TileStep n z z') (hz : Good ν (e, z)) :
    ∃ hz' : Good ν (e, z'), Within (graph hν) 1 ⟨(e, z), hz⟩ ⟨(e, z'), hz'⟩ := by
  obtain ⟨s, hs, rfl⟩ := h
  have e1 : step ν s (e, z) = (e, act s z) := by
    by_cases ha : s = .a
    · subst ha
      exact step_a _
    · obtain ⟨k, hk, hfz⟩ := hs.resolve_left ha
      exact step_inner ha hfz.ne_top (hfz.ne_cut (by omega))
  have hz' : Good ν (e, act s z) := by
    rw [← e1]
    exact step_good hν s hz
  have e2 : sigma hν s ⟨(e, z), hz⟩ = ⟨(e, act s z), hz'⟩ := Subtype.ext e1
  have h := within_sigma hν s ⟨(e, z), hz⟩
  rw [e2] at h
  exact ⟨hz', h⟩

theorem within_graph_of_walk (hν : ∀ j, 1 ≤ ν j) {e : List (Fin 3)} {n : ℕ}
    (hn : n ≤ ν e.length) {z z' : ℕ → Bool} (p : (tile n).Walk z z') : ∀ hz : Good ν (e, z),
    ∃ hz' : Good ν (e, z'), Within (graph hν) p.length ⟨(e, z), hz⟩ ⟨(e, z'), hz'⟩ := by
  induction p with
  | nil => exact fun hz ↦ ⟨hz, .refl _ _ _⟩
  | @cons x y z hxy q ih =>
    intro hx
    have h : TileStep n x y := by
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 hxy).2 with h | h
      · exact h
      · exact h.symm
    obtain ⟨hy, h1⟩ := h.within_graph hν hn hx
    obtain ⟨hz, h2⟩ := ih hy
    refine ⟨hz, ?_⟩
    rw [SimpleGraph.Walk.length_cons, Nat.add_comm]
    exact h1.trans h2

theorem Within.graph_of_tile (hν : ∀ j, 1 ≤ ν j) {e : List (Fin 3)} {n k : ℕ}
    (hn : n ≤ ν e.length) {z z' : ℕ → Bool} (h : Within (tile n) k z z') (hz : Good ν (e, z)) :
    ∃ hz' : Good ν (e, z'), Within (graph hν) k ⟨(e, z), hz⟩ ⟨(e, z'), hz'⟩ := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨hz', h'⟩ := within_graph_of_walk hν hn p hz
  exact ⟨hz', h'.mono hp⟩

/-- The first end of the tile that belongs to the edge `e`. -/
def start (ν : ℕ → ℕ) (e : List (Fin 3)) : Space ν := ⟨(e, top), fun _ _ ↦ rfl⟩

theorem reachable_start (hν : ∀ j, 1 ≤ ν j) (p : Space ν) :
    (graph hν).Reachable p (start ν p.1.1) := by
  obtain ⟨⟨e, z⟩, hz⟩ := p
  obtain ⟨k, hk⟩ := exists_within_fill (ν e.length) z
  have h : fill (ν e.length) z = top := by
    funext i
    by_cases hi : i < ν e.length
    · exact if_pos hi
    · exact (if_neg hi).trans (hz i (not_lt.1 hi))
  rw [h] at hk
  obtain ⟨hz', h'⟩ := hk.graph_of_tile hν le_rfl hz
  exact h'.reachable

/-- One comes from the first end of a tile to the first end of each of the three next tiles in
`2 ^ n` steps, where `n` is the size of the tile. -/
theorem within_child (hν : ∀ j, 1 ≤ ν j) (v : Fin 3) (e : List (Fin 3)) :
    Within (graph hν) (2 ^ ν e.length) (start ν e) (start ν (v :: e)) := by
  obtain ⟨n, hn⟩ : ∃ n, ν e.length = n + 1 := ⟨ν e.length - 1, by have := hν e.length; omega⟩
  obtain ⟨hz, h1⟩ := (within_ends n top fun _ _ ↦ rfl).graph_of_tile hν (e := e) hn.ge
    (fun _ _ ↦ rfl)
  obtain ⟨s, hs, hsv⟩ : ∃ s : Letter, s ≠ .a ∧ kind s = v := by
    revert v
    decide
  have e1 : sigma hν s ⟨(e, cut (n + 1) top), hz⟩ = start ν (v :: e) := by
    refine Subtype.ext ?_
    change step ν s (e, cut (n + 1) top) = (v :: e, top)
    rw [← hn, step_cut hs (hν _), hsv]
  have h2 := within_sigma hν s ⟨(e, cut (n + 1) top), hz⟩
  rw [e1] at h2
  refine (h1.trans h2).mono ?_
  have h3 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  rw [hn]
  omega

/-- The distance from the root to the tiles of depth `j` is at most the sum of the numbers
`2 ^ ν i`, `i < j`. -/
theorem within_start (hν : ∀ j, 1 ≤ ν j) (e : List (Fin 3)) :
    Within (graph hν) (∑ i ∈ Finset.range e.length, 2 ^ ν i) (start ν []) (start ν e) := by
  induction e with
  | nil => exact .refl _ _ _
  | cons v e ih =>
    rw [List.length_cons, Finset.sum_range_succ]
    exact ih.trans (within_child hν v e)

theorem connected_graph (hν : ∀ j, 1 ≤ ν j) : (graph hν).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨start ν [], fun p ↦ (within_start hν p.1.1).reachable.trans (reachable_start hν p).symm⟩

/-- For each sequence `ν` of tile sizes that tends to infinity there is a near action of
Grigorchuk's group of finite type with a growth function `f` such that
`3 ^ j ≤ f (∑ i < j, 2 ^ ν i)`. -/
theorem exists_nearAction_growth (hν : ∀ j, 1 ≤ ν j) (hmono : Monotone ν)
    (hlim : Tendsto ν atTop atTop) :
    ∃ α : NearAction grigorchukGroup (Space ν), IsFiniteType α ∧
      ∃ f, IsGrowthFunction α f ∧ ∀ j, (3 : ℝ) ^ j ≤ f (∑ i ∈ Finset.range j, 2 ^ ν i) := by
  obtain ⟨α, hα⟩ := exists_nearAction hν hmono hlim
  have hG := isNearSchreierGraph hν hα
  have hconn := connected_graph hν
  have hH : IsKeyFobCompletion (graph hν) (graph hν) := ⟨le_rfl, by simp, hconn⟩
  have hfin : Finite (graph hν).ConnectedComponent := by
    have := hconn.preconnected.subsingleton_connectedComponent
    exact Finite.of_subsingleton
  refine ⟨α, ⟨_, hG, hfin⟩, graphGrowth (graph hν) (start ν []), ⟨_, _, hG, hH, _, rfl⟩,
    fun j ↦ ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : (Fin j → Fin 3) → Space ν, F = fun g ↦ start ν (List.ofFn g) := ⟨_, rfl⟩
  have hinj : Function.Injective F := by
    intro g g' h
    rw [hF] at h
    exact List.ofFn_injective (congrArg (fun p : Space ν ↦ p.1.1) h)
  have h1 : (F '' Set.univ).ncard = 3 ^ j := by
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h2 : (F '' Set.univ).ncard ≤
      {x | (graph hν).dist (start ν []) x ≤ ∑ i ∈ Finset.range j, 2 ^ ν i}.ncard := by
    refine Set.ncard_le_ncard ?_ (hH.finite_ball hG _ _)
    rintro _ ⟨g, -, rfl⟩
    have h := (within_start hν (List.ofFn g)).dist_le
    rw [List.length_ofFn] at h
    rw [hF]
    exact h
  rw [h1] at h2
  unfold graphGrowth
  exact_mod_cast h2

end NearGrowth
