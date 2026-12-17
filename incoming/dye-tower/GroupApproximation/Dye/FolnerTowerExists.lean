import GroupApproximation.Dye.Folner
import Mathlib

/-!
# Towers of almost invariant finite sets exist

A *patch* is a finite list of finite sets `V 0, …, V (m - 1)` in the group.  Suppose that there are
patches of almost invariant sets such that every sufficiently invariant finite set can be filled
with disjoint copies of the patch, up to a small share of its points.  Then the group has a
`FolnerTower` (`nonempty_tower_of_patches`).

A point is a pair of the number of its piece and its place in the group.  A level of the tower is a
finite set `X` of `2 ^ k` points, which contains several copies of a patch; these form the set `Y`,
and the other points of `X` are arbitrary.  The pieces of the next level are filled with copies of
`Y` (`Holds`), and the copies are numbered such that the point `v` of the copy `j` gets the number
`v + 2 ^ k * j` (`exists_step`).
-/

open Filter Finset

namespace NoQuantitativeDye

/-! ## Sequences and numberings -/

/-- A sequence in which each member is chosen after the one before. -/
theorem exists_dependent_seq {α : Type*} {P : ℕ → α → Prop} {R : ℕ → α → α → Prop}
    (h0 : ∃ a, P 0 a) (h : ∀ n a, P n a → ∃ b, P (n + 1) b ∧ R n a b) :
    ∃ s : ℕ → α, (∀ n, P n (s n)) ∧ ∀ n, R n (s n) (s (n + 1)) := by
  obtain ⟨a, ha⟩ := h0
  have : Nonempty α := ⟨a⟩
  choose! f hf hR using h
  have hs : ∀ n, P n (Nat.rec (motive := fun _ ↦ α) a f n) := by
    intro n
    induction n with
    | zero => exact ha
    | succ n ih => exact hf n _ ih
  exact ⟨fun n ↦ Nat.rec (motive := fun _ ↦ α) a f n, hs, fun n ↦ hR n _ (hs n)⟩

/-- A finite set of `M` elements can be numbered by `0, …, M - 1`, and the numbers of some of the
elements can be prescribed. -/
theorem exists_enum {ι : Type*} [Nonempty ι] {X : Finset ι} {M : ℕ} (hX : #X = M)
    {A : Finset ℕ} (hA : ∀ z ∈ A, z < M) {u : ℕ → ι} (hu : ∀ z ∈ A, u z ∈ X)
    (hinj : ∀ z ∈ A, ∀ w ∈ A, u z = u w → z = w) :
    ∃ e : ℕ → ι, (∀ z < M, e z ∈ X) ∧ (∀ z < M, ∀ w < M, e z = e w → z = w) ∧
      (∀ x ∈ X, ∃ z < M, e z = x) ∧ ∀ z ∈ A, e z = u z := by
  have hα : Fintype.card (Fin M) = #X := by rw [Fintype.card_fin, hX]
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq hα
    (s := {i : Fin M | (i : ℕ) ∈ A}) (f := fun i : Fin M ↦ u i) (fun i hi ↦ hu i hi)
    (fun i hi j hj hij ↦ Fin.ext (hinj i hi j hj hij))
  let e : ℕ → ι := fun z ↦ if h : z < M then (g ⟨z, h⟩ : ι) else Classical.arbitrary ι
  have he : ∀ z (h : z < M), e z = g ⟨z, h⟩ := fun z h ↦ dif_pos h
  refine ⟨e, fun z hz ↦ ?_, fun z hz w hw h ↦ ?_, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · rw [he z hz]
    exact (g ⟨z, hz⟩).2
  · rw [he z hz, he w hw] at h
    exact congrArg Fin.val (g.injective (Subtype.ext h))
  · refine ⟨(g.symm ⟨x, hx⟩ : Fin M), (g.symm ⟨x, hx⟩).2, ?_⟩
    rw [he _ (g.symm ⟨x, hx⟩).2]
    exact congrArg Subtype.val (g.apply_symm_apply ⟨x, hx⟩)
  · rw [he z (hA z hz)]
    exact hg ⟨z, hA z hz⟩ hz

/-! ## Points in pieces -/

/-- The points of the pieces `W 0, …, W (M - 1)`. -/
def core {α : Type*} (M : ℕ) (W : ℕ → Finset α) : Finset (ℕ × α) :=
  ((range M).sigma W).map (Equiv.sigmaEquivProd ℕ α).toEmbedding

theorem mem_core {α : Type*} {M : ℕ} {W : ℕ → Finset α} {x : ℕ × α} :
    x ∈ core M W ↔ x.1 < M ∧ x.2 ∈ W x.1 := by
  unfold core
  rw [mem_map_equiv]
  exact mem_sigma.trans (and_congr_left' mem_range)

theorem card_core {α : Type*} (M : ℕ) (W : ℕ → Finset α) :
    #(core M W) = ∑ r ∈ range M, #(W r) := by
  unfold core
  rw [card_map, card_sigma]

theorem sum_range_mul_mod (f : ℕ → ℕ) (m μ : ℕ) :
    ∑ r ∈ range (μ * m), f (r % m) = μ * ∑ i ∈ range m, f i := by
  induction μ with
  | zero => rw [Nat.zero_mul, range_zero, sum_empty, Nat.zero_mul]
  | succ μ ih =>
    have h : ∑ x ∈ range m, f ((μ * m + x) % m) = ∑ i ∈ range m, f i := by
      refine sum_congr rfl fun x hx ↦ ?_
      rw [Nat.add_comm (μ * m) x, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_range.1 hx)]
    rw [Nat.add_one_mul, sum_range_add, ih, h, Nat.add_one_mul]

variable {G : Type} [Group G]

/-! ## Invariant sets -/

open Classical in
theorem Invariant.card_le {K F B : Finset G} {δ : ℝ} (h : Invariant K δ F) {k : G} (hk : k ∈ K)
    (hB : ∀ f ∈ B, f ∈ F ∧ k * f ∉ F) : (#B : ℝ) ≤ δ * #F :=
  le_trans (Nat.cast_le.2 (card_le_card fun f hf ↦ mem_filter.2 (hB f hf))) (h.2 k hk)

theorem Invariant.mono {K K' F : Finset G} {δ δ' : ℝ} (h : Invariant K' δ' F) (hK : K ⊆ K')
    (hδ : δ' ≤ δ) : Invariant K δ F :=
  ⟨h.1, fun k hk ↦ (h.2 k (hK hk)).trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))⟩

/-- A set that is very invariant under `K` has at least as many elements as `K`. -/
theorem Invariant.card_le_card {K F : Finset G} {δ : ℝ} (h : Invariant K δ F)
    (hδ : (#K : ℝ) * δ < 1) : #K ≤ #F := by
  classical
  have hF : (0 : ℝ) < #F := Nat.cast_pos.2 h.1.card_pos
  obtain ⟨f, hf⟩ : ∃ f, ∀ k ∈ K, k * f ∈ F := by
    by_contra hcon
    have h1 : F ⊆ K.biUnion fun k ↦ {f ∈ F | k * f ∉ F} := by
      intro f hf
      by_contra hne
      exact hcon ⟨f, fun k hk ↦ by_contra fun hkf ↦
        hne (mem_biUnion.2 ⟨k, hk, mem_filter.2 ⟨hf, hkf⟩⟩)⟩
    have h2 : (#F : ℝ) ≤ ∑ k ∈ K, (#{f ∈ F | k * f ∉ F} : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans card_biUnion_le
    have h3 : ∑ k ∈ K, (#{f ∈ F | k * f ∉ F} : ℝ) ≤ ∑ _k ∈ K, δ * #F :=
      sum_le_sum fun k hk ↦ h.card_le hk fun f hf ↦ mem_filter.1 hf
    rw [sum_const, nsmul_eq_mul, ← mul_assoc] at h3
    have h4 := mul_lt_mul_of_pos_right hδ hF
    rw [one_mul] at h4
    linarith
  calc #K = #(K.image (· * f)) := (card_image_of_injective K (mul_left_injective f)).symm
    _ ≤ #F := Finset.card_le_card fun y hy ↦ by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
      exact hf k hk

/-! ## Patches -/

/-- Every finite set that is invariant enough contains disjoint copies of the patch `V`, which
leave out at most the share `ε` of its points. -/
def Fills {m : ℕ} (V : Fin m → Finset G) (ε : ℝ) : Prop :=
  ∃ (K : Finset G) (δ : ℝ), 0 < δ ∧ ∀ F, Invariant K δ F → ∃ (n : ℕ) (c : Fin n → Fin m → G),
    (∀ a i, tile (V i) (c a i) ⊆ F) ∧
    (Pairwise fun p q : Fin n × Fin m ↦
      Disjoint (tile (V p.2) (c p.1 p.2)) (tile (V q.2) (c q.1 q.2))) ∧
    (1 - ε) * #F ≤ n * ∑ i, (#(V i) : ℝ)

/-- There are patches of sets that are as invariant as we like, which fill as much as we like. -/
def Patches (G : Type) [Group G] : Prop :=
  ∀ (K : Finset G) (ε : ℝ), 0 < ε →
    ∃ (m : ℕ) (V : Fin m → Finset G), 0 < m ∧ (∀ i, Invariant K ε (V i)) ∧ Fills V ε

/-- The patch `V 0, …, V (m - 1)` fills all `(S, δ)`-invariant sets up to the share `ε`. -/
def FillsAll (m : ℕ) (V : ℕ → Finset G) (S : Finset G) (δ ε : ℝ) : Prop :=
  ∀ F, Invariant S δ F → ∃ (n : ℕ) (c : ℕ → ℕ → G),
    (∀ a < n, ∀ i < m, ∀ p ∈ V i, p * c a i ∈ F) ∧
    (∀ a < n, ∀ i < m, ∀ p ∈ V i, ∀ b < n, ∀ j < m, ∀ q ∈ V j,
      p * c a i = q * c b j → a = b ∧ i = j ∧ p = q) ∧
    (1 - ε) * #F ≤ n * ∑ i ∈ range m, (#(V i) : ℝ)

theorem Patches.exists_fillsAll (h : Patches G) (K : Finset G) {ε : ℝ} (h0 : 0 < ε) :
    ∃ (m : ℕ) (V : ℕ → Finset G) (S : Finset G) (δ : ℝ), 0 < m ∧
      (∀ i < m, Invariant K ε (V i)) ∧ 0 < δ ∧ FillsAll m V S δ ε := by
  obtain ⟨m, V, hm, hV, S, δ, hδ, hF⟩ := h K ε h0
  let V' : ℕ → Finset G := fun i ↦ if h : i < m then V ⟨i, h⟩ else ∅
  have hV' : ∀ i (h : i < m), V' i = V ⟨i, h⟩ := fun i h ↦ dif_pos h
  refine ⟨m, V', S, δ, hm, fun i hi ↦ ?_, hδ, fun F hFi ↦ ?_⟩
  · rw [hV' i hi]
    exact hV _
  obtain ⟨n, c, hsub, hdis, hcard⟩ := hF F hFi
  let c' : ℕ → ℕ → G := fun a i ↦ if h : a < n ∧ i < m then c ⟨a, h.1⟩ ⟨i, h.2⟩ else 1
  have hc' : ∀ a (ha : a < n) i (hi : i < m), c' a i = c ⟨a, ha⟩ ⟨i, hi⟩ :=
    fun a ha i hi ↦ dif_pos ⟨ha, hi⟩
  have hmem : ∀ a (ha : a < n) i (hi : i < m), ∀ p ∈ V' i,
      p * c' a i ∈ tile (V ⟨i, hi⟩) (c ⟨a, ha⟩ ⟨i, hi⟩) := by
    intro a ha i hi p hp
    rw [hV' i hi] at hp
    rw [hc' a ha i hi, mem_tile, mul_inv_cancel_right]
    exact hp
  refine ⟨n, c', fun a ha i hi p hp ↦ hsub _ _ (hmem a ha i hi p hp), ?_, ?_⟩
  · intro a ha i hi p hp b hb j hj q hq hpq
    have h1 := hmem a ha i hi p hp
    have h2 := hmem b hb j hj q hq
    rw [← hpq] at h2
    have h3 : ((⟨a, ha⟩, ⟨i, hi⟩) : Fin n × Fin m) = (⟨b, hb⟩, ⟨j, hj⟩) := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdis hne) h1 h2
    have hab : a = b := congrArg (fun z : Fin n × Fin m ↦ (z.1 : ℕ)) h3
    have hij : i = j := congrArg (fun z : Fin n × Fin m ↦ (z.2 : ℕ)) h3
    subst hab
    subst hij
    exact ⟨rfl, rfl, mul_right_cancel hpq⟩
  · have hs : ∑ i ∈ range m, (#(V' i) : ℝ) = ∑ i, (#(V i) : ℝ) := by
      rw [Finset.sum_range]
      exact sum_congr rfl fun i _ ↦ congrArg (fun T : Finset G ↦ (#T : ℝ)) (hV' i i.2)
    rw [hs]
    exact hcard

/-! ## Copies of a level in an invariant set -/

/-- Every `(S, δ)`-invariant set `F` contains disjoint copies of `Y`, in which each piece is moved
by one right translation.  A copy counts for `2 ^ k` points; then at most the share `ε` of `F` and
`2 ^ k` more points are left out. -/
def Holds (Y : Finset (ℕ × G)) (k : ℕ) (S : Finset G) (δ ε : ℝ) : Prop :=
  ∀ F, Invariant S δ F → ∃ (q : ℕ) (c : ℕ → ℕ → G),
    (∀ a < q, ∀ x ∈ Y, x.2 * c a x.1 ∈ F) ∧
    (∀ a < q, ∀ x ∈ Y, ∀ b < q, ∀ y ∈ Y, x.2 * c a x.1 = y.2 * c b y.1 → a = b ∧ x = y) ∧
    (1 - ε) * #F ≤ (q + 1) * 2 ^ k

theorem Holds.weaken {Y : Finset (ℕ × G)} {k : ℕ} {S : Finset G} {δ ε ε' : ℝ}
    (h : Holds Y k S δ ε) (hε : ε ≤ ε') : Holds Y k S δ ε' := by
  intro F hF
  obtain ⟨q, c, h1, h2, h3⟩ := h F hF
  exact ⟨q, c, h1, h2, le_trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hε 1) (Nat.cast_nonneg _)) h3⟩

/-- Copies of a patch are put together in groups of `μ`. -/
theorem FillsAll.holds {m : ℕ} {V : ℕ → Finset G} {S : Finset G} {δ ε : ℝ}
    (h : FillsAll m V S δ ε) (hm : 0 < m) {μ k : ℕ} (hμ : 0 < μ)
    (hk : μ * ∑ i ∈ range m, #(V i) ≤ 2 ^ k) :
    Holds (core (μ * m) fun r ↦ V (r % m)) k S δ ε := by
  intro F hF
  obtain ⟨n, c, h1, h2, h3⟩ := h F hF
  have hdiv : ∀ r < μ * m, r / m < μ := fun r hr ↦ (Nat.div_lt_iff_lt_mul hm).2 hr
  have hlt : ∀ a < n / μ, ∀ r < μ * m, a * μ + r / m < n := by
    intro a ha r hr
    have h4 : (a + 1) * μ ≤ n := (Nat.mul_le_mul_right μ ha).trans (Nat.div_mul_le_self n μ)
    rw [Nat.add_one_mul] at h4
    exact lt_of_lt_of_le (Nat.add_lt_add_left (hdiv r hr) (a * μ)) h4
  refine ⟨n / μ, fun a r ↦ c (a * μ + r / m) (r % m), ?_, ?_, ?_⟩
  · intro a ha x hx
    obtain ⟨hx1, hx2⟩ := mem_core.1 hx
    exact h1 _ (hlt a ha x.1 hx1) _ (Nat.mod_lt _ hm) _ hx2
  · intro a ha x hx b hb y hy hxy
    obtain ⟨hx1, hx2⟩ := mem_core.1 hx
    obtain ⟨hy1, hy2⟩ := mem_core.1 hy
    obtain ⟨h4, h5, h6⟩ := h2 _ (hlt a ha x.1 hx1) _ (Nat.mod_lt _ hm) _ hx2
      _ (hlt b hb y.1 hy1) _ (Nat.mod_lt _ hm) _ hy2 hxy
    have h7 : (x.1 / m + a * μ) / μ = (y.1 / m + b * μ) / μ := by
      rw [Nat.add_comm (x.1 / m), Nat.add_comm (y.1 / m), h4]
    rw [Nat.add_mul_div_right _ _ hμ, Nat.add_mul_div_right _ _ hμ, Nat.div_eq_of_lt (hdiv _ hx1),
      Nat.div_eq_of_lt (hdiv _ hy1), Nat.zero_add, Nat.zero_add] at h7
    subst h7
    have h8 : x.1 / m = y.1 / m := Nat.add_left_cancel h4
    have h9 : x.1 = y.1 := by
      rw [← Nat.div_add_mod x.1 m, ← Nat.div_add_mod y.1 m, h8, h5]
    exact ⟨rfl, Prod.ext h9 h6⟩
  · have h4 : ∀ v, μ * v ≤ 2 ^ k → n * v ≤ (n / μ + 1) * 2 ^ k := fun v hv ↦
      calc n * v ≤ μ * (n / μ + 1) * v := Nat.mul_le_mul_right v (Nat.lt_mul_div_succ n hμ).le
        _ = (n / μ + 1) * (μ * v) := by ring
        _ ≤ (n / μ + 1) * 2 ^ k := Nat.mul_le_mul_left _ hv
    refine h3.trans ?_
    exact_mod_cast h4 _ hk

/-- A set of points in invariant pieces that holds in all invariant sets, and has almost `2 ^ k`
points, for a large `k`. -/
theorem Patches.exists_core (h : Patches G) (K : Finset G) {ε : ℝ} (h0 : 0 < ε) (k₀ : ℕ) :
    ∃ (k M : ℕ) (W : ℕ → Finset G) (S : Finset G) (δ : ℝ), k₀ < k ∧ 0 < δ ∧
      (∀ r < M, Invariant K ε (W r)) ∧ (1 - ε) * 2 ^ k ≤ #(core M W) ∧ #(core M W) ≤ 2 ^ k ∧
      Holds (core M W) k S δ ε := by
  obtain ⟨m, V, S, δ, hm, hV, hδ, hF⟩ := h.exists_fillsAll K h0
  obtain ⟨v, hv⟩ : ∃ v, v = ∑ i ∈ range m, #(V i) := ⟨_, rfl⟩
  have hv0 : 0 < v := by
    rw [hv]
    exact sum_pos (fun i hi ↦ (hV i (mem_range.1 hi)).1.card_pos) ⟨0, mem_range.2 hm⟩
  obtain ⟨t, ht⟩ := exists_nat_gt ((v : ℝ) / ε)
  obtain ⟨k, hk0, hvk, htk⟩ : ∃ k, k₀ < k ∧ v ≤ 2 ^ k ∧ t ≤ 2 ^ k :=
    ⟨t + v + k₀ + 1, by omega,
      (show v ≤ t + v + k₀ + 1 by omega).trans Nat.lt_two_pow_self.le,
      (show t ≤ t + v + k₀ + 1 by omega).trans Nat.lt_two_pow_self.le⟩
  have hc : #(core (2 ^ k / v * m) fun r ↦ V (r % m)) = 2 ^ k / v * v := by
    rw [hv]
    exact (card_core _ _).trans (sum_range_mul_mod (fun i ↦ #(V i)) m _)
  refine ⟨k, 2 ^ k / v * m, fun r ↦ V (r % m), S, δ, hk0, hδ,
    fun r _ ↦ hV _ (Nat.mod_lt _ hm), ?_, ?_, hF.holds hm (Nat.div_pos hvk hv0) ?_⟩
  · rw [hc]
    have h1 : 2 ^ k ≤ 2 ^ k / v * v + v := by
      have h2 := Nat.div_add_mod (2 ^ k) v
      rw [Nat.mul_comm] at h2
      calc 2 ^ k = 2 ^ k / v * v + 2 ^ k % v := h2.symm
        _ ≤ 2 ^ k / v * v + v := Nat.add_le_add_left (Nat.mod_lt _ hv0).le _
    have h2 : (2 : ℝ) ^ k ≤ ((2 ^ k / v * v : ℕ) : ℝ) + v := by exact_mod_cast h1
    have h3 : (v : ℝ) < t * ε := (div_lt_iff₀ h0).1 ht
    have h4 : (t : ℝ) ≤ 2 ^ k := by exact_mod_cast htk
    have h5 := mul_le_mul_of_nonneg_right h4 h0.le
    linarith
  · rw [hc]
    exact Nat.div_mul_le_self _ _
  · rw [← hv]
    exact Nat.div_mul_le_self _ _

/-- Only few points leave their piece under `g`. -/
theorem exists_lost {M k : ℕ} {W : ℕ → Finset G} {X : Finset (ℕ × G)} {K : Finset G} {ε : ℝ}
    (hX : #X = 2 ^ k) (hsub : core M W ⊆ X) (hc : (1 - ε) * 2 ^ k ≤ #(core M W)) (h0 : 0 ≤ ε)
    (hW : ∀ r < M, Invariant K ε (W r)) {g : G} (hg : g ∈ K) :
    ∃ T : Finset (ℕ × G), (∀ x ∈ X, (x.1, g * x.2) ∉ X → x ∈ T) ∧ (#T : ℝ) ≤ 2 * ε * 2 ^ k := by
  classical
  refine ⟨(X \ core M W) ∪ core M fun r ↦ {f ∈ W r | g * f ∉ W r}, fun x hx hgx ↦ ?_, ?_⟩
  · by_cases hxc : x ∈ core M W
    · obtain ⟨h1, h2⟩ := mem_core.1 hxc
      exact mem_union_right _ (mem_core.2 ⟨h1, mem_filter.2
        ⟨h2, fun h3 ↦ hgx (hsub (mem_core.2 ⟨h1, h3⟩))⟩⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨hx, hxc⟩)
  · have h1 : (#(core M fun r ↦ {f ∈ W r | g * f ∉ W r}) : ℝ) ≤ ε * #(core M W) := by
      rw [card_core, card_core, Nat.cast_sum, Nat.cast_sum, mul_sum]
      exact sum_le_sum fun r hr ↦ (hW r (mem_range.1 hr)).card_le hg fun f hf ↦ mem_filter.1 hf
    have h2 : (#(X \ core M W) : ℝ) + #(core M W) = 2 ^ k := by
      exact_mod_cast (card_sdiff_add_card_eq_card hsub).trans hX
    have h3 : (#((X \ core M W) ∪ core M fun r ↦ {f ∈ W r | g * f ∉ W r}) : ℝ) ≤
        #(X \ core M W) + #(core M fun r ↦ {f ∈ W r | g * f ∉ W r}) := by
      exact_mod_cast card_union_le _ _
    have h4 : (#(core M W) : ℝ) ≤ 2 ^ k := by exact_mod_cast (card_le_card hsub).trans hX.le
    have h5 := mul_le_mul_of_nonneg_left h4 h0
    linarith

/-! ## From one level to the next -/

/-- Let `e` number a level with `2 ^ k` points, and let `X'` have `2 ^ k'` points and contain
disjoint copies of `Y`, one for each `i ∈ I`, each inside one piece.  Then `X'` can be numbered such
that most copies have the numbers `v + 2 ^ k * j`. -/
theorem exists_step {k k' : ℕ} (hk : k ≤ k') {ε : ℝ} (h0 : 0 ≤ ε) {Y X' : Finset (ℕ × G)}
    {e : ℕ → ℕ × G} (hinj : ∀ v < 2 ^ k, ∀ w < 2 ^ k, e v = e w → v = w)
    (hsurj : ∀ x ∈ Y, ∃ v < 2 ^ k, e v = x) (hY : (1 - ε) * 2 ^ k ≤ #Y) (hX' : #X' = 2 ^ k')
    {I : Finset (ℕ × ℕ)} {c : ℕ × ℕ → ℕ → G}
    (hmem : ∀ i ∈ I, ∀ x ∈ Y, (i.1, x.2 * c i x.1) ∈ X')
    (hdis : ∀ i ∈ I, ∀ x ∈ Y, ∀ j ∈ I, ∀ y ∈ Y, i.1 = j.1 →
      x.2 * c i x.1 = y.2 * c j y.1 → i = j ∧ x = y)
    (hI : (1 - 3 * ε) * 2 ^ k' ≤ #I * 2 ^ k) :
    ∃ (e' : ℕ → ℕ × G) (bad : Finset ℕ), (∀ z < 2 ^ k', e' z ∈ X') ∧
      (∀ z < 2 ^ k', ∀ w < 2 ^ k', e' z = e' w → z = w) ∧
      (∀ x ∈ X', ∃ z < 2 ^ k', e' z = x) ∧ (∀ z ∈ bad, z < 2 ^ k') ∧
      (#bad : ℝ) ≤ 4 * ε * 2 ^ k' ∧
      (∀ z < 2 ^ k', ∀ w < 2 ^ k', z ∉ bad → w ∉ bad → z / 2 ^ k = w / 2 ^ k →
        (e' z).1 = (e' w).1) ∧
      ∀ z < 2 ^ k', ∀ w < 2 ^ k', z ∉ bad → w ∉ bad → z / 2 ^ k = w / 2 ^ k →
        (e (z % 2 ^ k)).1 = (e (w % 2 ^ k)).1 →
        (e' z).2 * ((e' w).2)⁻¹ = (e (z % 2 ^ k)).2 * ((e (w % 2 ^ k)).2)⁻¹ := by
  classical
  obtain ⟨h, hh1, hh2, -, -⟩ := exists_enum (X := I) (M := #I) rfl (A := ∅)
    (u := fun _ ↦ (0, 0)) (by simp) (by simp) (by simp)
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ k' = 2 ^ k * N := pow_dvd_pow 2 hk
  have hNr : (2 : ℝ) ^ k' = 2 ^ k * N := by exact_mod_cast hN
  obtain ⟨g, hgI, hgN, hg⟩ : ∃ g : ℕ, g ≤ #I ∧ g ≤ N ∧ (1 - 3 * ε) * 2 ^ k' ≤ g * 2 ^ k := by
    rcases le_total #I N with h1 | h1
    · exact ⟨#I, le_rfl, h1, hI⟩
    · refine ⟨N, h1, le_rfl, ?_⟩
      have h2 : 0 ≤ ε * (2 ^ k * N) := by positivity
      rw [hNr]
      linarith
  have hlt : ∀ z, z % 2 ^ k < 2 ^ k := fun z ↦ Nat.mod_lt z (Nat.two_pow_pos k)
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, ∀ z, z ∈ A ↔ z < 2 ^ k' ∧ z / 2 ^ k < g ∧ e (z % 2 ^ k) ∈ Y :=
    ⟨{z ∈ range (2 ^ k') | z / 2 ^ k < g ∧ e (z % 2 ^ k) ∈ Y},
      fun z ↦ mem_filter.trans (and_congr_left' mem_range)⟩
  have hAI : ∀ z ∈ A, z / 2 ^ k < #I := fun z hz ↦ ((hA z).1 hz).2.1.trans_le hgI
  let u : ℕ → ℕ × G := fun z ↦
    ((h (z / 2 ^ k)).1, (e (z % 2 ^ k)).2 * c (h (z / 2 ^ k)) (e (z % 2 ^ k)).1)
  have hu : ∀ z ∈ A, ∀ w ∈ A, u z = u w → z = w := by
    intro z hz w hw hzw
    have h5 := congrArg Prod.fst hzw
    have h6 := congrArg Prod.snd hzw
    change (h (z / 2 ^ k)).1 = (h (w / 2 ^ k)).1 at h5
    change (e (z % 2 ^ k)).2 * c (h (z / 2 ^ k)) (e (z % 2 ^ k)).1 =
      (e (w % 2 ^ k)).2 * c (h (w / 2 ^ k)) (e (w % 2 ^ k)).1 at h6
    obtain ⟨h1, h2⟩ := hdis _ (hh1 _ (hAI z hz)) _ ((hA z).1 hz).2.2 _ (hh1 _ (hAI w hw)) _
      ((hA w).1 hw).2.2 h5 h6
    have h3 := hh2 _ (hAI z hz) _ (hAI w hw) h1
    have h4 := hinj _ (hlt z) _ (hlt w) h2
    rw [← Nat.div_add_mod z (2 ^ k), ← Nat.div_add_mod w (2 ^ k), h3, h4]
  obtain ⟨e', h1, h2, h3, h4⟩ := exists_enum hX' (A := A) (fun z hz ↦ ((hA z).1 hz).1) (u := u)
    (fun z hz ↦ hmem _ (hh1 _ (hAI z hz)) _ ((hA z).1 hz).2.2) hu
  have hgood : ∀ z < 2 ^ k', z ∉ range (2 ^ k') \ A → z ∈ A := fun z hz h5 ↦
    by_contra fun h6 ↦ h5 (mem_sdiff.2 ⟨mem_range.2 hz, h6⟩)
  refine ⟨e', range (2 ^ k') \ A, h1, h2, h3, fun z hz ↦ mem_range.1 (mem_sdiff.1 hz).1,
    ?_, ?_, ?_⟩
  · have hdiv : ∀ v < 2 ^ k, ∀ j, (v + j * 2 ^ k) / 2 ^ k = j := fun v hv j ↦ by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hv, Nat.zero_add]
    have hmod : ∀ v < 2 ^ k, ∀ j, (v + j * 2 ^ k) % 2 ^ k = v := fun v hv j ↦ by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    obtain ⟨B, hB⟩ : ∃ B : Finset ℕ, ∀ v, v ∈ B ↔ v < 2 ^ k ∧ e v ∈ Y :=
      ⟨{v ∈ range (2 ^ k) | e v ∈ Y}, fun v ↦ mem_filter.trans (and_congr_left' mem_range)⟩
    have hYB : #Y ≤ #B := by
      refine (card_le_card (t := B.image e) fun x hx ↦ ?_).trans card_image_le
      obtain ⟨v, hv, rfl⟩ := hsurj x hx
      exact mem_image_of_mem e ((hB v).2 ⟨hv, hx⟩)
    have hBA : #(range g ×ˢ B) ≤ #A := by
      refine card_le_card_of_injOn (fun p ↦ p.2 + p.1 * 2 ^ k) (fun p hp ↦ ?_)
        fun p hp q hq hpq ↦ ?_
      · obtain ⟨hp1, hp2⟩ := mem_product.1 (mem_coe.1 hp)
        obtain ⟨hv, hvY⟩ := (hB p.2).1 hp2
        refine mem_coe.2 ((hA (p.2 + p.1 * 2 ^ k)).2 ⟨?_, ?_, ?_⟩)
        · calc p.2 + p.1 * 2 ^ k < 2 ^ k + p.1 * 2 ^ k := Nat.add_lt_add_right hv _
            _ = (p.1 + 1) * 2 ^ k := by ring
            _ ≤ N * 2 ^ k := Nat.mul_le_mul_right _ ((mem_range.1 hp1).trans_le hgN)
            _ = 2 ^ k' := by rw [hN, Nat.mul_comm]
        · rw [hdiv p.2 hv]
          exact mem_range.1 hp1
        · rw [hmod p.2 hv]
          exact hvY
      · have hp1 := ((hB p.2).1 (mem_product.1 (mem_coe.1 hp)).2).1
        have hq1 := ((hB q.2).1 (mem_product.1 (mem_coe.1 hq)).2).1
        exact Prod.ext
          ((hdiv _ hp1 _).symm.trans ((congrArg (· / 2 ^ k) hpq).trans (hdiv _ hq1 _)))
          ((hmod _ hp1 _).symm.trans ((congrArg (· % 2 ^ k) hpq).trans (hmod _ hq1 _)))
    rw [card_product, card_range] at hBA
    have h5 : (g : ℝ) * #Y ≤ #A := by exact_mod_cast (Nat.mul_le_mul_left g hYB).trans hBA
    have h6 : (#(range (2 ^ k') \ A) : ℝ) + #A = 2 ^ k' := by
      have hsub : A ⊆ range (2 ^ k') := fun z hz ↦ mem_range.2 ((hA z).1 hz).1
      exact_mod_cast (card_sdiff_add_card_eq_card hsub).trans (card_range _)
    have h7 : (g : ℝ) * ((1 - ε) * 2 ^ k) ≤ g * #Y :=
      mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg g)
    have h8 : (g : ℝ) * 2 ^ k ≤ 2 ^ k' := by
      rw [hNr, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hgN) (by positivity)
    have h9 := mul_le_mul_of_nonneg_left h8 h0
    linarith
  · intro z hz w hw hzb hwb hzw
    rw [h4 z (hgood z hz hzb), h4 w (hgood w hw hwb)]
    exact congrArg (fun j ↦ (h j).1) hzw
  · intro z hz w hw hzb hwb hzw hp
    rw [h4 z (hgood z hz hzb), h4 w (hgood w hw hwb)]
    change (e (z % 2 ^ k)).2 * c (h (z / 2 ^ k)) (e (z % 2 ^ k)).1 *
      ((e (w % 2 ^ k)).2 * c (h (w / 2 ^ k)) (e (w % 2 ^ k)).1)⁻¹ = _
    rw [hzw, hp, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-! ## Levels -/

/-- The data of one level: the set `X` of its `2 ^ k` points with the numbering `e`, the part `Y`
that consists of whole copies of the patch, and how invariant a set has to be to be filled with
copies of `Y`. -/
structure Level (G : Type) where
  /-- the number of digits -/
  k : ℕ
  /-- all points -/
  X : Finset (ℕ × G)
  /-- the points in copies of the patch -/
  Y : Finset (ℕ × G)
  /-- the numbering -/
  e : ℕ → ℕ × G
  /-- how invariant a set has to be, the elements -/
  S : Finset G
  /-- how invariant a set has to be, the share -/
  δ : ℝ

/-- What we want from a level: at most the share `ε` of its points is not in `Y`, and at most twice
this share leaves its piece under an element of `E`. -/
structure Level.Good (L : Level G) (E : Finset G) (ε : ℝ) : Prop where
  sub : L.Y ⊆ L.X
  mem : ∀ v < 2 ^ L.k, L.e v ∈ L.X
  inj : ∀ v < 2 ^ L.k, ∀ w < 2 ^ L.k, L.e v = L.e w → v = w
  surj : ∀ x ∈ L.X, ∃ v < 2 ^ L.k, L.e v = x
  card : (1 - ε) * 2 ^ L.k ≤ #L.Y
  pos : 0 < L.δ
  holds : Holds L.Y L.k L.S L.δ ε
  lost : ∀ g ∈ E, ∃ T : Finset (ℕ × G),
    (∀ x ∈ L.X, (x.1, g * x.2) ∉ L.X → x ∈ T) ∧ (#T : ℝ) ≤ 2 * ε * 2 ^ L.k

/-- What we want from two successive levels. -/
structure Level.Next (L L' : Level G) (ε : ℝ) (bad : Finset ℕ) : Prop where
  lt : L.k < L'.k
  bad_lt : ∀ z ∈ bad, z < 2 ^ L'.k
  card_bad : (#bad : ℝ) ≤ 4 * ε * 2 ^ L'.k
  same_piece : ∀ z < 2 ^ L'.k, ∀ w < 2 ^ L'.k, z ∉ bad → w ∉ bad →
    z / 2 ^ L.k = w / 2 ^ L.k → (L'.e z).1 = (L'.e w).1
  ratio : ∀ z < 2 ^ L'.k, ∀ w < 2 ^ L'.k, z ∉ bad → w ∉ bad → z / 2 ^ L.k = w / 2 ^ L.k →
    (L.e (z % 2 ^ L.k)).1 = (L.e (w % 2 ^ L.k)).1 →
    (L'.e z).2 * ((L'.e w).2)⁻¹ = (L.e (z % 2 ^ L.k)).2 * ((L.e (w % 2 ^ L.k)).2)⁻¹

theorem Patches.exists_first (h : Patches G) (E : Finset G) {ε : ℝ} (h0 : 0 < ε) :
    ∃ L : Level G, L.Good E ε := by
  obtain ⟨k, M, W, S, δ, -, hδ, hW, h1, h2, hH⟩ := h.exists_core E h0 0
  obtain ⟨X, hX, hXc⟩ := Infinite.exists_superset_card_eq (core M W) (2 ^ k) h2
  obtain ⟨e, he1, he2, he3, -⟩ := exists_enum hXc (A := ∅) (u := fun _ ↦ (0, 1))
    (by simp) (by simp) (by simp)
  exact ⟨⟨k, X, core M W, e, S, δ⟩, hX, he1, he2, he3, h1, hδ, hH,
    fun g hg ↦ exists_lost hXc hX h1 h0.le hW hg⟩

theorem Level.Good.exists_next [Infinite G] {L : Level G} {E : Finset G} {ε : ℝ}
    (hL : L.Good E ε) (h : Patches G) (h0 : 0 < ε) (E' : Finset G) {ε' : ℝ} (h0' : 0 < ε')
    (hε : ε' ≤ ε) : ∃ L' : Level G, L'.Good E' ε' ∧ ∃ bad, L.Next L' ε bad := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ L.k / ε)
  obtain ⟨B, hB⟩ := Infinite.exists_subset_card_eq G n
  obtain ⟨K, hK1, hK2, hK3⟩ : ∃ K : Finset G, E' ⊆ K ∧ L.S ⊆ K ∧ n ≤ #K :=
    ⟨E' ∪ L.S ∪ B, subset_union_left.trans subset_union_left,
      subset_union_right.trans subset_union_left, hB.ge.trans (card_le_card subset_union_right)⟩
  obtain ⟨η, hη0, hη1, hη2, hη3⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε' ∧ η ≤ L.δ ∧ #K * η < 1 := by
    have h1 : (0 : ℝ) < #K + 1 := by positivity
    refine ⟨min (min ε' L.δ) (1 / (#K + 1)), lt_min (lt_min h0' hL.pos) (one_div_pos.2 h1),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    calc (#K : ℝ) * min (min ε' L.δ) (1 / (#K + 1)) ≤ #K * (1 / (#K + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ < 1 := by
        rw [mul_one_div, div_lt_one h1]
        exact lt_add_one _
  obtain ⟨k', M, W, S', δ', hk, hδ', hW, h1, h2, hH⟩ := h.exists_core K hη0 L.k
  have hc : (1 - ε') * 2 ^ k' ≤ #(core M W) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hη1 1) (by positivity)).trans h1
  have hbig : ∀ r < M, (2 : ℝ) ^ L.k ≤ ε * #(W r) := by
    intro r hr
    have h3 : (n : ℝ) ≤ #(W r) := Nat.cast_le.2 (hK3.trans ((hW r hr).card_le_card hη3))
    have h4 := mul_le_mul_of_nonneg_right h3 h0.le
    have h5 := (div_lt_iff₀ h0).1 hn
    linarith
  have hq := fun (r : ℕ) (hr : r < M) ↦ hL.holds (W r) ((hW r hr).mono hK2 hη2)
  choose! q c hq1 hq2 hq3 using hq
  obtain ⟨X, hX, hXc⟩ := Infinite.exists_superset_card_eq (core M W) (2 ^ k') h2
  have hm : ∀ i ∈ core M fun r ↦ range (q r), ∀ x ∈ L.Y, (i.1, x.2 * c i.1 i.2 x.1) ∈ X := by
    intro i hi x hx
    obtain ⟨hi1, hi2⟩ := mem_core.1 hi
    exact hX (mem_core.2 ⟨hi1, hq1 i.1 hi1 i.2 (mem_range.1 hi2) x hx⟩)
  have hd : ∀ i ∈ core M fun r ↦ range (q r), ∀ x ∈ L.Y, ∀ j ∈ core M fun r ↦ range (q r),
      ∀ y ∈ L.Y, i.1 = j.1 → x.2 * c i.1 i.2 x.1 = y.2 * c j.1 j.2 y.1 → i = j ∧ x = y := by
    rintro ⟨r, a⟩ hi x hx ⟨s, b⟩ hj y hy hrs hxy
    obtain ⟨hi1, hi2⟩ := mem_core.1 hi
    obtain ⟨-, hj2⟩ := mem_core.1 hj
    obtain rfl : r = s := hrs
    obtain ⟨hab, hxy'⟩ :=
      hq2 _ hi1 a (mem_range.1 hi2) x hx b (mem_range.1 hj2) y hy hxy
    exact ⟨Prod.ext rfl hab, hxy'⟩
  have hI : (1 - 3 * ε) * 2 ^ k' ≤ #(core M fun r ↦ range (q r)) * 2 ^ L.k := by
    have h3 : (1 - 2 * ε) * #(core M W) ≤ #(core M fun r ↦ range (q r)) * 2 ^ L.k := by
      rw [card_core, card_core, Nat.cast_sum, Nat.cast_sum, mul_sum, sum_mul]
      refine sum_le_sum fun r hr ↦ ?_
      rw [card_range]
      have h4 := hq3 r (mem_range.1 hr)
      have h5 := hbig r (mem_range.1 hr)
      linarith
    have h4 : (#(core M W) : ℝ) ≤ 2 ^ k' := by exact_mod_cast h2
    have h5 := mul_le_mul_of_nonneg_left h4 h0.le
    have h6 : ε' * (2 : ℝ) ^ k' ≤ ε * 2 ^ k' := mul_le_mul_of_nonneg_right hε (by positivity)
    linarith
  obtain ⟨e', bad, b1, b2, b3, b4, b5, b6, b7⟩ := exists_step hk.le h0.le hL.inj
    (fun x hx ↦ hL.surj x (hL.sub hx)) hL.card hXc (c := fun i ↦ c i.1 i.2) hm hd hI
  exact ⟨⟨k', X, core M W, e', S', δ'⟩, ⟨hX, b1, b2, b3, hc, hδ', hH.weaken hη1, fun g hg ↦
    exists_lost hXc hX hc h0'.le (fun r hr ↦ (hW r hr).mono hK1 hη1) hg⟩,
    bad, ⟨hk, b4, b5, b6, b7⟩⟩

/-! ## The tower -/

/-- A countable infinite group with patches that fill invariant sets has a tower. -/
theorem nonempty_tower_of_patches [Countable G] [Infinite G] (h : Patches G) :
    Nonempty (FolnerTower G) := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat G
  have hpos : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n ↦ by positivity
  obtain ⟨s, hs, hn⟩ := exists_dependent_seq
    (P := fun n (L : Level G) ↦ L.Good ((range (n + 1)).image f) ((1 / 2 : ℝ) ^ n))
    (R := fun n (L L' : Level G) ↦ ∃ bad, L.Next L' ((1 / 2 : ℝ) ^ n) bad)
    (h.exists_first _ (hpos 0))
    (fun n _ hL ↦ hL.exists_next h (hpos n) _ (hpos (n + 1))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)))
  have hs' : ∀ n, (s n).Good ((range (n + 1)).image f) ((1 / 2 : ℝ) ^ n) := hs
  have hn' : ∀ n, ∃ bad, (s n).Next (s (n + 1)) ((1 / 2 : ℝ) ^ n) bad := hn
  choose bad hbad using hn'
  refine ⟨{
    k := fun n ↦ (s n).k
    piece := fun n v ↦ ((s n).e v).1
    place := fun n v ↦ ((s n).e v).2
    bad := bad
    strictMono_k := strictMono_nat_of_lt_succ fun n ↦ (hbad n).lt
    inj := fun n v hv w hw h1 h2 ↦ (hs' n).inj v hv w hw (Prod.ext h1 h2)
    bad_lt := fun n ↦ (hbad n).bad_lt
    card_bad := fun n ↦ (hbad n).card_bad
    same_piece := fun n ↦ (hbad n).same_piece
    ratio := fun n ↦ (hbad n).ratio
    move := ?_ }⟩
  intro g
  obtain ⟨i, rfl⟩ := hf g
  refine eventually_atTop.2 ⟨i, fun n hin ↦ ?_⟩
  obtain ⟨T, hT1, hT2⟩ :=
    (hs' n).lost (f i) (mem_image_of_mem f (mem_range.2 (Nat.lt_succ_of_le hin)))
  refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (s n).e (fun v hv ↦ ?_)
    fun v hv w hw hvw ↦ ?_)) hT2
  · obtain ⟨hv1, hv2⟩ := mem_filter.1 (mem_coe.1 hv)
    refine mem_coe.2 (hT1 _ ((hs' n).mem v (mem_range.1 hv1)) fun h1 ↦ hv2 ?_)
    obtain ⟨w, hw, hwe⟩ := (hs' n).surj _ h1
    have h2 := congrArg Prod.fst hwe
    have h3 := congrArg Prod.snd hwe
    exact ⟨w, hw, h2, h3⟩
  · exact (hs' n).inj v (mem_range.1 (mem_filter.1 (mem_coe.1 hv)).1) w
      (mem_range.1 (mem_filter.1 (mem_coe.1 hw)).1) hvw

end NoQuantitativeDye
