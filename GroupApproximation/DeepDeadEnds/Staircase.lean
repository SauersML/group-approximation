import GroupApproximation.DeepDeadEnds.WordLength

/-!
# Retreat depth can be half of the length

**The printed question.** J. Brieussel, A. Gournay, *Connectedness of spheres in Cayley graphs*,
https://arxiv.org/abs/1606.02506 (Algebra Discrete Math. 26, 2018), Question 9.3, verbatim:

> Can the ratio `rd(x)/|x|` be arbitrarily close to `1/2`?

The paper recalls that `rd(x) ≤ |x|/2` always holds, and that in the known examples the ratio is at
most `1/4`. The definitions are those of `Defs.lean`.

**The answer** is yes, by a very simple example, in which the ratio is `1/2`. Put `n + 1` lamps on
a ring, and let a walker go up and down an endless staircase that winds around the ring. To switch
on all lamps and come back takes `2n` steps. But whoever is `n` steps up or down has passed every
lamp, so there every pattern of lamps costs `n` steps only. Every way to infinity leads through such
a place.

**What it does not say.** The group changes with `n`. For one group with ratios tending to `1/2`,
which is a harder question, see Gapinski, Horak, Weber, Involve 9 (2016), p. 372.
-/

namespace DeadEnds

open SimpleGraph

/-- Question 9.3: there are an infinite group, a finite generating set and an element `x`, as long
as one likes, for which `rd(x)/|x|` is as close to `1/2` as one likes. -/
def RetreatRatioCanBeNearHalf : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ (G : Type) (_ : Group G) (S : Finset G) (x : G), Infinite G ∧
    Subgroup.closure (S : Set G) = ⊤ ∧ L ≤ wordLength (S : Set G) x ∧ 0 < wordLength (S : Set G) x ∧
      |(retreatDepth (S : Set G) x : ℝ) / wordLength (S : Set G) x - 1 / 2| < ε

/-- Lamps on a ring of `n + 1` places, and a walker on the integers. -/
@[ext]
structure Stair (n : ℕ) where
  /-- The state of the lamps. -/
  lamp : ZMod (n + 1) → ZMod 2
  /-- The position of the walker. -/
  pos : ℤ

namespace Stair

variable {n : ℕ}

instance : Mul (Stair n) :=
  ⟨fun a b => ⟨fun c => a.lamp c + b.lamp (c - (a.pos : ZMod (n + 1))), a.pos + b.pos⟩⟩

instance : One (Stair n) := ⟨⟨fun _ => 0, 0⟩⟩

instance : Inv (Stair n) := ⟨fun a => ⟨fun c => a.lamp (c + (a.pos : ZMod (n + 1))), -a.pos⟩⟩

instance : Group (Stair n) := Group.ofLeftAxioms
  (fun a b d => by
    refine Stair.ext (funext fun c => ?_) (add_assoc _ _ _)
    change a.lamp c + b.lamp (c - (a.pos : ZMod (n + 1))) +
        d.lamp (c - ((a.pos + b.pos : ℤ) : ZMod (n + 1))) =
      a.lamp c + (b.lamp (c - (a.pos : ZMod (n + 1))) +
        d.lamp (c - (a.pos : ZMod (n + 1)) - (b.pos : ZMod (n + 1))))
    rw [Int.cast_add, sub_sub, add_assoc])
  (fun a => by
    refine Stair.ext (funext fun c => ?_) (zero_add _)
    change 0 + a.lamp (c - ((0 : ℤ) : ZMod (n + 1))) = a.lamp c
    rw [Int.cast_zero, sub_zero, zero_add])
  (fun a => by
    refine Stair.ext (funext fun c => ?_) (neg_add_cancel _)
    change a.lamp (c + (a.pos : ZMod (n + 1))) +
      a.lamp (c - ((-a.pos : ℤ) : ZMod (n + 1))) = 0
    rw [Int.cast_neg, sub_neg_eq_add]
    exact CharTwo.add_self_eq_zero _)

lemma lamp_mul (a b : Stair n) (c : ZMod (n + 1)) :
    (a * b).lamp c = a.lamp c + b.lamp (c - (a.pos : ZMod (n + 1))) := rfl

lemma pos_mul (a b : Stair n) : (a * b).pos = a.pos + b.pos := rfl

/-- One step in the direction `e`, with a switch before and a switch after the step. -/
def step (i j : ZMod 2) (e : ℤ) : Stair n :=
  ⟨fun c => (if c = 0 then i else 0) + if c = (e : ZMod (n + 1)) then j else 0, e⟩

lemma lamp_step (i j : ZMod 2) (e : ℤ) (c : ZMod (n + 1)) : (step i j e : Stair n).lamp c =
    (if c = 0 then i else 0) + if c = (e : ZMod (n + 1)) then j else 0 := rfl

lemma step_zero (e : ℤ) : (step 0 0 e : Stair n) = ⟨fun _ => 0, e⟩ := by
  refine Stair.ext (funext fun c => ?_) rfl
  rw [lamp_step, ite_self, ite_self, add_zero]

open Classical in
/-- The generators: a step up or down, with a switch before and a switch after it. -/
noncomputable def gens (n : ℕ) : Finset (Stair n) :=
  (Finset.univ : Finset (ZMod 2 × ZMod 2 × Bool)).image
    fun q => step q.1 q.2.1 (if q.2.2 then 1 else -1)

lemma step_mem (i j : ZMod 2) {e : ℤ} (he : e = 1 ∨ e = -1) :
    (step i j e : Stair n) ∈ (gens n : Set (Stair n)) := by
  classical
  rw [Finset.mem_coe, gens, Finset.mem_image]
  rcases he with rfl | rfl
  · exact ⟨(i, j, true), Finset.mem_univ _, rfl⟩
  · exact ⟨(i, j, false), Finset.mem_univ _, rfl⟩

/-- A generator or its inverse makes one step, and changes only the lamps at both ends of it. -/
lemma of_isLetter {s : Stair n} (h : IsLetter (gens n : Set (Stair n)) s) :
    (s.pos = 1 ∨ s.pos = -1) ∧
      ∀ c, s.lamp c ≠ 0 → c = 0 ∨ c = (s.pos : ZMod (n + 1)) := by
  have key : ∀ t : Stair n, t ∈ (gens n : Set (Stair n)) → (t.pos = 1 ∨ t.pos = -1) ∧
      ∀ c, t.lamp c ≠ 0 → c = 0 ∨ c = (t.pos : ZMod (n + 1)) := by
    classical
    intro t ht
    rw [Finset.mem_coe, gens, Finset.mem_image] at ht
    obtain ⟨⟨i, j, b⟩, -, ht⟩ := ht
    obtain ⟨e, he, rfl⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ step i j e = t := by
      cases b
      · exact ⟨-1, Or.inr rfl, ht⟩
      · exact ⟨1, Or.inl rfl, ht⟩
    refine ⟨he, fun c hc => ?_⟩
    by_contra h
    rw [not_or] at h
    have h2 : ¬ c = (e : ZMod (n + 1)) := h.2
    exact hc (by rw [lamp_step, if_neg h.1, if_neg h2, add_zero])
  rcases h with h | h
  · exact key s h
  · obtain ⟨h1, h2⟩ := key s⁻¹ h
    have h3 : (s⁻¹).pos = -s.pos := rfl
    rw [h3] at h1 h2
    refine ⟨by omega, fun c hc => ?_⟩
    have h4 : (s⁻¹).lamp (c - (s.pos : ZMod (n + 1))) = s.lamp c := by
      change s.lamp (c - (s.pos : ZMod (n + 1)) + (s.pos : ZMod (n + 1))) = s.lamp c
      rw [sub_add_cancel]
    rcases h2 (c - (s.pos : ZMod (n + 1))) (by rwa [h4]) with h5 | h5
    · exact Or.inr (sub_eq_zero.1 h5)
    · left
      rw [Int.cast_neg] at h5
      have h6 : c = -(s.pos : ZMod (n + 1)) + (s.pos : ZMod (n + 1)) := by
        rw [← h5, sub_add_cancel]
      rwa [neg_add_cancel] at h6

/-- Someone who goes `m` steps in one direction can set all lamps on the way. -/
lemma exists_straight (hn : 1 ≤ n) {e : ℤ} (he : e = 1 ∨ e = -1) : ∀ m : ℕ,
    ∀ f : ZMod (n + 1) → ZMod 2,
      (∀ c, f c ≠ 0 → ∃ i : ℕ, i ≤ m + 1 ∧ c = ((e * i : ℤ) : ZMod (n + 1))) →
      ∃ l : List (Stair n), (∀ s ∈ l, IsLetter (gens n : Set (Stair n)) s) ∧
        l.length = m + 1 ∧ l.prod = ⟨f, e * (m + 1 : ℕ)⟩ := by
  intro m
  induction m with
  | zero =>
    intro f hf
    refine ⟨[step (f 0) (f e) e], ?_, rfl, ?_⟩
    · intro s hs
      rw [List.mem_singleton.1 hs]
      exact Or.inl (step_mem _ _ he)
    · rw [List.prod_singleton]
      refine Stair.ext (funext fun c => ?_) (by change e = e * ((0 + 1 : ℕ) : ℤ); simp)
      change (if c = 0 then f 0 else 0) + (if c = (e : ZMod (n + 1)) then f e else 0) = f c
      have h01 : (0 : ZMod (n + 1)) ≠ (e : ZMod (n + 1)) := by
        have h1 : (1 : ZMod (n + 1)) ≠ 0 := by
          haveI : Fact (1 < n + 1) := ⟨by omega⟩
          exact one_ne_zero
        rcases he with rfl | rfl
        · rw [Int.cast_one]
          exact h1.symm
        · rw [Int.cast_neg, Int.cast_one]
          exact (neg_ne_zero.2 h1).symm
      by_cases hc : c = 0
      · rw [if_pos hc, hc, if_neg h01, add_zero]
      · by_cases hc1 : c = (e : ZMod (n + 1))
        · rw [if_neg hc, if_pos hc1, hc1, zero_add]
        · rw [if_neg hc, if_neg hc1, add_zero]
          by_contra h
          obtain ⟨i, hi, hic⟩ := hf c (Ne.symm h)
          have h2 : i = 0 ∨ i = 1 := by omega
          rcases h2 with rfl | rfl
          · exact hc (by rw [hic]; simp)
          · exact hc1 (by rw [hic]; simp)
  | succ m ih =>
    intro f hf
    obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ZMod (n + 1), c₁ = ((e * (m + 1 + 1 : ℕ) : ℤ) : ZMod (n + 1)) :=
      ⟨_, rfl⟩
    obtain ⟨l, h1, h2, h3⟩ := ih (fun c => if c = c₁ then 0 else f c) (by
      intro c hc
      by_cases hcc : c = c₁
      · exact absurd (if_pos hcc) hc
      · rw [if_neg hcc] at hc
        obtain ⟨i, hi, hic⟩ := hf c hc
        have hi2 : i ≠ m + 1 + 1 := by
          intro h
          exact hcc (by rw [hic, hc₁, h])
        exact ⟨i, by omega, hic⟩)
    refine ⟨l ++ [step 0 (f c₁) e], ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact h1 s hs
      · rw [List.mem_singleton.1 hs]
        exact Or.inl (step_mem _ _ he)
    · rw [List.length_append, h2, List.length_singleton]
    · rw [List.prod_append, h3, List.prod_singleton]
      refine Stair.ext (funext fun c => ?_) ?_
      · change (if c = c₁ then 0 else f c) +
          ((if c - ((e * (m + 1 : ℕ) : ℤ) : ZMod (n + 1)) = 0 then 0 else 0) +
            if c - ((e * (m + 1 : ℕ) : ℤ) : ZMod (n + 1)) = (e : ZMod (n + 1)) then f c₁ else 0) =
          f c
        have h4 : c - ((e * (m + 1 : ℕ) : ℤ) : ZMod (n + 1)) = (e : ZMod (n + 1)) ↔ c = c₁ := by
          rw [sub_eq_iff_eq_add, hc₁]
          have h5 : (e : ZMod (n + 1)) + ((e * (m + 1 : ℕ) : ℤ) : ZMod (n + 1)) =
              ((e * (m + 1 + 1 : ℕ) : ℤ) : ZMod (n + 1)) := by
            push_cast
            ring
          rw [h5]
        by_cases hcc : c = c₁
        · rw [if_pos hcc, if_pos (h4.2 hcc), ite_self, zero_add, zero_add, hcc]
        · rw [if_neg hcc, if_neg (fun h => hcc (h4.1 h)), ite_self, add_zero, add_zero]
      · change e * (m + 1 : ℕ) + e = e * (m + 1 + 1 : ℕ)
        push_cast
        ring

/-- At the position `n` or `-n` every pattern of lamps can be reached with `n` steps. -/
lemma exists_exit (hn : 1 ≤ n) {e : ℤ} (he : e = 1 ∨ e = -1) (f : ZMod (n + 1) → ZMod 2) :
    ∃ l : List (Stair n), (∀ s ∈ l, IsLetter (gens n : Set (Stair n)) s) ∧
      l.length = n ∧ l.prod = ⟨f, e * (n : ℕ)⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine exists_straight hn he m f fun c _ => ?_
  rcases he with rfl | rfl
  · refine ⟨c.val, Nat.le_of_lt_succ (ZMod.val_lt c), ?_⟩
    rw [one_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  · refine ⟨(-c).val, Nat.le_of_lt_succ (ZMod.val_lt (-c)), ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_neg, Int.cast_one,
      neg_mul_neg, one_mul]

lemma closure_gens (hn : 1 ≤ n) : Subgroup.closure (gens n : Set (Stair n)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨f, k⟩ -
  obtain ⟨l, h1, -, h3⟩ := exists_exit hn (Or.inl rfl) f
  have h4 : (⟨f, 1 * (n : ℕ)⟩ : Stair n) ∈ Subgroup.closure (gens n : Set (Stair n)) := by
    rw [← h3]
    refine Subgroup.list_prod_mem _ fun s hs => ?_
    rcases h1 s hs with h | h
    · exact Subgroup.subset_closure h
    · exact inv_mem_iff.1 (Subgroup.subset_closure h)
  have hm : ∀ a b : ℤ, (⟨fun _ => 0, a⟩ : Stair n) * ⟨fun _ => 0, b⟩ = ⟨fun _ => 0, a + b⟩ :=
    fun a b => Stair.ext (funext fun _ => add_zero _) rfl
  have h5 : ∀ k : ℤ, (⟨fun _ => 0, k⟩ : Stair n) ∈
      Subgroup.closure (gens n : Set (Stair n)) := by
    intro k
    induction k using Int.induction_on with
    | zero => exact Subgroup.one_mem _
    | succ i ih =>
      rw [← hm]
      refine Subgroup.mul_mem _ ih (Subgroup.subset_closure ?_)
      rw [← step_zero]
      exact step_mem _ _ (Or.inl rfl)
    | pred i ih =>
      rw [sub_eq_add_neg, ← hm]
      refine Subgroup.mul_mem _ ih (Subgroup.subset_closure ?_)
      rw [← step_zero]
      exact step_mem _ _ (Or.inr rfl)
  have h6 : (⟨f, k⟩ : Stair n) = ⟨f, 1 * (n : ℕ)⟩ * ⟨fun _ => 0, k - 1 * (n : ℕ)⟩ :=
    Stair.ext (funext fun _ => (add_zero _).symm) (add_sub_cancel _ _).symm
  rw [h6]
  exact Subgroup.mul_mem _ h4 (h5 _)

/-- A walk from `0` to `k` that visits exactly the places from `-p` to `q` has length at least
`2 (p + q) - |k|`, and only the lamps at these places can be on. -/
lemma exists_range : ∀ l : List (Stair n), (∀ s ∈ l, IsLetter (gens n : Set (Stair n)) s) →
    ∃ p q : ℤ, 0 ≤ p ∧ 0 ≤ q ∧ -p ≤ l.prod.pos ∧ l.prod.pos ≤ q ∧
      2 * (p + q) ≤ l.length + |l.prod.pos| ∧
      ∀ c, l.prod.lamp c ≠ 0 → ∃ m : ℤ, -p ≤ m ∧ m ≤ q ∧ c = (m : ZMod (n + 1))
  | [], _ => by
    have h : ([] : List (Stair n)).prod.pos = 0 := rfl
    refine ⟨0, 0, le_rfl, le_rfl, by omega, by omega, ?_, fun c hc => absurd rfl hc⟩
    rw [h, abs_zero]
    omega
  | s :: l, hl => by
    obtain ⟨p, q, hp, hq, h1, h2, h3, h4⟩ :=
      exists_range l fun t ht => hl t (List.mem_cons_of_mem s ht)
    obtain ⟨h5, h6⟩ := of_isLetter (hl s List.mem_cons_self)
    have hpos : (s :: l).prod.pos = s.pos + l.prod.pos := by
      rw [List.prod_cons, pos_mul]
    have hlamp : ∀ c, (s :: l).prod.lamp c ≠ 0 → (c = 0 ∨ c = (s.pos : ZMod (n + 1))) ∨
        ∃ m : ℤ, -p ≤ m ∧ m ≤ q ∧ c = ((s.pos + m : ℤ) : ZMod (n + 1)) := by
      intro c hc
      by_cases h7 : s.lamp c = 0
      · right
        have h8 : l.prod.lamp (c - (s.pos : ZMod (n + 1))) ≠ 0 := by
          intro h8
          refine hc ?_
          rw [List.prod_cons, lamp_mul, h7, h8, add_zero]
        obtain ⟨m, hm1, hm2, hm3⟩ := h4 _ h8
        refine ⟨m, hm1, hm2, ?_⟩
        rw [Int.cast_add, ← hm3, add_sub_cancel]
      · exact Or.inl (h6 c h7)
    rw [hpos, List.length_cons]
    have habs1 := abs_cases l.prod.pos
    have habs2 := abs_cases (s.pos + l.prod.pos)
    rcases h5 with h5 | h5
    · refine ⟨max 0 (p - 1), q + 1, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · push_cast
        omega
      · intro c hc
        rcases hlamp c hc with (h | h) | ⟨m, hm1, hm2, hm3⟩
        · exact ⟨0, by omega, by omega, by rw [h, Int.cast_zero]⟩
        · exact ⟨s.pos, by omega, by omega, h⟩
        · exact ⟨s.pos + m, by omega, by omega, hm3⟩
    · refine ⟨p + 1, max 0 (q - 1), by omega, by omega, by omega, by omega, ?_, ?_⟩
      · push_cast
        omega
      · intro c hc
        rcases hlamp c hc with (h | h) | ⟨m, hm1, hm2, hm3⟩
        · exact ⟨0, by omega, by omega, by rw [h, Int.cast_zero]⟩
        · exact ⟨s.pos, by omega, by omega, h⟩
        · exact ⟨s.pos + m, by omega, by omega, hm3⟩

/-- If all lamps are on, the walk has seen all places. -/
lemma le_of_all_on {p q : ℤ}
    (h : ∀ c : ZMod (n + 1), ∃ m : ℤ, -p ≤ m ∧ m ≤ q ∧ c = (m : ZMod (n + 1))) :
    (n : ℤ) ≤ p + q := by
  classical
  have h1 : (Finset.univ : Finset (ZMod (n + 1))) ⊆
      (Finset.Icc (-p) q).image fun m : ℤ => (m : ZMod (n + 1)) := by
    intro c _
    obtain ⟨m, h2, h3, h4⟩ := h c
    exact Finset.mem_image.2 ⟨m, Finset.mem_Icc.2 ⟨h2, h3⟩, h4.symm⟩
  have h5 := (Finset.card_le_card h1).trans Finset.card_image_le
  rw [Finset.card_univ, ZMod.card, Int.card_Icc] at h5
  omega

/-- All lamps are on, and the walker is at `k`. -/
def allOn (k : ℤ) : Stair n := ⟨fun _ => 1, k⟩

lemma length_allOn (hn : 1 ≤ n) (k : ℤ) :
    (n : ℤ) ≤ wordLength (gens n : Set (Stair n)) (allOn k) ∧
      2 * (n : ℤ) ≤ wordLength (gens n : Set (Stair n)) (allOn k) + |k| := by
  obtain ⟨l, h1, h2, h3⟩ := exists_geodesic (closure_gens hn) (allOn k)
  obtain ⟨p, q, hp, hq, h4, h5, h6, h7⟩ := exists_range l h1
  rw [h2] at h4 h5 h6 h7
  have h8 : (allOn k : Stair n).pos = k := rfl
  rw [h8] at h4 h5 h6
  have h9 := le_of_all_on fun c => h7 c one_ne_zero
  have h10 := abs_cases k
  rw [← h3]
  constructor <;> omega

instance : Infinite (Stair n) :=
  Infinite.of_surjective (fun a : Stair n => a.pos) fun k => ⟨⟨fun _ => 0, k⟩, rfl⟩

lemma wordLength_allOn_zero (hn : 1 ≤ n) :
    wordLength (gens n : Set (Stair n)) (allOn 0) = 2 * n := by
  have h1 := (length_allOn hn 0).2
  obtain ⟨l, h2, h3, h4⟩ := exists_exit hn (Or.inl rfl) fun _ => 1
  obtain ⟨m, h5, h6, h7⟩ := exists_exit hn (Or.inr rfl) fun _ => 0
  have h8 : (l ++ m).prod = allOn 0 := by
    rw [List.prod_append, h4, h7]
    refine Stair.ext (funext fun _ => add_zero _) ?_
    change 1 * (n : ℤ) + -1 * (n : ℤ) = 0
    ring
  have h9 : wordLength (gens n : Set (Stair n)) (l ++ m).prod ≤ (l ++ m).length := by
    refine wordLength_prod_le fun s hs => ?_
    rcases List.mem_append.1 hs with hs | hs
    · exact h2 s hs
    · exact h5 s hs
  rw [h8, List.length_append, h3, h6] at h9
  rw [abs_zero] at h1
  omega

/-- The element with all lamps on has retreat depth `n`. -/
theorem retreatDepth_allOn (hn : 1 ≤ n) :
    retreatDepth (gens n : Set (Stair n)) (allOn 0) = n := by
  have hlen := wordLength_allOn_zero hn
  refine le_antisymm (Nat.sInf_le ?_) ?_
  · -- walking up with all lamps on
    change InInfiniteComponent (gens n : Set (Stair n)) (ball (gens n : Set (Stair n))
      ((wordLength (gens n : Set (Stair n)) (allOn 0) : ℤ) - (n : ℕ) - 1))ᶜ (allOn 0)
    generalize hA : (ball (gens n : Set (Stair n))
      ((wordLength (gens n : Set (Stair n)) (allOn 0) : ℤ) - (n : ℕ) - 1))ᶜ = A
    have h1 : ∀ k : ℤ, (allOn k : Stair n) ∈ A := by
      intro k
      rw [← hA]
      refine (Set.mem_compl_iff _ _).2 fun h2 => ?_
      have h3 : (wordLength (gens n : Set (Stair n)) (allOn k) : ℤ) ≤
        (wordLength (gens n : Set (Stair n)) (allOn 0) : ℤ) - (n : ℕ) - 1 := h2
      have h4 := (length_allOn hn k).1
      omega
    have h2 : ∀ k : ℕ, ((mulCayley (gens n : Set (Stair n))).induce A).Reachable
        ⟨allOn (k : ℤ), h1 k⟩ ⟨allOn 0, h1 0⟩ := by
      intro k
      induction k with
      | zero => exact Reachable.refl _
      | succ k ih =>
        refine Reachable.trans (Adj.reachable (Adj.symm ?_)) ih
        have h3 : (allOn ((k + 1 : ℕ) : ℤ) : Stair n) = allOn (k : ℤ) * step 0 0 1 := by
          rw [step_zero]
          exact Stair.ext (funext fun _ => (add_zero (1 : ZMod 2)).symm) (Nat.cast_succ k)
        have h4 : (step 0 0 1 : Stair n) ≠ 1 := by
          intro h4
          have h5 : (1 : ℤ) = 0 := congrArg Stair.pos h4
          omega
        refine induce_adj.2 ?_
        change (mulCayley (gens n : Set (Stair n))).Adj (allOn (k : ℤ)) (allOn ((k + 1 : ℕ) : ℤ))
        rw [h3]
        exact adj_mul (Or.inl (step_mem _ _ (Or.inl rfl))) h4
    refine ⟨h1 0, Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => (⟨allOn (k : ℤ), h1 k⟩ : A)) ?_ ?_⟩
    · intro k m hkm
      have h3 : ((k : ℤ)) = m := congrArg (fun a : A => a.1.pos) hkm
      exact_mod_cast h3
    · intro k
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact h2 k
  · -- the region between `-n` and `n`
    by_contra hlt
    rw [not_le] at hlt
    have h1 := inInfiniteComponent_retreatDepth (closure_gens hn) (allOn 0)
    refine not_inInfiniteComponent (X := {a : Stair n | |a.pos| < n}) ?_ ?_ ?_ h1
    · have h2 : ((Set.univ : Set (ZMod (n + 1) → ZMod 2)) ×ˢ Set.Icc (-n : ℤ) n).Finite :=
        Set.finite_univ.prod (Set.finite_Icc _ _)
      refine (h2.image fun q => (⟨q.1, q.2⟩ : Stair n)).subset ?_
      intro a ha
      have h3 : |a.pos| < n := ha
      rw [abs_lt] at h3
      exact ⟨(a.lamp, a.pos), ⟨Set.mem_univ _, h3.1.le, h3.2.le⟩, rfl⟩
    · change |(0 : ℤ)| < n
      rw [abs_zero]
      omega
    · intro y hy s hs hout hA
      refine (Set.mem_compl_iff _ _).1 hA ?_
      have h2 : |y.pos| < n := hy
      have h3 : ¬ |y.pos + s.pos| < n := hout
      have h4 := (of_isLetter hs).1
      have h5 := abs_cases y.pos
      have h6 := abs_cases (y.pos + s.pos)
      have h7 : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ y.pos + s.pos = e * (n : ℕ) := by
        by_cases h8 : 0 ≤ y.pos + s.pos
        · exact ⟨1, Or.inl rfl, by omega⟩
        · exact ⟨-1, Or.inr rfl, by omega⟩
      obtain ⟨e, he, h8⟩ := h7
      obtain ⟨l, h9, h10, h11⟩ := exists_exit hn he (y * s).lamp
      have h12 : l.prod = y * s := h11.trans (Stair.ext rfl h8.symm)
      have h13 := wordLength_prod_le h9
      rw [h12, h10] at h13
      change (wordLength (gens n : Set (Stair n)) (y * s) : ℤ) ≤ _
      omega

end Stair

/-- **Theorem.** For each `n ≥ 1` there are an infinite group with a finite generating set and an
element of length `2n` with retreat depth `n`. -/
theorem exists_retreatDepth_eq_half (n : ℕ) (hn : 1 ≤ n) :
    ∃ (G : Type) (_ : Group G) (S : Finset G) (x : G), Infinite G ∧
      Subgroup.closure (S : Set G) = ⊤ ∧ wordLength (S : Set G) x = 2 * n ∧
        retreatDepth (S : Set G) x = n :=
  ⟨Stair n, inferInstance, Stair.gens n, Stair.allOn 0, inferInstance, Stair.closure_gens hn,
    Stair.wordLength_allOn_zero hn, Stair.retreatDepth_allOn hn⟩

/-- **Theorem.** The answer to Question 9.3 of Brieussel and Gournay is yes. -/
theorem retreat_ratio_can_be_near_half : RetreatRatioCanBeNearHalf := by
  intro ε hε L
  obtain ⟨G, hG, S, x, h1, h2, h3, h4⟩ := exists_retreatDepth_eq_half (L + 1) (by omega)
  refine ⟨G, hG, S, x, h1, h2, by omega, by omega, ?_⟩
  have h5 : ((L + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero L)
  have h6 : ((L + 1 : ℕ) : ℝ) / ((2 * (L + 1) : ℕ) : ℝ) - 1 / 2 = 0 := by
    rw [Nat.cast_mul, div_mul_cancel_right₀ h5]
    norm_num
  rw [h3, h4, h6, abs_zero]
  exact hε

end DeadEnds
