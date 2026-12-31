/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Squares of the grid: counting connected sets, and connected boundaries

Two facts about the grid `ℤ × ℤ` which the linear bound for route lengths needs.

* The number of connected sets of `n` squares which contain a given square is at most
  exponential in `n` (`exists_finset_grown`).
* In the king graph, the squares of a component of the complement of a connected set `C` which touch
  `C` are connected (`connected_boundary`). This is the discrete substitute for the topology of the
  plane. The proof is the parity argument of Á. Timár (*Boundary-connectivity via graph theory*,
  Proc. Amer. Math. Soc. 141 (2013)).
-/

@[expose] public section

set_option autoImplicit false

open Set Relation

namespace ProximityRoutesKPZ
namespace Grid

/-- Two squares which differ by at most `k` in each coordinate. -/
def Near (k : ℕ) (a b : ℤ × ℤ) : Prop := |a.1 - b.1| ≤ k ∧ |a.2 - b.2| ≤ k

instance (k : ℕ) (a b : ℤ × ℤ) : Decidable (Near k a b) := by unfold Near; infer_instance

lemma Near.symm {k : ℕ} {a b : ℤ × ℤ} (h : Near k a b) : Near k b a :=
  ⟨by rw [abs_sub_comm]; exact h.1, by rw [abs_sub_comm]; exact h.2⟩

lemma near_refl (k : ℕ) (a : ℤ × ℤ) : Near k a a := by simp [Near]

/-- The squares near a given one. -/
def box (k : ℕ) (a : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (a.1 - k) (a.1 + k) ×ˢ Finset.Icc (a.2 - k) (a.2 + k)

lemma mem_box {k : ℕ} {a b : ℤ × ℤ} : b ∈ box k a ↔ Near k a b := by
  simp only [box, Finset.mem_product, Finset.mem_Icc, Near, abs_le]
  omega

lemma card_box (k : ℕ) (a : ℤ × ℤ) : (box k a).card = (2 * k + 1) ^ 2 := by
  have h : ∀ x : ℤ, (Finset.Icc (x - k) (x + k)).card = 2 * k + 1 := by
    intro x
    rw [Int.card_Icc]
    omega
  rw [box, Finset.card_product, h, h, sq]

/-! ### Counting connected sets -/

/-- The finite sets which grow from the square `root` by adding one near square at a time. -/
inductive Grown (k : ℕ) (root : ℤ × ℤ) : Finset (ℤ × ℤ) → Prop
  | base : Grown k root {root}
  | add {S : Finset (ℤ × ℤ)} {u w : ℤ × ℤ} : Grown k root S → u ∈ S → w ∉ S → Near k u w →
      Grown k root (insert w S)

/-- A grown set is covered by a walk which goes through every edge of a tree twice. -/
lemma Grown.exists_walk {k : ℕ} {root : ℤ × ℤ} {S : Finset (ℤ × ℤ)} (h : Grown k root S) :
    ∃ l : List (ℤ × ℤ), l.length + 1 = 2 * S.card ∧ l.IsChain (Near k) ∧ l.head? = some root ∧
      l.toFinset = S := by
  induction h with
  | base => exact ⟨[root], by simp, List.isChain_singleton _, rfl, by simp⟩
  | @add S u w _ hu hw huw ih =>
    obtain ⟨l, hlen, hc, hh, hS⟩ := ih
    have hul : u ∈ l := by rw [← List.mem_toFinset, hS]; exact hu
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hul
    refine ⟨p ++ u :: w :: u :: q, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hw]
      simp only [List.length_append, List.length_cons] at hlen ⊢
      omega
    · rw [List.isChain_split] at hc ⊢
      exact ⟨hc.1, List.isChain_cons_cons.2 ⟨huw, List.isChain_cons_cons.2 ⟨huw.symm, hc.2⟩⟩⟩
    · cases p <;> simpa using hh
    · rw [← hS]
      ext z
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Finset.mem_insert]
      tauto

/-- All walks with `m` steps from `a`. -/
def walks (k : ℕ) : ℕ → ℤ × ℤ → Finset (List (ℤ × ℤ))
  | 0, a => {[a]}
  | m + 1, a => (box k a).biUnion fun b => (walks k m b).image (a :: ·)

lemma card_walks (k m : ℕ) (a : ℤ × ℤ) : (walks k m a).card ≤ ((2 * k + 1) ^ 2) ^ m := by
  induction m generalizing a with
  | zero => simp [walks]
  | succ m ih =>
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (((2 * k + 1) ^ 2) ^ m)
      fun b _ => Finset.card_image_le.trans (ih b)).trans ?_
    rw [card_box, smul_eq_mul]
    exact (pow_succ' _ _).ge

lemma mem_walks {k : ℕ} : ∀ (l : List (ℤ × ℤ)) (a : ℤ × ℤ), l.IsChain (Near k) →
    l.head? = some a → l ∈ walks k (l.length - 1) a
  | [], _, _, h => by simp at h
  | [b], a, _, h => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp [walks]
  | b :: c :: l, a, hc, h => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rw [List.isChain_cons_cons] at hc
    have ih := mem_walks (c :: l) c hc.2 rfl
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    exact Finset.mem_biUnion.2 ⟨c, mem_box.2 hc.1, Finset.mem_image.2 ⟨_, ih, rfl⟩⟩

/-- **The number of connected sets of `n` squares which contain `root` is at most exponential.** -/
theorem exists_finset_grown (k n : ℕ) (root : ℤ × ℤ) :
    ∃ F : Finset (Finset (ℤ × ℤ)), F.card ≤ (2 * k + 1) ^ (4 * n) ∧
      (∀ S, Grown k root S → S.card = n → S ∈ F) ∧ ∀ S ∈ F, S.card = n := by
  classical
  refine ⟨((walks k (2 * n - 2) root).image List.toFinset).filter fun S => S.card = n, ?_,
    fun S hS hn => ?_, fun S hS => (Finset.mem_filter.1 hS).2⟩
  · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans
      ((card_walks k _ root).trans ?_))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · obtain ⟨l, hlen, hc, hh, hl⟩ := hS.exists_walk
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨l, ?_, hl⟩, hn⟩
    have e : 2 * n - 2 = l.length - 1 := by omega
    rw [e]
    exact mem_walks l root hc hh

/-! ### Boundaries are connected -/

/-- A function on the integers with prescribed increments. -/
lemma exists_increments (δ : ℤ → ZMod 2) : ∃ F : ℤ → ZMod 2, ∀ n, F (n + 1) = F n + δ n := by
  refine ⟨fun n => if 0 ≤ n then ∑ i ∈ Finset.range n.toNat, δ i
    else ∑ i ∈ Finset.range (-n).toNat, δ (-(i : ℤ) - 1), fun n => ?_⟩
  have two : ∀ a b : ZMod 2, a = a + b + b := by decide
  dsimp only
  rcases le_or_gt 0 n with h | h
  · have h1 : (n + 1).toNat = n.toNat + 1 := by omega
    simp only [if_pos h, if_pos (show 0 ≤ n + 1 by omega), h1, Finset.sum_range_succ,
      Int.toNat_of_nonneg h]
  · have h1 : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
    have h2 : -(((-(n + 1)).toNat : ℕ) : ℤ) - 1 = n := by omega
    rw [if_neg (not_le.2 h)]
    rcases eq_or_lt_of_le (show n + 1 ≤ 0 by omega) with h0 | h0
    · have h3 : (-(n + 1)).toNat = 0 := by omega
      have h4 : n = -1 := by omega
      rw [if_pos (by omega), h1, h3, h0, h4]
      simp only [Int.toNat_zero, Finset.range_zero, Finset.sum_empty, zero_add,
        Finset.sum_range_one, Nat.cast_zero, neg_zero, zero_sub]
      exact (CharTwo.add_self_eq_zero _).symm
    · rw [if_neg (not_le.2 h0), h1, Finset.sum_range_succ, h2]
      exact two _ _

/-- A symmetric function on near pairs with sum `0` around every triangle is a difference. -/
lemma exists_potential (g : ℤ × ℤ → ℤ × ℤ → ZMod 2) (hsymm : ∀ a b, g a b = g b a)
    (htri : ∀ a b c, Near 1 a b → Near 1 b c → Near 1 a c → g a b + g b c + g a c = 0) :
    ∃ f : ℤ × ℤ → ZMod 2, ∀ a b, Near 1 a b → f b = f a + g a b := by
  obtain ⟨F, hF⟩ := exists_increments fun x => g (x, 0) (x + 1, 0)
  choose G hG using fun x : ℤ => exists_increments fun y => g (x, y) (x, y + 1)
  set f : ℤ × ℤ → ZMod 2 := fun p => F p.1 + G p.1 p.2 + G p.1 0 with hf
  have hvert : ∀ x y, f (x, y + 1) = f (x, y) + g (x, y) (x, y + 1) := by
    intro x y
    simp only [hf, hG x y]
    ring
  have near : ∀ x y x' y' : ℤ, |x - x'| ≤ 1 → |y - y'| ≤ 1 → Near 1 (x, y) (x', y') :=
    fun _ _ _ _ h h' => ⟨by simpa using h, by simpa using h'⟩
  have tri : ∀ x y : ℤ,
      g (x, y) (x + 1, y) + g (x + 1, y) (x + 1, y + 1) + g (x, y) (x + 1, y + 1) = 0 ∧
      g (x, y) (x + 1, y + 1) + g (x + 1, y + 1) (x, y + 1) + g (x, y) (x, y + 1) = 0 := by
    intro x y
    constructor <;> refine htri _ _ _ (near _ _ _ _ ?_ ?_) (near _ _ _ _ ?_ ?_)
      (near _ _ _ _ ?_ ?_) <;> simp
  have hhor : ∀ x y, f (x + 1, y) = f (x, y) + g (x, y) (x + 1, y) := by
    intro x
    have h0 : f (x + 1, 0) = f (x, 0) + g (x, 0) (x + 1, 0) := by
      have two : ∀ a b c : ZMod 2, a + b + c + c = a + c + c + b := by decide
      have z : ∀ a c : ZMod 2, a + c + c = a := by decide
      simp only [hf, z, hF x]
    have step : ∀ y, (f (x + 1, y) = f (x, y) + g (x, y) (x + 1, y)) ↔
        (f (x + 1, y + 1) = f (x, y + 1) + g (x, y + 1) (x + 1, y + 1)) := by
      intro y
      have t1 := (tri x y).1
      have t2 := (tri x y).2
      rw [hsymm (x + 1, y + 1) (x, y + 1)] at t2
      rw [hvert (x + 1) y, hvert x y]
      revert t1 t2
      generalize f (x + 1, y) = a
      generalize f (x, y) = b
      generalize g (x, y) (x + 1, y) = c
      generalize g (x + 1, y) (x + 1, y + 1) = d
      generalize g (x, y) (x + 1, y + 1) = e
      generalize g (x, y + 1) (x + 1, y + 1) = h
      generalize g (x, y) (x, y + 1) = i
      revert a b c d e h i
      decide
    intro y
    induction y using Int.induction_on with
    | zero => exact h0
    | succ n ih => exact (step n).1 ih
    | pred n ih =>
      refine (step (-n - 1)).2 ?_
      have e : (-(n : ℤ) - 1) + 1 = -n := by ring
      rw [e]
      exact ih
  have hself : ∀ a, g a a = 0 := by
    intro a
    have h := htri a a a (near_refl 1 a) (near_refl 1 a) (near_refl 1 a)
    have three : ∀ x : ZMod 2, x + x + x = 0 → x = 0 := by decide
    exact three _ h
  have hdiag : ∀ x y, f (x + 1, y + 1) = f (x, y) + g (x, y) (x + 1, y + 1) := by
    intro x y
    have t1 := (tri x y).1
    rw [hvert (x + 1) y, hhor x y]
    revert t1
    generalize f (x, y) = b
    generalize g (x, y) (x + 1, y) = c
    generalize g (x + 1, y) (x + 1, y + 1) = d
    generalize g (x, y) (x + 1, y + 1) = e
    revert b c d e
    decide
  have hanti : ∀ x y, f (x + 1, y) = f (x, y + 1) + g (x, y + 1) (x + 1, y) := by
    intro x y
    have t : g (x, y + 1) (x, y) + g (x, y) (x + 1, y) + g (x, y + 1) (x + 1, y) = 0 := by
      refine htri _ _ _ (near _ _ _ _ ?_ ?_) (near _ _ _ _ ?_ ?_) (near _ _ _ _ ?_ ?_) <;> simp
    rw [hsymm (x, y + 1) (x, y)] at t
    rw [hhor x y, hvert x y]
    revert t
    generalize f (x, y) = b
    generalize g (x, y) (x + 1, y) = c
    generalize g (x, y) (x, y + 1) = d
    generalize g (x, y + 1) (x + 1, y) = e
    revert b c d e
    decide
  have flip : ∀ a b, f b = f a + g a b → f a = f b + g b a := by
    intro a b h
    rw [hsymm b a, h]
    have z : ∀ u v : ZMod 2, u = u + v + v := by decide
    exact z _ _
  refine ⟨f, fun a b hab => ?_⟩
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  obtain ⟨h1, h2⟩ := hab
  simp only [abs_le, Nat.cast_one] at h1 h2
  have hx : x' = x - 1 ∨ x' = x ∨ x' = x + 1 := by omega
  have hy : y' = y - 1 ∨ y' = y ∨ y' = y + 1 := by omega
  have pred : ∀ z : ℤ, ∃ w, z - 1 = w ∧ z = w + 1 := fun z => ⟨z - 1, rfl, by ring⟩
  obtain ⟨u, hu, hu'⟩ := pred x
  obtain ⟨v, hv, hv'⟩ := pred y
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · rw [hu, hv, hu', hv']; exact flip _ _ (hdiag u v)
  · rw [hu, hu']; exact flip _ _ (hhor u y')
  · rw [hu, hu']; exact flip _ _ (hanti u y)
  · rw [hv, hv']; exact flip _ _ (hvert x' v)
  · rw [hself]; simp
  · exact hvert x' y
  · rw [hv, hv']; exact hanti x v
  · exact hhor x y'
  · exact hdiag x y

/-- Joined by near steps inside `S`. -/
def Joined (S : Set (ℤ × ℤ)) : ℤ × ℤ → ℤ × ℤ → Prop :=
  ReflTransGen fun a b => a ∈ S ∧ b ∈ S ∧ Near 1 a b

/-- **The boundary of a connected set towards one component of its complement is connected.** Let
`C` be connected, and let `D` be connected, disjoint from `C`, and closed under near steps which
avoid `C`. Then the squares of `D` which touch `C` are connected among themselves. -/
theorem connected_boundary {C D : Set (ℤ × ℤ)} (hC : ∀ a ∈ C, ∀ b ∈ C, Joined C a b)
    (hD : ∀ a ∈ D, ∀ b ∈ D, Joined D a b) (hCD : Disjoint C D)
    (hclosed : ∀ a ∈ D, ∀ b, Near 1 a b → b ∉ C → b ∈ D) {u w : ℤ × ℤ}
    (hu : u ∈ {d ∈ D | ∃ c ∈ C, Near 1 d c}) (hw : w ∈ {d ∈ D | ∃ c ∈ C, Near 1 d c}) :
    Joined {d ∈ D | ∃ c ∈ C, Near 1 d c} u w := by
  classical
  set B := {d ∈ D | ∃ c ∈ C, Near 1 d c} with hB
  by_contra hcon
  set S := {x | x ∈ B ∧ Joined B u x} with hS
  have huS : u ∈ S := ⟨hu, ReflTransGen.refl⟩
  have hwS : w ∉ S := fun h => hcon h.2
  have hSC : ∀ x, x ∈ S → x ∉ C := fun x hx hxC => Set.disjoint_left.1 hCD hxC hx.1.1
  set s : ℤ × ℤ → ZMod 2 := fun x => if x ∈ S then 1 else 0 with hs
  set c : ℤ × ℤ → ZMod 2 := fun x => if x ∈ C then 1 else 0 with hc
  set g : ℤ × ℤ → ℤ × ℤ → ZMod 2 := fun a b => s a * c b + c a * s b with hg
  have hsymm : ∀ a b, g a b = g b a := by
    intro a b
    simp only [hg]
    ring
  -- A third square near a square of `S` and a square of `C` is in `S` or in `C`.
  have third : ∀ a ∈ S, ∀ b ∈ C, ∀ x, Near 1 a x → Near 1 x b → x ∈ S ∨ x ∈ C := by
    intro a ha b hb x hax hxb
    by_cases hxC : x ∈ C
    · exact Or.inr hxC
    have hxD : x ∈ D := hclosed a ha.1.1 x hax hxC
    have hxB : x ∈ B := ⟨hxD, b, hb, hxb⟩
    exact Or.inl ⟨hxB, ha.2.tail ⟨ha.1, hxB, hax⟩⟩
  have htri : ∀ a b x, Near 1 a b → Near 1 b x → Near 1 a x → g a b + g b x + g a x = 0 := by
    intro a b x hab hbx hax
    by_cases hall : (a ∈ S ∨ a ∈ C) ∧ (b ∈ S ∨ b ∈ C) ∧ (x ∈ S ∨ x ∈ C)
    · have key : ∀ y, y ∈ S ∨ y ∈ C → c y = 1 + s y := by
        intro y hy
        have one : (1 : ZMod 2) + 1 = 0 := by decide
        rcases hy with h | h
        · simp [hs, hc, h, hSC y h, one]
        · have : y ∉ S := fun h' => hSC y h' h
          simp [hs, hc, h, this]
      simp only [hg, key a hall.1, key b hall.2.1, key x hall.2.2]
      generalize s a = p
      generalize s b = q
      generalize s x = r
      revert p q r
      decide
    · have zero : ∀ y z, y ∈ S → z ∈ C → (y = a ∨ y = b ∨ y = x) → (z = a ∨ z = b ∨ z = x) →
          False := by
        intro y z hy hz ey ez
        refine hall ?_
        have near : ∀ p q : ℤ × ℤ, (p = a ∨ p = b ∨ p = x) → (q = a ∨ q = b ∨ q = x) →
            Near 1 p q := by
          rintro p q (rfl | rfl | rfl) (rfl | rfl | rfl)
          exacts [near_refl _ _, hab, hax, hab.symm, near_refl _ _, hbx, hax.symm, hbx.symm,
            near_refl _ _]
        have h := fun t (et : t = a ∨ t = b ∨ t = x) =>
          third y hy z hz t (near y t ey et) (near t z et ez)
        exact ⟨h a (Or.inl rfl), h b (Or.inr (Or.inl rfl)), h x (Or.inr (Or.inr rfl))⟩
      have g0 : ∀ y z, (y = a ∨ y = b ∨ y = x) → (z = a ∨ z = b ∨ z = x) → g y z = 0 := by
        intro y z ey ez
        have t1 : s y * c z = 0 := by
          by_cases hy : y ∈ S
          · by_cases hz : z ∈ C
            · exact (zero y z hy hz ey ez).elim
            · simp [hc, hz]
          · simp [hs, hy]
        have t2 : c y * s z = 0 := by
          by_cases hz : z ∈ S
          · by_cases hy : y ∈ C
            · exact (zero z y hz hy ez ey).elim
            · simp [hc, hy]
          · simp [hs, hz]
        simp only [hg, t1, t2, add_zero]
      rw [g0 a b (Or.inl rfl) (Or.inr (Or.inl rfl)),
        g0 b x (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)),
        g0 a x (Or.inl rfl) (Or.inr (Or.inr rfl)), add_zero, add_zero]
  obtain ⟨f, hf⟩ := exists_potential g hsymm htri
  have along : ∀ (T : Set (ℤ × ℤ)) (a b : ℤ × ℤ), (∀ y ∈ T, ∀ z ∈ T, g y z = 0) →
      Joined T a b → f b = f a := by
    intro T a b h0 h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      rw [hf _ _ hstep.2.2, h0 _ hstep.1 _ hstep.2.1, add_zero, ih]
  have hD0 : ∀ y ∈ D, ∀ z ∈ D, g y z = 0 := by
    intro y hy z hz
    have h1 : y ∉ C := fun h => Set.disjoint_left.1 hCD h hy
    have h2 : z ∉ C := fun h => Set.disjoint_left.1 hCD h hz
    simp [hg, hc, h1, h2]
  have hC0 : ∀ y ∈ C, ∀ z ∈ C, g y z = 0 := by
    intro y hy z hz
    have h1 : y ∉ S := fun h => hSC y h hy
    have h2 : z ∉ S := fun h => hSC z h hz
    simp [hg, hs, h1, h2]
  have e1 : f w = f u := along D u w hD0 (hD u hu.1 w hw.1)
  obtain ⟨c1, hc1, n1⟩ := hu.2
  obtain ⟨c2, hc2, n2⟩ := hw.2
  have e2 : f c1 = f u + 1 := by
    rw [hf u c1 n1]
    have h1 : c1 ∉ S := fun h => hSC c1 h hc1
    have h2 : u ∉ C := hSC u huS
    simp [hg, hs, hc, huS, hc1, h1, h2]
  have e3 : f c2 = f c1 := along C c1 c2 hC0 (hC c1 hc1 c2 hc2)
  have e4 : f w = f c2 := by
    rw [hf c2 w n2.symm]
    have h1 : c2 ∉ S := fun h => hSC c2 h hc2
    simp [hg, hs, h1, hwS]
  have bad : ∀ a : ZMod 2, a + 1 ≠ a := by decide
  exact bad (f u) (by rw [← e2, ← e3, ← e4, e1])

end Grid
end ProximityRoutesKPZ
