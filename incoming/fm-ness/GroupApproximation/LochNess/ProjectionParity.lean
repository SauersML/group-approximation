import Mathlib

/-!
# Counting modulo two in a strong projection system

This file is a LEMMA about abstract groups. It is one part of the proof that the mapping class group of
the Loch Ness monster surface has a subgroup of index two. It says nothing about surfaces by itself:
the projection systems of circles on the surface are its input, and they are not constructed here.

* `ProjSystem`: distance functions `d w` on a set `W` with an action of `G`, with the strong projection
  axioms of Bestvina, Bromberg, Fujiwara and Sisto (arXiv:1711.08722, section 4).
* `q l x y`: the number, modulo two, of all `w` with `d w x y = l`.
* `exists_exceptional`: `q l x z = q l x y + q l y z` for all large `l` with at most 21 exceptions.
* `exists_many_levels`: products of two "twists" for which `q l` is one at any odd number of levels.
* `exists_index_two`: infinitely many such systems for one group give a subgroup of index two.
-/

namespace GroupApproximation.LochNess.Twist

/-- Distance functions with the strong projection axioms. `d w x y` has a meaning only for
`x ≠ w` and `y ≠ w`. -/
structure ProjSystem (G W : Type*) [Group G] [MulAction G W] where
  /-- the distance of the projections of two elements to a third one -/
  d : W → W → W → ℕ
  /-- the threshold -/
  t : ℕ
  symm : ∀ w x y, d w x y = d w y x
  tri : ∀ w x y z, x ≠ w → y ≠ w → z ≠ w → d w x z ≤ d w x y + d w y z
  self_le : ∀ w x, x ≠ w → d w x x ≤ t
  strong : ∀ w x z, w ≠ x → w ≠ z → x ≠ z → t < d w x z → ∀ y, y ≠ z → d z x y = d z w y
  fin : ∀ x z, {w | w ≠ x ∧ w ≠ z ∧ t < d w x z}.Finite
  equiv : ∀ (g : G) (w x z : W), d (g • w) (g • x) (g • z) = d w x z

namespace ProjSystem

variable {G W : Type*} [Group G] [MulAction G W] (P : ProjSystem G W)

/-- `x` and `y` have the same projection to `w`. -/
def Same (w x y : W) : Prop := ∀ v, v ≠ w → P.d w x v = P.d w y v

/-- On the way from `x` to `y` one meets `w` before `w'`. -/
def Arrow (x y w w' : W) : Prop :=
  (∀ v, v ≠ w' → P.d w' x v = P.d w' w v) ∧ (∀ v, v ≠ w → P.d w w' v = P.d w y v)

theorem Same.symm {P : ProjSystem G W} {w x y : W} (h : P.Same w x y) : P.Same w y x :=
  fun v hv => (h v hv).symm

theorem arrow_or_arrow {x y w w' : W} (hwx : w ≠ x) (hwy : w ≠ y) (hwx' : w' ≠ x) (hwy' : w' ≠ y)
    (hne : w ≠ w') (h : 2 * P.t < P.d w x y) (h' : 2 * P.t < P.d w' x y) :
    P.Arrow x y w w' ∨ P.Arrow x y w' w := by
  have key := P.tri w x w' y hwx.symm hne.symm hwy.symm
  by_cases hc : P.t < P.d w x w'
  · left
    have h1 : ∀ v, v ≠ w' → P.d w' x v = P.d w' w v := P.strong w x w' hwx hne hwx'.symm hc
    have h2 : P.t < P.d w' y w := by
      rw [P.symm w' y w, ← h1 y hwy'.symm]
      omega
    exact ⟨h1, fun v hv => (P.strong w' y w hwy' hne.symm hwy.symm h2 v hv).symm⟩
  · right
    have h0 : P.t < P.d w y w' := by
      rw [P.symm w y w']
      omega
    have h1 : ∀ v, v ≠ w' → P.d w' y v = P.d w' w v := P.strong w y w' hwy hne hwy'.symm h0
    have h2 : P.t < P.d w' x w := by
      rw [P.symm w' x w, ← h1 x hwx'.symm, P.symm w' y x]
      omega
    exact ⟨fun v hv => P.strong w' x w hwx' hne.symm hwx.symm h2 v hv,
      fun v hv => (h1 v hv).symm⟩

/-- The projections of `x`, `y`, `z` to `w` are pairwise different. -/
def Bad (x y z w : W) : Prop :=
  w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ ¬ P.Same w x y ∧ ¬ P.Same w y z ∧ ¬ P.Same w x z

theorem no_out_or_no_in {x y z w : W} (hw : P.Bad x y z w) (hl : 2 * P.t < P.d w x y) :
    (∀ w', P.Bad x y z w' → w ≠ w' → ¬ P.Arrow x y w w') ∨
      (∀ w', P.Bad x y z w' → w ≠ w' → ¬ P.Arrow x y w' w) := by
  obtain ⟨wx, wy, wz, -, -, -⟩ := hw
  have key := P.tri w x z y wx.symm wz.symm wy.symm
  by_cases hc : P.t < P.d w z y
  · left
    intro w' hw' hne ha
    obtain ⟨-, -, wz', -, -, n3⟩ := hw'
    have e : P.t < P.d w z w' := by
      rw [P.symm w z w', ha.2 z wz.symm, P.symm w y z]
      exact hc
    apply n3
    intro v hv
    rw [ha.1 v hv]
    exact (P.strong w z w' wz hne wz'.symm e v hv).symm
  · right
    intro w' hw' hne ha
    obtain ⟨-, -, wz', -, n2, -⟩ := hw'
    have e : P.t < P.d w z w' := by
      rw [P.symm w z w', ← ha.1 z wz.symm]
      omega
    apply n2
    intro v hv
    rw [← ha.2 v hv]
    exact (P.strong w z w' wz hne wz'.symm e v hv).symm

/-- The bad elements that lie on the way from `x` to `y`. -/
def side (x y z : W) : Set W := {w | P.Bad x y z w ∧ 2 * P.t < P.d w x y}

theorem side_finite (x y z : W) : (P.side x y z).Finite := by
  refine (P.fin x y).subset ?_
  rintro w ⟨hb, hl⟩
  exact ⟨hb.1, hb.2.1, by omega⟩

theorem ncard_side_le (x y z : W) : (P.side x y z).ncard ≤ 2 := by
  by_contra hc
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ :=
    (Set.two_lt_ncard_iff (P.side_finite x y z)).1 (not_le.1 hc)
  obtain ⟨ba, la⟩ := ha
  obtain ⟨bb, lb⟩ := hb
  obtain ⟨bc, lc⟩ := hc'
  have o1 := P.no_out_or_no_in ba la
  have o2 := P.no_out_or_no_in bb lb
  have o3 := P.no_out_or_no_in bc lc
  have t1 : (¬ P.Arrow x y a b ∧ ¬ P.Arrow x y a c) ∨ (¬ P.Arrow x y b a ∧ ¬ P.Arrow x y c a) :=
    o1.imp (fun o => ⟨o b bb hab, o c bc hac⟩) (fun o => ⟨o b bb hab, o c bc hac⟩)
  have t2 : (¬ P.Arrow x y b a ∧ ¬ P.Arrow x y b c) ∨ (¬ P.Arrow x y a b ∧ ¬ P.Arrow x y c b) :=
    o2.imp (fun o => ⟨o a ba hab.symm, o c bc hbc⟩) (fun o => ⟨o a ba hab.symm, o c bc hbc⟩)
  have t3 : (¬ P.Arrow x y c a ∧ ¬ P.Arrow x y c b) ∨ (¬ P.Arrow x y a c ∧ ¬ P.Arrow x y b c) :=
    o3.imp (fun o => ⟨o a ba hac.symm, o b bb hbc.symm⟩)
      (fun o => ⟨o a ba hac.symm, o b bb hbc.symm⟩)
  have a12 := P.arrow_or_arrow ba.1 ba.2.1 bb.1 bb.2.1 hab la lb
  have a13 := P.arrow_or_arrow ba.1 ba.2.1 bc.1 bc.2.1 hac la lc
  have a23 := P.arrow_or_arrow bb.1 bb.2.1 bc.1 bc.2.1 hbc lb lc
  tauto

open Classical in
/-- One if `w` is different from `x` and `y` and `d w x y = l`, zero otherwise. -/
noncomputable def ind (l : ℕ) (x y w : W) : ZMod 2 :=
  if w ≠ x ∧ w ≠ y ∧ P.d w x y = l then 1 else 0

/-- The number of `w` with `d w x y = l`, modulo two. -/
noncomputable def q (l : ℕ) (x y : W) : ZMod 2 := ∑ᶠ w, P.ind l x y w

theorem ind_support_finite {l : ℕ} (hl : P.t < l) (x y : W) :
    (Function.support (P.ind l x y)).Finite := by
  refine (P.fin x y).subset ?_
  intro w hw
  by_contra hc
  apply hw
  unfold ind
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  exact hc ⟨h1, h2, by omega⟩

theorem ind_symm (l : ℕ) (x y w : W) : P.ind l x y w = P.ind l y x w := by
  unfold ind
  rw [P.symm w x y]
  congr 1
  apply propext
  tauto

theorem q_symm (l : ℕ) (x y : W) : P.q l x y = P.q l y x :=
  finsum_congr fun w => P.ind_symm l x y w

theorem q_self {l : ℕ} (hl : P.t < l) (x : W) : P.q l x x = 0 := by
  unfold q
  rw [← finsum_zero (α := W)]
  refine finsum_congr fun w => ?_
  unfold ind
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  have := P.self_le w x h1.symm
  omega

theorem ind_smul (l : ℕ) (g : G) (x y w : W) :
    P.ind l (g • x) (g • y) (g • w) = P.ind l x y w := by
  unfold ind
  rw [P.equiv]
  congr 1
  apply propext
  rw [Ne, Ne, smul_left_cancel_iff, smul_left_cancel_iff]

theorem q_smul (l : ℕ) (g : G) (x y : W) : P.q l (g • x) (g • y) = P.q l x y := by
  unfold q
  rw [← finsum_comp_equiv (MulAction.toPerm g)]
  exact finsum_congr fun w => P.ind_smul l g x y w

theorem ind_add {x y z : W} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) {l : ℕ} (hl : 2 * P.t < l)
    (h1 : P.d x y z ≠ l) (h2 : P.d y x z ≠ l) (h3 : P.d z x y ≠ l)
    (hb : ∀ w, P.Bad x y z w → P.d w x y ≠ l ∧ P.d w y z ≠ l ∧ P.d w x z ≠ l) (w : W) :
    P.ind l x y w + P.ind l y z w + P.ind l x z w = 0 := by
  by_cases hwx : w = x
  · subst hwx
    simp [ind, h1]
  by_cases hwy : w = y
  · subst hwy
    simp [ind, h2]
  by_cases hwz : w = z
  · subst hwz
    simp [ind, h3]
  have e1 : P.ind l x y w = if P.d w x y = l then 1 else 0 := by simp [ind, hwx, hwy]
  have e2 : P.ind l y z w = if P.d w y z = l then 1 else 0 := by simp [ind, hwy, hwz]
  have e3 : P.ind l x z w = if P.d w x z = l then 1 else 0 := by simp [ind, hwx, hwz]
  rw [e1, e2, e3]
  by_cases s1 : P.Same w x y
  · have a0 := s1 y (Ne.symm hwy)
    have a1 := P.self_le w y (Ne.symm hwy)
    have a2 := s1 z (Ne.symm hwz)
    have a3 : P.d w x y ≠ l := by omega
    rw [a2, if_neg a3]
    split_ifs <;> decide
  by_cases s2 : P.Same w y z
  · have a0 := s2 z (Ne.symm hwz)
    have a1 := P.self_le w z (Ne.symm hwz)
    have a2 : P.d w x y = P.d w x z := by
      rw [P.symm w x y, s2 x (Ne.symm hwx), P.symm w z x]
    have a3 : P.d w y z ≠ l := by omega
    rw [a2, if_neg a3]
    split_ifs <;> decide
  by_cases s3 : P.Same w x z
  · have a0 := s3 z (Ne.symm hwz)
    have a1 := P.self_le w z (Ne.symm hwz)
    have a2 : P.d w x y = P.d w y z := by
      rw [s3 y (Ne.symm hwy), P.symm w z y]
    have a3 : P.d w x z ≠ l := by omega
    rw [a2, if_neg a3]
    split_ifs <;> decide
  obtain ⟨b1, b2, b3⟩ := hb w ⟨hwx, hwy, hwz, s1, s2, s3⟩
  rw [if_neg b1, if_neg b2, if_neg b3]
  decide

/-- At most 21 levels go wrong in a triangle, whatever the threshold is. -/
theorem exists_exceptional (x y z : W) :
    ∃ E : Finset ℕ, E.card ≤ 21 ∧
      ∀ l, 2 * P.t < l → l ∉ E → P.q l x z = P.q l x y + P.q l y z := by
  classical
  by_cases hxy : x = y
  · subst hxy
    exact ⟨∅, by simp, fun l hl _ => by rw [P.q_self (by omega), zero_add]⟩
  by_cases hyz : y = z
  · subst hyz
    exact ⟨∅, by simp, fun l hl _ => by rw [P.q_self (by omega), add_zero]⟩
  by_cases hxz : x = z
  · subst hxz
    refine ⟨∅, by simp, fun l hl _ => ?_⟩
    rw [P.q_self (by omega), P.q_symm l y x]
    exact (CharTwo.add_self_eq_zero _).symm
  let A₁ := (P.side_finite x y z).toFinset
  let A₂ := (P.side_finite y z x).toFinset
  let A₃ := (P.side_finite x z y).toFinset
  have c₁ : A₁.card ≤ 2 := by
    rw [← Set.ncard_eq_toFinset_card _ (P.side_finite x y z)]
    exact P.ncard_side_le x y z
  have c₂ : A₂.card ≤ 2 := by
    rw [← Set.ncard_eq_toFinset_card _ (P.side_finite y z x)]
    exact P.ncard_side_le y z x
  have c₃ : A₃.card ≤ 2 := by
    rw [← Set.ncard_eq_toFinset_card _ (P.side_finite x z y)]
    exact P.ncard_side_le x z y
  let B := A₁ ∪ A₂ ∪ A₃
  have cB : B.card ≤ 6 := by
    have u1 := Finset.card_union_le (A₁ ∪ A₂) A₃
    have u2 := Finset.card_union_le A₁ A₂
    change (A₁ ∪ A₂ ∪ A₃).card ≤ 6
    omega
  let I₁ := B.image fun w => P.d w x y
  let I₂ := B.image fun w => P.d w y z
  let I₃ := B.image fun w => P.d w x z
  let S : Finset ℕ := {P.d x y z, P.d y x z, P.d z x y}
  have i₁ : I₁.card ≤ B.card := Finset.card_image_le
  have i₂ : I₂.card ≤ B.card := Finset.card_image_le
  have i₃ : I₃.card ≤ B.card := Finset.card_image_le
  have s₃ : S.card ≤ 3 := Finset.card_le_three
  refine ⟨I₁ ∪ I₂ ∪ I₃ ∪ S, ?_, ?_⟩
  · have u1 := Finset.card_union_le (I₁ ∪ I₂ ∪ I₃) S
    have u2 := Finset.card_union_le (I₁ ∪ I₂) I₃
    have u3 := Finset.card_union_le I₁ I₂
    omega
  · intro l hl hE
    simp only [Finset.mem_union, not_or] at hE
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hE
    have hS : P.d x y z ≠ l ∧ P.d y x z ≠ l ∧ P.d z x y ≠ l := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact n4 (by simp [S])
    have hb : ∀ w, P.Bad x y z w → P.d w x y ≠ l ∧ P.d w y z ≠ l ∧ P.d w x z ≠ l := by
      intro w hw
      have hw' := hw
      obtain ⟨wx, wy, wz, m1, m2, m3⟩ := hw'
      refine ⟨?_, ?_, ?_⟩
      · intro he
        have hB : w ∈ B := by
          have : w ∈ A₁ := (Set.Finite.mem_toFinset _).2 ⟨hw, by omega⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ this)
        exact n1 (Finset.mem_image.2 ⟨w, hB, he⟩)
      · intro he
        have hB : w ∈ B := by
          have : w ∈ A₂ := (Set.Finite.mem_toFinset _).2
            ⟨⟨wy, wz, wx, m2, fun s => m3 s.symm, fun s => m1 s.symm⟩, by omega⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ this)
        exact n2 (Finset.mem_image.2 ⟨w, hB, he⟩)
      · intro he
        have hB : w ∈ B := by
          have : w ∈ A₃ := (Set.Finite.mem_toFinset _).2
            ⟨⟨wx, wz, wy, m3, fun s => m2 s.symm, m1⟩, by omega⟩
          exact Finset.mem_union_right _ this
        exact n3 (Finset.mem_image.2 ⟨w, hB, he⟩)
    have hsum : P.q l x y + P.q l y z + P.q l x z = 0 := by
      have f1 := P.ind_support_finite (l := l) (by omega) x y
      have f2 := P.ind_support_finite (l := l) (by omega) y z
      have f3 := P.ind_support_finite (l := l) (by omega) x z
      have f12 : (Function.support fun w => P.ind l x y w + P.ind l y z w).Finite :=
        (f1.union f2).subset (Function.support_add _ _)
      unfold q
      rw [← finsum_add_distrib f1 f2, ← finsum_add_distrib f12 f3, ← finsum_zero (α := W)]
      exact finsum_congr fun w => P.ind_add hxy hyz hxz hl hS.1 hS.2.1 hS.2.2 hb w
    have two : ∀ a b c : ZMod 2, a + b + c = 0 → c = a + b := by decide
    exact two _ _ _ hsum

/-! ### Chains -/

section Chain

variable {P}
variable {X : ℕ → W} {k R : ℕ}

theorem chain_left (hR : 2 * P.t ≤ R) (hadj : ∀ j, j ≤ k → X j ≠ X (j + 1))
    (hbig : ∀ j, j < k → R < P.d (X (j + 1)) (X j) (X (j + 2))) :
    ∀ m i, i + m ≤ k → X i ≠ X (i + m + 1) ∧ P.Same (X (i + m + 1)) (X i) (X (i + m)) := by
  intro m
  induction m with
  | zero => exact fun i hi => ⟨hadj i hi, fun _ _ => rfl⟩
  | succ m ih =>
    intro i hi
    obtain ⟨n1, s1⟩ := ih i (by omega)
    have a1 : X (i + m + 1) ≠ X (i + m + 2) := hadj (i + m + 1) (by omega)
    have b1 := hbig (i + m) (by omega)
    have e1 : P.d (X (i + m + 1)) (X i) (X (i + m + 2)) =
        P.d (X (i + m + 1)) (X (i + m)) (X (i + m + 2)) := s1 _ a1.symm
    have n2 : X i ≠ X (i + m + 2) := by
      intro he
      have := P.self_le (X (i + m + 1)) (X (i + m + 2)) a1.symm
      rw [he] at e1
      omega
    have b2 : P.t < P.d (X (i + m + 1)) (X i) (X (i + m + 2)) := by omega
    exact ⟨n2, P.strong _ _ _ n1.symm a1 n2 b2⟩

theorem chain_right (hR : 2 * P.t ≤ R) (hadj : ∀ j, j ≤ k → X j ≠ X (j + 1))
    (hbig : ∀ j, j < k → R < P.d (X (j + 1)) (X j) (X (j + 2))) :
    ∀ m i j, j = i + m + 1 → j ≤ k + 1 → X i ≠ X j ∧ P.Same (X i) (X j) (X (i + 1)) := by
  intro m
  induction m with
  | zero =>
    rintro i j rfl hj
    exact ⟨hadj i (by omega), fun _ _ => rfl⟩
  | succ m ih =>
    intro i j hij hj
    obtain ⟨n1, s1⟩ := ih (i + 1) j (by omega) hj
    have a1 : X i ≠ X (i + 1) := hadj i (by omega)
    have b1 := hbig i (by omega)
    have e1 : P.d (X (i + 1)) (X j) (X i) = P.d (X (i + 1)) (X (i + 2)) (X i) := s1 _ a1
    rw [P.symm (X (i + 1)) (X (i + 2)) (X i)] at e1
    have n2 : X j ≠ X i := by
      intro he
      have := P.self_le (X (i + 1)) (X i) a1
      rw [he] at e1
      omega
    exact ⟨n2.symm, P.strong _ _ _ n1 a1.symm n2 (by omega)⟩

theorem chain_value (hR : 2 * P.t ≤ R) (hadj : ∀ j, j ≤ k → X j ≠ X (j + 1))
    (hbig : ∀ j, j < k → R < P.d (X (j + 1)) (X j) (X (j + 2))) {j : ℕ} (hj : j < k) :
    X (j + 1) ≠ X 0 ∧ X (j + 1) ≠ X (k + 1) ∧
      P.d (X (j + 1)) (X 0) (X (k + 1)) = P.d (X (j + 1)) (X j) (X (j + 2)) := by
  obtain ⟨n1, s1⟩ := chain_left hR hadj hbig j 0 (by omega)
  obtain ⟨n2, s2⟩ := chain_right hR hadj hbig (k - j - 1) (j + 1) (k + 1) (by omega) le_rfl
  rw [zero_add] at n1 s1
  have a1 : X j ≠ X (j + 1) := hadj j (by omega)
  refine ⟨n1.symm, n2, ?_⟩
  rw [s1 _ n2.symm, P.symm, s2 _ a1, P.symm]

theorem chain_other (hR : 2 * P.t ≤ R) (hadj : ∀ j, j ≤ k → X j ≠ X (j + 1))
    (hbig : ∀ j, j < k → R < P.d (X (j + 1)) (X j) (X (j + 2)))
    (hsmall : ∀ j, j ≤ k → ∀ w, w ≠ X j → w ≠ X (j + 1) → P.d w (X j) (X (j + 1)) ≤ R)
    {w : W} (hw : ∀ j, j ≤ k + 1 → w ≠ X j) : P.d w (X 0) (X (k + 1)) ≤ R := by
  by_contra hc
  have hc' : R < P.d w (X 0) (X (k + 1)) := not_le.1 hc
  have dich : ∀ j, j < k → P.Same w (X 0) (X (j + 1)) ∨ P.Same w (X (j + 1)) (X (k + 1)) := by
    intro j hj
    obtain ⟨n1, n2, e⟩ := chain_value hR hadj hbig hj
    have b := hbig j hj
    rcases P.arrow_or_arrow n1 n2 (hw 0 (by omega)) (hw (k + 1) le_rfl) (hw (j + 1) (by omega)).symm
      (by omega) (by omega) with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  have fin : ∀ j, j ≤ k → P.Same w (X 0) (X j) → ¬ P.Same w (X (j + 1)) (X (k + 1)) := by
    intro j hj h1 h2
    have w0 := (hw j (by omega)).symm
    have w1 := (hw (k + 1) le_rfl).symm
    have e : P.d w (X 0) (X (k + 1)) = P.d w (X j) (X (j + 1)) := by
      rw [h1 _ w1, P.symm w (X j) (X (k + 1)), ← h2 _ w0, P.symm]
    have := hsmall j hj w (hw j (by omega)) (hw (j + 1) (by omega))
    omega
  have all : ∀ j, j ≤ k → P.Same w (X 0) (X j) := by
    intro j
    induction j with
    | zero => exact fun _ _ _ => rfl
    | succ j ih =>
      intro hj
      exact (dich j (by omega)).resolve_right (fin j (by omega) (ih (by omega)))
  exact fin k le_rfl (all k le_rfl) fun _ _ => rfl

theorem chain_q (hR : 2 * P.t ≤ R) (hadj : ∀ j, j ≤ k → X j ≠ X (j + 1))
    (hbig : ∀ j, j < k → R < P.d (X (j + 1)) (X j) (X (j + 2)))
    (hsmall : ∀ j, j ≤ k → ∀ w, w ≠ X j → w ≠ X (j + 1) → P.d w (X j) (X (j + 1)) ≤ R)
    {i : ℕ} (hi : i < k)
    (hinj : ∀ j, j < k → P.d (X (j + 1)) (X j) (X (j + 2)) = P.d (X (i + 1)) (X i) (X (i + 2)) →
      j = i) :
    P.q (P.d (X (i + 1)) (X i) (X (i + 2))) (X 0) (X (k + 1)) = 1 := by
  obtain ⟨n1, n2, e⟩ := chain_value hR hadj hbig hi
  have b := hbig i hi
  unfold q
  rw [finsum_eq_single _ (X (i + 1))]
  · unfold ind
    rw [if_pos ⟨n1, n2, e⟩]
  · intro w hw
    unfold ind
    rw [if_neg]
    rintro ⟨w0, w1, hd⟩
    by_cases hx : ∀ j, j ≤ k + 1 → w ≠ X j
    · have := chain_other hR hadj hbig hsmall hx
      omega
    · simp only [not_forall, not_not] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact w0 rfl
      obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rcases Nat.lt_or_ge j k with hlt | hge
      · obtain ⟨-, -, e'⟩ := chain_value hR hadj hbig hlt
        have := hinj j hlt (e'.symm.trans hd)
        subst this
        exact hw rfl
      · obtain rfl : j = k := by omega
        exact w1 rfl

end Chain

/-! ### Products of two twists -/

theorem exists_many_levels {a b : W} (hab : a ≠ b) {Ta Tb : G} (ha : Ta • a = a) (hb : Tb • b = b)
    (ua : ∀ R, ∃ m : ℕ, R < P.d a b (Ta ^ m • b)) (ub : ∀ R, ∃ m : ℕ, R < P.d b a (Tb ^ m • a))
    {k : ℕ} (hk : Odd k) :
    ∃ f ∈ Subgroup.closure ({Ta, Tb} : Set G), ∃ L : Finset ℕ, L.card = k ∧
      (∀ l ∈ L, 2 * P.t < l) ∧ ∀ l ∈ L, P.q l b (f • b) = 1 := by
  classical
  -- a common bound for the pair `a, b`
  obtain ⟨R, hR, hRab⟩ : ∃ R, 2 * P.t ≤ R ∧ ∀ w, w ≠ a → w ≠ b → P.d w a b ≤ R := by
    refine ⟨2 * P.t + ∑ w ∈ (P.fin a b).toFinset, P.d w a b, by omega, fun w wa wb => ?_⟩
    by_cases hw : P.t < P.d w a b
    · have hm : w ∈ (P.fin a b).toFinset := (Set.Finite.mem_toFinset _).2 ⟨wa, wb, hw⟩
      have := Finset.single_le_sum (f := fun w => P.d w a b) (fun _ _ => Nat.zero_le _) hm
      omega
    · omega
  -- the alternating circles and twists
  let c : ℕ → W := fun j => if Even j then b else a
  let T : ℕ → G := fun j => if Even j then Tb else Ta
  have hc2 : ∀ j, c (j + 2) = c j := by
    intro j
    simp only [c, Nat.even_add, even_two, iff_true]
  have hTc : ∀ j, T j • c j = c j := by
    intro j
    by_cases hj : Even j
    · simp only [c, T, if_pos hj, hb]
    · simp only [c, T, if_neg hj, ha]
  have hTpow : ∀ j (m : ℕ), T j ^ m • c j = c j := by
    intro j m
    induction m with
    | zero => rw [pow_zero, one_smul]
    | succ m ih => rw [pow_succ, mul_smul, hTc, ih]
  have hTmem : ∀ j, T j ∈ Subgroup.closure ({Ta, Tb} : Set G) := by
    intro j
    apply Subgroup.subset_closure
    by_cases hj : Even j
    · simp [T, hj]
    · simp [T, hj]
  have hcne : ∀ j, c j ≠ c (j + 1) := by
    intro j
    by_cases hj : Even j
    · have : ¬ Even (j + 1) := by rw [Nat.even_add_one]; exact not_not.2 hj
      simp only [c, if_pos hj, if_neg this]
      exact hab.symm
    · have : Even (j + 1) := by rw [Nat.even_add_one]; exact hj
      simp only [c, if_neg hj, if_pos this]
      exact hab
  have hcsmall : ∀ j w, w ≠ c j → w ≠ c (j + 1) → P.d w (c j) (c (j + 1)) ≤ R := by
    intro j w
    by_cases hj : Even j
    · have : ¬ Even (j + 1) := by rw [Nat.even_add_one]; exact not_not.2 hj
      simp only [c, if_pos hj, if_neg this]
      intro h1 h2
      rw [P.symm]
      exact hRab w h2 h1
    · have : Even (j + 1) := by rw [Nat.even_add_one]; exact hj
      simp only [c, if_neg hj, if_pos this]
      exact fun h1 h2 => hRab w h1 h2
  -- the value at the `j`-th place for the exponent `m`
  let v : ℕ → ℕ → ℕ := fun j m => P.d (c (j + 1)) (c j) (T (j + 1) ^ m • c j)
  have hv : ∀ j r, ∃ m, r < v j m := by
    intro j r
    by_cases hj : Even j
    · have h1 : ¬ Even (j + 1) := by rw [Nat.even_add_one]; exact not_not.2 hj
      simpa only [v, c, T, if_pos hj, if_neg h1] using ua r
    · have h1 : Even (j + 1) := by rw [Nat.even_add_one]; exact hj
      simpa only [v, c, T, if_neg hj, if_pos h1] using ub r
  choose e he using hv
  let m : ℕ → ℕ := fun j => Nat.rec (e 0 R) (fun i r => e (i + 1) (max R (v i r))) j
  have m0 : m 0 = e 0 R := rfl
  have ms : ∀ i, m (i + 1) = e (i + 1) (max R (v i (m i))) := fun _ => rfl
  have hmR : ∀ j, R < v j (m j) := by
    intro j
    cases j with
    | zero => rw [m0]; exact he 0 R
    | succ i =>
      rw [ms]
      exact lt_of_le_of_lt (le_max_left _ _) (he (i + 1) _)
  have hmono : StrictMono fun j => v j (m j) := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    change v i (m i) < v (i + 1) (m (i + 1))
    rw [ms]
    exact lt_of_le_of_lt (le_max_right _ _) (he (i + 1) _)
  -- the partial products
  let u : ℕ → G := fun j => Nat.rec 1 (fun i g => g * T (i + 1) ^ m i) j
  have u0 : u 0 = 1 := rfl
  have us : ∀ i, u (i + 1) = u i * T (i + 1) ^ m i := fun _ => rfl
  have humem : ∀ j, u j ∈ Subgroup.closure ({Ta, Tb} : Set G) := by
    intro j
    induction j with
    | zero => rw [u0]; exact Subgroup.one_mem _
    | succ i ih => rw [us]; exact Subgroup.mul_mem _ ih (Subgroup.pow_mem _ (hTmem _) _)
  let X : ℕ → W := fun j => u j • c j
  have X1 : ∀ j, X (j + 1) = u j • c (j + 1) := by
    intro j
    change u (j + 1) • c (j + 1) = _
    rw [us, mul_smul, hTpow]
  have X2 : ∀ j, X (j + 2) = u j • T (j + 1) ^ m j • c j := by
    intro j
    rw [X1 (j + 1), us, mul_smul, hc2]
  have hval : ∀ j, P.d (X (j + 1)) (X j) (X (j + 2)) = v j (m j) := by
    intro j
    rw [X1, X2]
    exact P.equiv _ _ _ _
  have hadj : ∀ j, j ≤ k → X j ≠ X (j + 1) := by
    intro j _ h
    rw [X1] at h
    exact hcne j (smul_left_cancel _ h)
  have hbig : ∀ j, j < k → R < P.d (X (j + 1)) (X j) (X (j + 2)) := by
    intro j _
    rw [hval]
    exact hmR j
  have hsmall : ∀ j, j ≤ k → ∀ w, w ≠ X j → w ≠ X (j + 1) → P.d w (X j) (X (j + 1)) ≤ R := by
    intro j _ w h1 h2
    obtain ⟨w, rfl⟩ : ∃ w', w = u j • w' := ⟨(u j)⁻¹ • w, (smul_inv_smul _ _).symm⟩
    rw [X1] at h2 ⊢
    change P.d (u j • w) (u j • c j) (u j • c (j + 1)) ≤ R
    rw [P.equiv]
    exact hcsmall j w (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))
  have hX0 : X 0 = b := by
    change u 0 • c 0 = b
    rw [u0, one_smul]
    simp [c]
  have hXk : X (k + 1) = u k • b := by
    rw [X1]
    have : Even (k + 1) := hk.add_one
    simp only [c, if_pos this]
  refine ⟨u k, humem k, (Finset.range k).image fun j => v j (m j), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_range]
  · intro l hl
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl
    have := hmR j
    omega
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
    have hi' : i < k := Finset.mem_range.1 hi
    have := chain_q hR hadj hbig hsmall hi' (fun j _ h => by
      rw [hval, hval] at h
      exact hmono.injective h)
    rwa [hval, hX0, hXk] at this

end ProjSystem

/-! ### Infinitely many systems for one group -/

section Limit

variable {L : ℕ → Finset ℕ}

/-- The filter of all sets of pairs `(n, l)`, `l ∈ L n`, that miss a bounded number of pairs for
each `n`. -/
def bddFilter (L : ℕ → Finset ℕ) : Filter ((n : ℕ) × {l // l ∈ L n}) where
  sets := {S | ∃ C : ℕ, ∀ n, {i : {l // l ∈ L n} | (⟨n, i⟩ : (n : ℕ) × {l // l ∈ L n}) ∉ S}.ncard ≤ C}
  univ_sets := ⟨0, fun n => by simp⟩
  sets_of_superset := by
    rintro S S' ⟨C, hC⟩ hSS
    refine ⟨C, fun n => le_trans (Set.ncard_le_ncard
      (t := {i | (⟨n, i⟩ : (n : ℕ) × {l // l ∈ L n}) ∉ S}) ?_ (Set.toFinite _)) (hC n)⟩
    intro i hi h
    exact hi (hSS h)
  inter_sets := by
    rintro S S' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun n => ?_⟩
    refine le_trans (Set.ncard_le_ncard (t := {i | (⟨n, i⟩ : (n : ℕ) × {l // l ∈ L n}) ∉ S} ∪
      {i | (⟨n, i⟩ : (n : ℕ) × {l // l ∈ L n}) ∉ S'}) ?_ (Set.toFinite _)) ?_
    · intro i hi
      by_contra hc
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
      exact hi hc
    · exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hC n) (hC' n))

theorem bddFilter_neBot (hL : ∀ n, n ≤ (L n).card) : (bddFilter L).NeBot := by
  rw [Filter.neBot_iff]
  intro h
  have : (∅ : Set ((n : ℕ) × {l // l ∈ L n})) ∈ bddFilter L := by rw [h]; exact Filter.mem_bot
  obtain ⟨C, hC⟩ := this
  have h1 := hC (C + 1)
  have h2 : {i : {l // l ∈ L (C + 1)} |
      (⟨C + 1, i⟩ : (n : ℕ) × {l // l ∈ L n}) ∉ (∅ : Set ((n : ℕ) × {l // l ∈ L n}))} =
      Set.univ := by
    ext i
    simp
  rw [h2, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  have := hL (C + 1)
  omega

/-- **The abstract criterion.** Let a group act on infinitely many strong projection systems, with base
points `o n` and finite sets `L n` of levels, at least `n` of them. If for some element `F` the count
is odd at all these levels, then there is a homomorphism onto the group with two elements that is not
trivial on `F`, and that is trivial on all elements that fix almost all base points. -/
theorem exists_hom {G : Type*} [Group G] {W : ℕ → Type*} [∀ n, MulAction G (W n)]
    (P : ∀ n, ProjSystem G (W n)) (o : ∀ n, W n) (L : ℕ → Finset ℕ) (hL : ∀ n, n ≤ (L n).card)
    (hL2 : ∀ n, ∀ l ∈ L n, 2 * (P n).t < l) (F : G)
    (hF : ∀ n, ∀ l ∈ L n, (P n).q l (o n) (F • o n) = 1) :
    ∃ χ : G →* Multiplicative (ZMod 2), χ F = Multiplicative.ofAdd 1 ∧
      ∀ h : G, (∃ N, ∀ n, N ≤ n → h • o n = o n) → χ h = 1 := by
  classical
  haveI := bddFilter_neBot hL
  let U : Ultrafilter ((n : ℕ) × {l // l ∈ L n}) := Ultrafilter.of (bddFilter L)
  have hU : (U : Filter ((n : ℕ) × {l // l ∈ L n})) ≤ bddFilter L := Ultrafilter.of_le _
  let Q : G → ((n : ℕ) × {l // l ∈ L n}) → ZMod 2 :=
    fun g i => (P i.1).q i.2.1 (o i.1) (g • o i.1)
  have hlim : ∀ g, ∃ c : ZMod 2, ∀ᶠ i in (U : Filter _), Q g i = c := by
    intro g
    rcases U.em (fun i => Q g i = 1) with h | h
    · exact ⟨1, h⟩
    · refine ⟨0, h.mono fun i hi => ?_⟩
      have two : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
      exact two _ hi
  choose χ hχ using hlim
  have huniq : ∀ g c, (∀ᶠ i in (U : Filter _), Q g i = c) → χ g = c := by
    intro g c h
    obtain ⟨i, h1, h2⟩ := ((hχ g).and h).exists
    exact h1.symm.trans h2
  have hmul : ∀ g h, χ (g * h) = χ g + χ h := by
    intro g h
    have hgood : {i | Q (g * h) i = Q g i + Q h i} ∈ bddFilter L := by
      refine ⟨21, fun n => ?_⟩
      obtain ⟨E, hE, hE'⟩ := (P n).exists_exceptional (o n) (g • o n) ((g * h) • o n)
      refine le_trans ?_ hE
      rw [← Set.ncard_coe_finset E]
      refine Set.ncard_le_ncard_of_injOn (fun i => i.1) ?_ Subtype.val_injective.injOn
        (Finset.finite_toSet E)
      intro i hi
      by_contra hc
      apply hi
      have h1 := hE' i.1 (hL2 n i.1 i.2) (fun h => hc h)
      rw [mul_smul, (P n).q_smul] at h1
      change (P n).q i.1 (o n) ((g * h) • o n) = _
      rw [mul_smul]
      exact h1
    apply huniq
    filter_upwards [hU hgood, hχ g, hχ h] with i h1 h2 h3
    rw [← h2, ← h3]
    exact h1
  refine ⟨MonoidHom.mk' (fun g => Multiplicative.ofAdd (χ g)) fun g h => ?_, ?_, ?_⟩
  · rw [hmul, ofAdd_add]
  · change Multiplicative.ofAdd (χ F) = _
    rw [huniq F 1 (Filter.Eventually.of_forall fun i => hF i.1 i.2.1 i.2.2)]
  · rintro h ⟨N, hN⟩
    change Multiplicative.ofAdd (χ h) = 1
    rw [huniq h 0 ?_, ofAdd_zero]
    apply hU
    refine ⟨∑ n ∈ Finset.range N, (L n).card, fun n => ?_⟩
    rcases Nat.lt_or_ge n N with hn | hn
    · refine (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
      exact Finset.single_le_sum (f := fun n => (L n).card) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 hn)
    · have : {i : {l // l ∈ L n} |
          (⟨n, i⟩ : (n : ℕ) × {l // l ∈ L n}) ∉ {i | Q h i = 0}} = ∅ := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
        change (P n).q i.1 (o n) (h • o n) = 0
        rw [hN n hn]
        have := hL2 n i.1 i.2
        exact (P n).q_self (by omega) _
      rw [this, Set.ncard_empty]
      exact Nat.zero_le _

/-- The criterion in the language of subgroups. -/
theorem exists_index_two {G : Type*} [Group G] {W : ℕ → Type*} [∀ n, MulAction G (W n)]
    (P : ∀ n, ProjSystem G (W n)) (o : ∀ n, W n) (L : ℕ → Finset ℕ) (hL : ∀ n, n ≤ (L n).card)
    (hL2 : ∀ n, ∀ l ∈ L n, 2 * (P n).t < l) (F : G)
    (hF : ∀ n, ∀ l ∈ L n, (P n).q l (o n) (F • o n) = 1) :
    ∃ K : Subgroup G, K.index = 2 ∧ F ∉ K ∧
      ∀ h : G, (∃ N, ∀ n, N ≤ n → h • o n = o n) → h ∈ K := by
  obtain ⟨χ, h1, h2⟩ := exists_hom P o L hL hL2 F hF
  have hne : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
  refine ⟨χ.ker, ?_, ?_, fun h hh => MonoidHom.mem_ker.2 (h2 h hh)⟩
  · have hs : χ.range = ⊤ := by
      rw [MonoidHom.range_eq_top]
      intro y
      have two : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = Multiplicative.ofAdd 1 := by decide
      rcases two y with rfl | rfl
      · exact ⟨1, map_one χ⟩
      · exact ⟨F, h1⟩
    rw [Subgroup.index_ker, hs, Nat.card_congr Subgroup.topEquiv.toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · intro h
    rw [MonoidHom.mem_ker, h1] at h
    exact hne h

end Limit

end GroupApproximation.LochNess.Twist
