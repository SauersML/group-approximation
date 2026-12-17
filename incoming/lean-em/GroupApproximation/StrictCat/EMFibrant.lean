import GroupApproximation.StrictCat.EM
import GroupApproximation.StrictCat.Attach

/-!
# `EM A n` has weak units and weak inverses

The strict category `EM A n` (one arrow for each element of the abelian group `A` in dimension `n`)
is fibrant in the sense of S. Henry, arXiv:1807.02627, 6.1.8: a functor `f : U → EM A n` can be
extended along every generating anodyne map `U → U ∪ {x} ∪ {t}`, where the cell `x` of dimension
`m` occurs exactly once in one end of the cell `t` of dimension `m + 1`, and not in the other.

The proof has three cases.
* `m < n`: all elements are zero, and there is nothing to choose.
* `m = n`: the element of the end that contains `x` is the element of `x` plus a constant. So there
  is exactly one choice for `x` that gives both ends of `t` the same element.
* `m > n`: the element of `x` has to be that of its source and that of its target. These agree,
  since the `n`-ends of the composite that contains `x` differ by exactly this difference, and they
  are the `n`-ends of an arrow of `U`.
-/

set_option autoImplicit false

open CategoryTheory

namespace Simpson

universe u

namespace EM

/-! ### Lower ends, and equal composites -/

theorem src_src_le {X : Type u} (C : InfCat X) {k l : ℕ} (h : k ≤ l) (x : X) :
    C.src k (C.src l x) = C.src k x := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact C.src_src_lt x h
  · subst h
    exact C.src_src_ge x le_rfl

theorem tgt_tgt_le {X : Type u} (C : InfCat X) {k l : ℕ} (h : k ≤ l) (x : X) :
    C.tgt k (C.tgt l x) = C.tgt k x := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact C.tgt_tgt_lt x h
  · subst h
    exact C.tgt_tgt_ge x le_rfl

theorem comp_congr {X : Type u} (C : InfCat X) {k : ℕ} {x x' y y' : X} (hx : x = x')
    (hy : y = y') (h : C.tgt k x = C.src k y) (h' : C.tgt k x' = C.src k y') :
    C.comp k x y h = C.comp k x' y' h' := by
  subst hx
  subst hy
  rfl

variable {A : Type u} [AddCommGroup A] {n : ℕ}

/-! ### One new cell -/

/-- A functor to `EM A n` extends to one more cell as soon as an element of `A` is given that fits
to the two ends of the cell. -/
theorem fill {U V : NUCat.{u}} {i : U ⟶ V} {m : ℕ} {x : V.carrier} (hi : NUCat.Attach i m x)
    (f : U ⟶ EM A n) (v : A) (hv : m < n → v = 0)
    (hval : ∀ l a, m = l + 1 → n ≤ l →
      i.toFun a = V.str.src l x ∨ i.toFun a = V.str.tgt l x → value f a = v) :
    ∃ g : V ⟶ EM A n, (∀ a, g.toFun (i.toFun a) = f.toFun a) ∧ value g x = v := by
  have key : ∀ l a, m = l + 1 → i.toFun a = V.str.src l x ∨ i.toFun a = V.str.tgt l x →
      (EM A n).str.src l (mk m v hv) = f.toFun a := by
    intro l a hl ha
    have hd : U.str.HasDim l a := by
      refine hasDim_of_map i ?_
      rcases ha with ha | ha
      · rw [ha]
        exact V.nonUnital.src_dim l m x hi.dim (by omega)
      · rw [ha]
        exact V.nonUnital.tgt_dim l m x hi.dim (by omega)
    refine EM.ext ?_ ?_
    · rw [dim_src, dim_mk, dim_toFun f hd]
      omega
    · rcases Nat.lt_or_ge l n with h | h
      · rw [val_src_lt h]
        exact (value_eq_zero f hd h).symm
      · rw [val_src h, val_mk]
        exact (hval l a hl h ha).symm
  obtain ⟨g, ⟨hg, hx⟩, -⟩ := hi.free (EM A n) f (mk m v hv) (hasDim_iff.mpr rfl)
    (fun l a hl ha => key l a hl (Or.inl ha)) (fun l a hl ha => key l a hl (Or.inr ha))
  refine ⟨g, fun a => ?_, ?_⟩
  · rw [← hg]
    rfl
  · exact congrArg val hx

/-! ### A composite that contains `x` once -/

/-- The element of the composite is the element of `x` plus a constant. -/
theorem once_value {U V : NUCat.{u}} {i : U ⟶ V} {x w : V.carrier} (h : NUCat.Once i x w)
    (f : U ⟶ EM A n) :
    ∃ c : A, ∀ g : V ⟶ EM A n, (∀ a, g.toFun (i.toFun a) = f.toFun a) →
      value g w = value g x + c := by
  induction h with
  | self => exact ⟨0, fun g _ => (add_zero _).symm⟩
  | left k w a h _ ih =>
    obtain ⟨c, hc⟩ := ih
    rcases Nat.lt_or_ge k n with hk | hk
    · refine ⟨c + value f a, fun g hg => ?_⟩
      have e : value g (i.toFun a) = value f a := congrArg val (hg a)
      rw [value_comp_lt g hk, hc g hg, e, add_assoc]
    · refine ⟨c, fun g hg => ?_⟩
      rw [value_comp_ge g hk, hc g hg]
  | right k w a h _ ih =>
    obtain ⟨c, hc⟩ := ih
    rcases Nat.lt_or_ge k n with hk | hk
    · refine ⟨c + value f a, fun g hg => ?_⟩
      have e : value g (i.toFun a) = value f a := congrArg val (hg a)
      rw [value_comp_lt g hk, hc g hg, e]
      abel
    · refine ⟨c, fun g hg => ?_⟩
      rw [value_comp_ge g hk, value_glue g hk h, hc g hg]

/-- The `n`-ends of `y` come from `U`, and `f` gives them elements that differ by `c`. -/
def Ends {U V : NUCat.{u}} (i : U ⟶ V) (f : U ⟶ EM A n) (y : V.carrier) (c : A) : Prop :=
  ∃ s t : U.carrier, i.toFun s = V.str.src n y ∧ i.toFun t = V.str.tgt n y ∧
    value f t = value f s + c

section Ends

variable {U V : NUCat.{u}} {i : U ⟶ V} {f : U ⟶ EM A n}

theorem ends_of_map (a : U.carrier) : Ends i f (i.toFun a) 0 :=
  ⟨U.str.src n a, U.str.tgt n a, i.map_src n a, i.map_tgt n a, by
    rw [value_tgt f le_rfl, value_src f le_rfl, add_zero]⟩

theorem ends_comp_le (hi : Function.Injective i.toFun) {k : ℕ} (hk : k ≤ n) {y z : V.carrier}
    {c d : A} (hy : Ends i f y c) (hz : Ends i f z d) (h : V.str.tgt k y = V.str.src k z) :
    Ends i f (V.str.comp k y z h) (c + d) := by
  obtain ⟨s, t, hs, ht, e⟩ := hy
  obtain ⟨s', t', hs', ht', e'⟩ := hz
  rcases Nat.lt_or_eq_of_le hk with hk | hk
  · have h₁ : U.str.tgt k s = U.str.src k s' := hi (by
      rw [i.map_tgt, i.map_src, hs, hs', V.str.tgt_src_lt _ hk, V.str.src_src_lt _ hk, h])
    have h₂ : U.str.tgt k t = U.str.src k t' := hi (by
      rw [i.map_tgt, i.map_src, ht, ht', V.str.tgt_tgt_lt _ hk, V.str.src_tgt_lt _ hk, h])
    refine ⟨U.str.comp k s s' h₁, U.str.comp k t t' h₂, ?_, ?_, ?_⟩
    · obtain ⟨p, e₁⟩ := i.map_comp k s s' h₁
      obtain ⟨q, e₂⟩ := V.str.src_comp_gt y z h hk
      rw [e₁, e₂]
      exact comp_congr V.str hs hs' p q
    · obtain ⟨p, e₁⟩ := i.map_comp k t t' h₂
      obtain ⟨q, e₂⟩ := V.str.tgt_comp_gt y z h hk
      rw [e₁, e₂]
      exact comp_congr V.str ht ht' p q
    · rw [value_comp_lt f hk, value_comp_lt f hk, e, e']
      abel
  · subst hk
    have h₁ : t = s' := hi (ht.trans (h.trans hs'.symm))
    refine ⟨s, t', hs.trans (V.str.src_comp _ _ _ h).symm,
      ht'.trans (V.str.tgt_comp _ _ _ h).symm, ?_⟩
    rw [e', ← h₁, e, add_assoc]

theorem ends_comp_gt_left {k : ℕ} (hk : n < k) {y z : V.carrier} {c : A} (hy : Ends i f y c)
    (h : V.str.tgt k y = V.str.src k z) : Ends i f (V.str.comp k y z h) c := by
  obtain ⟨s, t, hs, ht, e⟩ := hy
  refine ⟨s, t, ?_, ?_, e⟩
  · rw [hs, ← V.str.src_src_lt (V.str.comp k y z h) hk, V.str.src_comp, V.str.src_src_lt _ hk]
  · rw [ht, ← V.str.tgt_src_lt (V.str.comp k y z h) hk, V.str.src_comp, V.str.tgt_src_lt _ hk]

theorem ends_comp_gt_right {k : ℕ} (hk : n < k) {y z : V.carrier} {d : A} (hz : Ends i f z d)
    (h : V.str.tgt k y = V.str.src k z) : Ends i f (V.str.comp k y z h) d := by
  obtain ⟨s, t, hs, ht, e⟩ := hz
  refine ⟨s, t, ?_, ?_, e⟩
  · rw [hs, ← V.str.src_tgt_lt (V.str.comp k y z h) hk, V.str.tgt_comp, V.str.src_tgt_lt _ hk]
  · rw [ht, ← V.str.tgt_tgt_lt (V.str.comp k y z h) hk, V.str.tgt_comp, V.str.tgt_tgt_lt _ hk]

/-- The `n`-ends of a composite that contains `x` once differ by as much as those of `x`. -/
theorem once_ends (hi : Function.Injective i.toFun) {x w : V.carrier} (h : NUCat.Once i x w)
    {c : A} (hx : Ends i f x c) : Ends i f w c := by
  induction h with
  | self => exact hx
  | left k w a h _ ih =>
    rcases Nat.lt_or_ge n k with hk | hk
    · exact ends_comp_gt_left hk ih h
    · have e := ends_comp_le hi hk ih (ends_of_map a) h
      rwa [add_zero] at e
  | right k w a h _ ih =>
    rcases Nat.lt_or_ge n k with hk | hk
    · exact ends_comp_gt_right hk ih h
    · have e := ends_comp_le hi hk (ends_of_map a) ih h
      rwa [zero_add] at e

end Ends

/-! ### Both ends of `t` get the same element -/

/-- The first of the two cells can be filled so that `w`, which contains it once, and the parallel
arrow `i a` get the same element. -/
theorem extend_first {U V : NUCat.{u}} {i : U ⟶ V} {m : ℕ} {x : V.carrier}
    (hi : NUCat.Attach i m x) {w : V.carrier} {a : U.carrier} (hw : NUCat.Once i x w)
    (hdw : V.str.HasDim m w) (hda : V.str.HasDim m (i.toFun a))
    (hs : ∀ l < m, V.str.src l w = V.str.src l (i.toFun a))
    (ht : ∀ l < m, V.str.tgt l w = V.str.tgt l (i.toFun a)) (f : U ⟶ EM A n) :
    ∃ g : V ⟶ EM A n, (∀ b, g.toFun (i.toFun b) = f.toFun b) ∧
      value g w = value g (i.toFun a) := by
  rcases Nat.lt_trichotomy m n with h | h | h
  · obtain ⟨g, hg, -⟩ := fill hi f 0 (fun _ => rfl) (fun l _ hl hn _ => by
      exfalso
      omega)
    exact ⟨g, hg, by rw [value_eq_zero g hdw h, value_eq_zero g hda h]⟩
  · obtain ⟨c, hc⟩ := once_value hw f
    obtain ⟨g, hg, hx⟩ := fill hi f (value f a - c) (fun h' => by
      exfalso
      omega) (fun l _ hl hn _ => by
      exfalso
      omega)
    refine ⟨g, hg, ?_⟩
    rw [hc g hg, hx, sub_add_cancel]
    exact (congrArg val (hg a)).symm
  · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    obtain ⟨p, hp⟩ := hi.src l rfl
    obtain ⟨q, hq⟩ := hi.tgt l rfl
    have hl : n ≤ l := by omega
    have hx : Ends i f x (value f q - value f p) := by
      refine ⟨U.str.src n p, U.str.tgt n q, ?_, ?_, ?_⟩
      · rw [i.map_src, hp, src_src_le V.str hl]
      · rw [i.map_tgt, hq, tgt_tgt_le V.str hl]
      · rw [value_tgt f le_rfl, value_src f le_rfl]
        abel
    obtain ⟨s, t, hs', ht', e⟩ := once_ends hi.inj hw hx
    have h₁ : s = U.str.src n a := hi.inj (by rw [hs', i.map_src, hs n h])
    have h₂ : t = U.str.tgt n a := hi.inj (by rw [ht', i.map_tgt, ht n h])
    rw [h₁, h₂, value_tgt f le_rfl, value_src f le_rfl] at e
    have hpq : value f q = value f p :=
      sub_eq_zero.mp (add_left_cancel ((add_zero (value f a)).trans e)).symm
    obtain ⟨g, hg, -⟩ := fill hi f (value f p) (fun h' => by
      exfalso
      omega) (fun l' b hl' _ hb => by
      have e' : l' = l := by omega
      subst e'
      rcases hb with hb | hb
      · rw [hi.inj (hb.trans hp.symm)]
      · rw [hi.inj (hb.trans hq.symm), hpq])
    refine ⟨g, hg, ?_⟩
    rw [← value_src g le_rfl w, hs n h, value_src g le_rfl]

/-- The two ends of a cell come from parallel arrows. -/
theorem parallel_of_ends {V W : NUCat.{u}} {j : V ⟶ W} {m : ℕ} {t : W.carrier}
    (hj : NUCat.Attach j (m + 1) t) {y z : V.carrier}
    (hy : j.toFun y = W.str.src m t ∨ j.toFun y = W.str.tgt m t)
    (hz : j.toFun z = W.str.src m t ∨ j.toFun z = W.str.tgt m t) :
    V.str.HasDim m y ∧ ∀ l < m, V.str.src l y = V.str.src l z ∧ V.str.tgt l y = V.str.tgt l z := by
  have hs : ∀ y, j.toFun y = W.str.src m t ∨ j.toFun y = W.str.tgt m t → ∀ l < m,
      W.str.src l (j.toFun y) = W.str.src l t ∧ W.str.tgt l (j.toFun y) = W.str.tgt l t := by
    intro y hy l hl
    rcases hy with hy | hy
    · rw [hy]
      exact ⟨W.str.src_src_lt t hl, W.str.tgt_src_lt t hl⟩
    · rw [hy]
      exact ⟨W.str.src_tgt_lt t hl, W.str.tgt_tgt_lt t hl⟩
  refine ⟨hasDim_of_map j ?_, fun l hl => ⟨hj.inj ?_, hj.inj ?_⟩⟩
  · rcases hy with hy | hy
    · rw [hy]
      exact W.nonUnital.src_dim m (m + 1) t hj.dim (Nat.lt_succ_self m)
    · rw [hy]
      exact W.nonUnital.tgt_dim m (m + 1) t hj.dim (Nat.lt_succ_self m)
  · rw [j.map_src, j.map_src, (hs y hy l hl).1, (hs z hz l hl).1]
  · rw [j.map_tgt, j.map_tgt, (hs y hy l hl).2, (hs z hz l hl).2]

/-- **Every functor into `EM A n` extends along the generating anodyne maps** (S. Henry,
arXiv:1807.02627, 6.1.8): first a cell `x` is added to `U`, then a cell `t` one dimension higher,
and `x` occurs exactly once in one end of `t`, while the other end comes from `U`. -/
theorem extend_anodyne {U V W : NUCat.{u}} {i : U ⟶ V} {j : V ⟶ W} {m : ℕ} {x : V.carrier}
    {t : W.carrier} (first : NUCat.Attach i m x) (second : NUCat.Attach j (m + 1) t)
    (once : (∃ w a, NUCat.Once i x w ∧ j.toFun w = W.str.src m t ∧
        j.toFun (i.toFun a) = W.str.tgt m t) ∨
      (∃ w a, NUCat.Once i x w ∧ j.toFun w = W.str.tgt m t ∧
        j.toFun (i.toFun a) = W.str.src m t))
    (f : U ⟶ EM A n) : ∃ g : W ⟶ EM A n, i ≫ j ≫ g = f := by
  obtain ⟨w, a, hw, h₁, h₂⟩ : ∃ w a, NUCat.Once i x w ∧
      (j.toFun w = W.str.src m t ∨ j.toFun w = W.str.tgt m t) ∧
      (j.toFun (i.toFun a) = W.str.src m t ∨ j.toFun (i.toFun a) = W.str.tgt m t) ∧
      ∀ b, j.toFun b = W.str.src m t ∨ j.toFun b = W.str.tgt m t → b = w ∨ b = i.toFun a := by
    rcases once with ⟨w, a, hw, e₁, e₂⟩ | ⟨w, a, hw, e₁, e₂⟩
    · refine ⟨w, a, hw, Or.inl e₁, Or.inr e₂, fun b hb => ?_⟩
      exact hb.imp (fun e => second.inj (e.trans e₁.symm))
        (fun e => second.inj (e.trans e₂.symm))
    · refine ⟨w, a, hw, Or.inr e₁, Or.inl e₂, fun b hb => ?_⟩
      exact hb.symm.imp (fun e => second.inj (e.trans e₁.symm))
        (fun e => second.inj (e.trans e₂.symm))
  obtain ⟨h₂, hb⟩ := h₂
  have hp := parallel_of_ends second h₁ h₂
  obtain ⟨g, hg, e⟩ := extend_first first hw hp.1 (parallel_of_ends second h₂ h₁).1
    (fun l hl => (hp.2 l hl).1) (fun l hl => (hp.2 l hl).2) f
  obtain ⟨g', hg', -⟩ := fill second g (value g w)
    (fun hm => value_eq_zero g hp.1 (by omega)) (fun l b hl _ hb' => by
      have e' : l = m := by omega
      subst e'
      rcases hb b hb' with e₁ | e₁
      · rw [e₁]
      · rw [e₁, e])
  refine ⟨g', NUCat.Hom.ext (funext fun y => ?_)⟩
  exact (hg' (i.toFun y)).trans (hg y)

end EM

end Simpson
