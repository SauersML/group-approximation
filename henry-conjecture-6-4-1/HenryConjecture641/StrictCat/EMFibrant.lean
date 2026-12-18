/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.EMPath

/-!
# `EM A n` has weak units and weak inverses

The strict category `EM A n` (one arrow for each element of the abelian group `A` in dimension `n`)
is fibrant in the sense of S. Henry, arXiv:1807.02627, 6.1.8: a functor `f : U → EM A n` can be
extended along every generating anodyne map `U → U ∪ {x} ∪ {t}`, where the cell `x` of dimension
`m` occurs exactly once in one end `w` of the cell `t` of dimension `m + 1`, and not in the other
end, which is an arrow `a` of `U`.

The proof has three cases.
* `m < n`: all elements are zero, and there is nothing to choose.
* `m = n`: the element of `w` is the element of `x` plus a constant. So there is exactly one choice
  for `x` that gives both ends of `t` the same element.
* `m > n`: the element of `x` has to be that of its source and that of its target, so these two have
  to agree. To see this, go to the category `EMPath A n`, where every functor extends to every
  freely added cell. There the elements at the two ends of `w` differ by as much as those of `x`.
  But `w` and `a` are the ends of `t`, so they are parallel arrows of dimension greater than `n`,
  so they are equal in `EMPath A n`, and the ends of `a` have the same element.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

universe u

open NUCat (Hom Attach Once)

namespace EM

variable {A : Type u} [AddCommGroup A] {n : ℕ}

/-! ### One new cell -/

theorem fills_succ {l : ℕ} (σ : (EM A n).Sphere (l + 1)) (v : A) (hv : l + 1 < n → v = 0)
    (h : n ≤ l → val σ.1.1 = v ∧ val σ.1.2 = v) :
    (EM A n).Fills (l + 1) σ (mk (l + 1) v hv) := by
  have ds : dim σ.1.1 = l := hasDim_iff.mp σ.2.1
  have dt : dim σ.1.2 = l := hasDim_iff.mp σ.2.2.1
  refine ⟨hasDim_iff.mpr rfl, EM.ext ?_ ?_, EM.ext ?_ ?_⟩
  · exact (Nat.min_eq_left l.le_succ).trans ds.symm
  · rcases Nat.lt_or_ge l n with hl | hl
    · rw [val_src_lt hl, val_eq_zero (ds.trans_lt hl)]
    · rw [val_src hl, val_mk, (h hl).1]
  · exact (Nat.min_eq_left l.le_succ).trans dt.symm
  · rcases Nat.lt_or_ge l n with hl | hl
    · rw [val_tgt_lt hl, val_eq_zero (dt.trans_lt hl)]
    · rw [val_tgt hl, val_mk, (h hl).2]

section Extend

variable {U V : NUCat.{u}} {i : Hom U V} {m : ℕ} {σ : U.Sphere m} {x : V.carrier}

/-- A functor to `EM A n` extends to one more cell as soon as an element of `A` is given that fits
to the two ends of the cell. -/
theorem exists_extend (hi : Attach i m σ x) (f : Hom U (EM A n)) (v : A) (hv : m < n → v = 0)
    (h : (EM A n).Fills m (σ.map f) (mk m v hv)) :
    ∃ g : Hom V (EM A n), (∀ a, g.toFun (i.toFun a) = f.toFun a) ∧ value g x = v := by
  obtain ⟨g, ⟨hg, hx⟩, -⟩ := hi.free (EM A n) f (mk m v hv) h
  exact ⟨g, fun a => congrFun (congrArg Hom.toFun hg) a, congrArg val hx⟩

/-- Up to dimension `n` every element fits. -/
theorem exists_extend_le (hi : Attach i m σ x) (hm : m ≤ n) (f : Hom U (EM A n)) (v : A)
    (hv : m < n → v = 0) :
    ∃ g : Hom V (EM A n), (∀ a, g.toFun (i.toFun a) = f.toFun a) ∧ value g x = v := by
  refine exists_extend hi f v hv ?_
  cases m with
  | zero => exact hasDim_iff.mpr rfl
  | succ l => exact fills_succ _ v hv fun hl => absurd hl (by omega)

/-- Every functor to `EMPath A n` extends to one more cell. -/
theorem exists_extend_path (hi : Attach i m σ x) (f : Hom U (EMPath A n)) :
    ∃ g : Hom V (EMPath A n), ∀ a, g.toFun (i.toFun a) = f.toFun a := by
  obtain ⟨d, hd⟩ := EMPath.exists_fills (σ.map f)
  obtain ⟨g, ⟨hg, -⟩, -⟩ := hi.free (EMPath A n) f d hd
  exact ⟨g, fun a => congrFun (congrArg Hom.toFun hg) a⟩

end Extend

/-! ### A composite that contains `x` once -/

section Once

variable {U V : NUCat.{u}} {i : Hom U V} {x w : V.carrier}

/-- The element of the composite is the element of `x` plus a constant. -/
theorem once_value (h : Once i x w) (f : Hom U (EM A n)) :
    ∃ c : A, ∀ g : Hom V (EM A n), (∀ a, g.toFun (i.toFun a) = f.toFun a) →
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
      rw [value_comp_lt g hk, hc g hg, e, add_comm (value f a), add_assoc]
    · refine ⟨c, fun g hg => ?_⟩
      rw [value_comp_ge g hk, value_glue g hk h, hc g hg]

/-- The elements at the ends of the composite differ by as much as those at the ends of `x`. -/
theorem once_dif (h : Once i x w) (g : Hom V (EMPath A n))
    (hg : ∀ a, EMPath.dif (g.toFun (i.toFun a)) = 0) :
    EMPath.dif (g.toFun w) = EMPath.dif (g.toFun x) := by
  induction h with
  | self => rfl
  | left k w a h _ ih =>
    obtain ⟨h', e⟩ := g.map_comp k w (i.toFun a) h
    refine (congrArg EMPath.dif e).trans (Eq.trans ?_ ih)
    rcases Nat.lt_or_ge n k with hk | hk
    · exact PathCell.comp_dif_gt _ _ hk
    · refine (PathCell.comp_dif_le _ _ hk).trans ?_
      exact (congrArg (EMPath.dif (g.toFun w) + ·) (hg a)).trans (add_zero _)
  | right k w a h _ ih =>
    obtain ⟨h', e⟩ := g.map_comp k (i.toFun a) w h
    refine (congrArg EMPath.dif e).trans (Eq.trans ?_ ih)
    rcases Nat.lt_or_ge n k with hk | hk
    · exact (PathCell.comp_dif_gt _ _ hk).trans ((PathCell.glue_iff.mp h').2.2 hk).2
    · refine (PathCell.comp_dif_le _ _ hk).trans ?_
      exact (congrArg (· + EMPath.dif (g.toFun w)) (hg a)).trans (zero_add _)

end Once

end EM

/-- **`EM A n` is fibrant** (S. Henry, arXiv:1807.02627, 6.1.8). -/
theorem EM_fibrant (A : Type u) [AddCommGroup A] (n : ℕ) : NUCat.Fibrant (EM A n) := by
  intro U V W i j m x t h f
  obtain ⟨-, ⟨σ, hi⟩, ⟨τ, hj⟩, once⟩ := h
  have hs : W.str.src m t = j.toFun τ.1.1 := hj.fills.2.1
  have ht : W.str.tgt m t = j.toFun τ.1.2 := hj.fills.2.2
  -- `w` and `i a` are the two ends of `t`, in one of the two orders
  obtain ⟨w, a, hw, hwa⟩ : ∃ w a, Once i x w ∧
      ((j.toFun w = j.toFun τ.1.1 ∧ j.toFun (i.toFun a) = j.toFun τ.1.2) ∨
        (j.toFun w = j.toFun τ.1.2 ∧ j.toFun (i.toFun a) = j.toFun τ.1.1)) := by
    rcases once with ⟨w, a, hw, e₁, e₂⟩ | ⟨w, a, hw, e₁, e₂⟩
    · exact ⟨w, a, hw, Or.inl ⟨e₁.trans hs, e₂.trans ht⟩⟩
    · exact ⟨w, a, hw, Or.inr ⟨e₁.trans ht, e₂.trans hs⟩⟩
  -- it is enough to fill `x` so that both ends of `t` get the same element
  obtain ⟨g, hg, e⟩ : ∃ g : Hom V (EM A n), (∀ b, g.toFun (i.toFun b) = f.toFun b) ∧
      EM.value g τ.1.1 = EM.value g τ.1.2 := by
    rcases Nat.lt_trichotomy m n with hm | hm | hm
    · obtain ⟨g, hg, -⟩ := EM.exists_extend_le hi hm.le f 0 fun _ => rfl
      exact ⟨g, hg, by rw [EM.value_eq_zero g τ.2.1 hm, EM.value_eq_zero g τ.2.2.1 hm]⟩
    · obtain ⟨c, hc⟩ := EM.once_value hw f
      obtain ⟨g, hg, hx⟩ := EM.exists_extend_le hi hm.le f (EM.value f a - c)
        fun h' => absurd h' (by omega)
      obtain ⟨k, hk⟩ := EM.exists_extend_path hj (g.comp (EM.diag A n))
      have same : ∀ b b', j.toFun b = j.toFun b' → EM.value g b = EM.value g b' :=
        fun b b' e => congrArg EMPath.val
          ((hk b).symm.trans ((congrArg k.toFun e).trans (hk b')))
      have e : EM.value g w = EM.value g (i.toFun a) := by
        have e' : EM.value g (i.toFun a) = EM.value f a := congrArg EM.val (hg a)
        rw [hc g hg, hx, sub_add_cancel, e']
      refine ⟨g, hg, ?_⟩
      rcases hwa with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [← same _ _ h₁, ← same _ _ h₂, e]
      · rw [← same _ _ h₁, ← same _ _ h₂, e]
    · cases m with
      | zero => exact absurd hm (Nat.not_lt_zero n)
      | succ l =>
        have hl : n ≤ l := Nat.le_of_lt_succ hm
        obtain ⟨g', hg'⟩ := EM.exists_extend_path hi (f.comp (EM.diag A n))
        obtain ⟨k, hk⟩ := EM.exists_extend_path hj g'
        have e : g'.toFun τ.1.1 = g'.toFun τ.1.2 := EMPath.eq_of_parallel hm (τ.2.map g')
        have same : ∀ b b', j.toFun b = j.toFun b' → g'.toFun b = g'.toFun b' :=
          fun b b' e => (hk b).symm.trans ((congrArg k.toFun e).trans (hk b'))
        have ewa : g'.toFun w = g'.toFun (i.toFun a) := by
          rcases hwa with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · rw [same _ _ h₁, same _ _ h₂, e]
          · rw [same _ _ h₁, same _ _ h₂, e]
        have zero : ∀ b, EMPath.dif (g'.toFun (i.toFun b)) = 0 :=
          fun b => congrArg EMPath.dif (hg' b)
        have hx : EMPath.dif (g'.toFun x) = 0 := by
          rw [← EM.once_dif hw g' zero, ewa, zero a]
        have hf := hi.fills.map g'
        have e₁ : EM.value f σ.1.1 = EMPath.val (g'.toFun x) := by
          have e' : EMPath.val (g'.toFun (i.toFun σ.1.1)) = EM.value f σ.1.1 :=
            congrArg EMPath.val (hg' σ.1.1)
          rw [← e']
          exact (congrArg EMPath.val hf.2.1).symm.trans (PathCell.src_val_ge _ hl)
        have e₂ : EM.value f σ.1.2 = EMPath.val (g'.toFun x) := by
          have e' : EMPath.val (g'.toFun (i.toFun σ.1.2)) = EM.value f σ.1.2 :=
            congrArg EMPath.val (hg' σ.1.2)
          rw [← e']
          exact (congrArg EMPath.val hf.2.2).symm.trans (PathCell.tgt_val_of_dif _ hl hx)
        obtain ⟨g, hg, -⟩ := EM.exists_extend hi f (EM.value f σ.1.1)
          (fun h' => absurd h' (by omega))
          (EM.fills_succ _ _ _ fun _ => ⟨rfl, e₂.trans e₁.symm⟩)
        refine ⟨g, hg, ?_⟩
        rw [← EM.value_src g le_rfl τ.1.1, (τ.2.2.2 n hm).1, EM.value_src g le_rfl]
  obtain ⟨g', hg', -⟩ := EM.exists_extend hj g (EM.value g τ.1.1)
    (fun h' => EM.value_eq_zero g τ.2.1 (by omega))
    (EM.fills_succ _ _ _ fun _ => ⟨rfl, e.symm⟩)
  exact ⟨g', Hom.ext (funext fun b => (hg' (i.toFun b)).trans (hg b))⟩

end HenryConjecture641.Lib
