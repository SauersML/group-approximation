import GroupApproximation.StrictCat.EMFibrant
import GroupApproximation.StrictCat.Poly.Extend
import GroupApproximation.StrictCat.Poly.PolyCat

/-!
# The polygraph of the category `EM A n` is fibrant

`Polygraph.fibrant_ofCat_EM`: maps of polygraphs to `N(EM A n)` extend along the anodyne maps, for
every abelian group `A` and every `n`. For categories instead of polygraphs this is `EM_fibrant`;
fibrant polygraphs are those of S. Henry, arXiv:1807.02627, 6.1.1.

A map to `N(C)` is the same as a functor to `C`, so it is enough to extend a functor `f` from `L`
to `EM A n` along an anodyne map from `L` to `M` (`EM.exists_extension`). The new generators are
`x`, of dimension `m`, and `t`, of dimension `m + 1`. As a functor to the larger category
`EMPath A n` the functor extends at once, because there every sphere can be filled, and for `m = n`
the element at `x` can be prescribed (`EMPath.exists_extension`). An arrow of `EMPath A n` lies in
`EM A n` if its second element `dif` is 0. The element `dif` is a functor to `EM A (n + 1)`, so it
is enough to look at the generators, that is, at `x` and `t`.

* If `m > n`, then the two ends of `t` have the same image, because in `EMPath A n` parallel arrows
  of dimension greater than `n` are equal. One of them comes from `L`, and in the other one `x`
  occurs once. So `dif` is 0 at `x`, and then at `t`.
* If `m = n`, then `dif` at `t` is the difference of the elements at the two ends of `t`. It becomes
  0 by the right choice of the element at `x`.
* If `m < n`, then there is nothing to show.
-/

set_option autoImplicit false

open CategoryTheory

namespace Simpson

universe u

/-! ## Functors through an injective functor -/

/-- If `d` is injective, and every value of `g` is a value of `d`, then `g` factors through `d`. -/
theorem NUCat.exists_factor {C D E : NUCat.{u}} (d : NUCat.Hom D E)
    (hd : Function.Injective d.toFun) (g : NUCat.Hom C E) (v : C.carrier → D.carrier)
    (hv : ∀ x, d.toFun (v x) = g.toFun x) : ∃ k : NUCat.Hom C D, k.comp d = g := by
  have hs (k : ℕ) (x : C.carrier) : v (C.str.src k x) = D.str.src k (v x) :=
    hd ((hv _).trans ((g.map_src k x).trans
      ((congrArg (E.str.src k) (hv x)).symm.trans (d.map_src k (v x)).symm)))
  have ht (k : ℕ) (x : C.carrier) : v (C.str.tgt k x) = D.str.tgt k (v x) :=
    hd ((hv _).trans ((g.map_tgt k x).trans
      ((congrArg (E.str.tgt k) (hv x)).symm.trans (d.map_tgt k (v x)).symm)))
  refine ⟨⟨v, hs, ht, fun k x y h => ?_, fun m x hx => ?_⟩, NUCat.Hom.ext (funext hv)⟩
  · have h' : D.str.tgt k (v x) = D.str.src k (v y) :=
      (ht k x).symm.trans ((congrArg v h).trans (hs k y))
    obtain ⟨h₁, e₁⟩ := g.map_comp k x y h
    obtain ⟨h₂, e₂⟩ := d.map_comp k (v x) (v y) h'
    exact ⟨h', hd ((hv _).trans (e₁.trans
      ((InfCat.comp_congr (hv x) (hv y) h₂ h₁).symm.trans e₂.symm)))⟩
  · have e : E.str.HasDim m (d.toFun (v x)) := by
      rw [hv]
      exact g.map_dim m x hx
    exact EM.hasDim_of_map d e

/-! ## The second element as a functor -/

namespace PathCell

variable {A : Type u} [AddCommGroup A] {n : ℕ}

/-- The second element of an arrow of `EMPath A n`. It is 0 up to dimension `n`. -/
def toDif (x : PathCell A n) : EMCell A (n + 1) :=
  ⟨x.dim, x.dif, fun h => x.flat (Nat.le_of_lt_succ h)⟩

theorem toDif_src (k : ℕ) (x : PathCell A n) : toDif (src k x) = EMCell.bd k (toDif x) := by
  refine EMCell.ext rfl ?_
  rcases Nat.lt_or_ge n k with hk | hk
  · exact (src_dif_gt x hk).trans (EMCell.val_bd_ge (Nat.succ_le_of_lt hk) (toDif x)).symm
  · exact (src_dif_le x hk).trans (EMCell.val_bd_lt (Nat.lt_succ_of_le hk) (toDif x)).symm

theorem toDif_tgt (k : ℕ) (x : PathCell A n) : toDif (tgt k x) = EMCell.bd k (toDif x) := by
  refine EMCell.ext rfl ?_
  rcases Nat.lt_or_ge n k with hk | hk
  · exact (tgt_dif_gt x hk).trans (EMCell.val_bd_ge (Nat.succ_le_of_lt hk) (toDif x)).symm
  · exact (tgt_dif_le x hk).trans (EMCell.val_bd_lt (Nat.lt_succ_of_le hk) (toDif x)).symm

theorem toDif_comp (k : ℕ) (x y : PathCell A n) :
    toDif (comp k x y) = EMCell.cp k (toDif x) (toDif y) := by
  refine EMCell.ext rfl ?_
  rcases Nat.lt_or_ge n k with hk | hk
  · exact (comp_dif_gt x y hk).trans
      (EMCell.val_cp_ge (Nat.succ_le_of_lt hk) (toDif x) (toDif y)).symm
  · exact (comp_dif_le x y hk).trans
      (EMCell.val_cp_lt (Nat.lt_succ_of_le hk) (toDif x) (toDif y)).symm

end PathCell

/-- The functor that takes an arrow of `EMPath A n` to its second element. -/
def EMPath.toDif (A : Type u) [AddCommGroup A] (n : ℕ) :
    NUCat.Hom (EMPath A n) (EM A (n + 1)) where
  toFun := PathCell.toDif
  map_src := PathCell.toDif_src
  map_tgt := PathCell.toDif_tgt
  map_comp k x y h := ⟨(PathCell.toDif_tgt k x).symm.trans
    ((congrArg PathCell.toDif h).trans (PathCell.toDif_src k y)), PathCell.toDif_comp k x y⟩
  map_dim _ _ h := EMCell.hasDim_iff.mpr (PathCell.hasDim_iff.mp h)

/-- The functor that takes every arrow to the element 0. -/
noncomputable def EM.zero (C : NUCat.{u}) (A : Type u) [AddCommGroup A] (n : ℕ) :
    NUCat.Hom C (EM A n) where
  toFun x := EM.mk (C.dim x) 0 fun _ => rfl
  map_src k x := by
    refine EM.ext (C.dim_bd false k x) ?_
    change (0 : A) = if k < n then (0 : A) else 0
    exact (ite_self _).symm
  map_tgt k x := by
    refine EM.ext (C.dim_bd true k x) ?_
    change (0 : A) = if k < n then (0 : A) else 0
    exact (ite_self _).symm
  map_comp k x y h := by
    have e : min k (C.dim x) = min k (C.dim y) :=
      (C.dim_bd true k x).symm.trans ((congrArg C.dim h).trans (C.dim_bd false k y))
    refine ⟨EM.ext e rfl, EM.ext (C.dim_comp k x y h) ?_⟩
    change (0 : A) = if k < n then (0 : A) + 0 else 0
    rw [add_zero, ite_self]
  map_dim m x h := by
    have e : C.dim x = m := NUCat.dim_eq_iff.2 h
    exact EM.hasDim_iff.mpr e

variable {A : Type u} [AddCommGroup A] {n : ℕ}

theorem EM.diag_injective : Function.Injective (EM.diag A n).toFun := fun _ _ e =>
  EM.ext (congrArg (fun z : (EMPath A n).carrier => PathCell.dim z) e) (congrArg EMPath.val e)

/-- A functor to `EMPath A n` whose second element is always 0 is a functor to `EM A n`. -/
theorem EMPath.exists_diag {C : NUCat.{u}} (g : NUCat.Hom C (EMPath A n))
    (h : ∀ x, EMPath.dif (g.toFun x) = 0) :
    ∃ k : NUCat.Hom C (EM A n), k.comp (EM.diag A n) = g :=
  NUCat.exists_factor (EM.diag A n) EM.diag_injective g
    (fun x => EM.mk (PathCell.dim (g.toFun x)) (EMPath.val (g.toFun x))
      (PathCell.low (g.toFun x)))
    fun x => PathCell.ext rfl rfl (h x).symm

/-! ## Extending a functor to `EMPath A n` -/

/-- Every sphere can be filled; in dimension `n` the element of the filler can be prescribed. -/
theorem EMPath.exists_fills_val {m : ℕ} (σ : (EMPath A n).Sphere m) (v : A) :
    ∃ d, (EMPath A n).Fills m σ d ∧ (m = n → EMPath.val d = v) := by
  by_cases hm : m = n
  · cases m with
    | zero =>
      let d : PathCell A n := ⟨0, v, 0, fun h => absurd h (by omega), fun _ => rfl⟩
      have hd : (PathCell.infCat A n).HasDim 0 d := PathCell.hasDim_iff.mpr rfl
      exact ⟨d, hd, fun _ => rfl⟩
    | succ l =>
      obtain ⟨⟨s, t⟩, h⟩ := σ
      have ds : PathCell.dim s = l := PathCell.hasDim_iff.mp h.1
      have dt : PathCell.dim t = l := PathCell.hasDim_iff.mp h.2.1
      have hl : l < n := by omega
      let d : PathCell A n := ⟨l + 1, v, 0, fun h => absurd h (by omega), fun _ => rfl⟩
      have hd : (PathCell.infCat A n).HasDim (l + 1) d := PathCell.hasDim_iff.mpr rfl
      have h₁ : PathCell.src l d = s := by
        refine PathCell.ext ((Nat.min_eq_left l.le_succ).trans ds.symm) ?_ ?_
        · rw [PathCell.src_val_lt _ hl, PathCell.low s (ds.trans_lt hl)]
        · rw [PathCell.src_dif_le _ hl.le, PathCell.flat s (ds.trans_le hl.le)]
      have h₂ : PathCell.tgt l d = t := by
        refine PathCell.ext ((Nat.min_eq_left l.le_succ).trans dt.symm) ?_ ?_
        · rw [PathCell.tgt_val_lt _ hl, PathCell.low t (dt.trans_lt hl)]
        · rw [PathCell.tgt_dif_le _ hl.le, PathCell.flat t (dt.trans_le hl.le)]
      exact ⟨d, ⟨hd, h₁, h₂⟩, fun _ => rfl⟩
  · obtain ⟨d, hd⟩ := EMPath.exists_fills σ
    exact ⟨d, hd, fun h => absurd h hm⟩

/-- **Every functor to `EMPath A n` extends along a cofibration**, and its element at the new
generators of dimension `n` can be prescribed. -/
theorem EMPath.exists_extension {L M : Polygraph.{u}} {i : L ⟶ M} (hi : Polygraph.Cofibration i)
    (f : NUCat.Hom L.cat (EMPath A n)) (v : A) : ∃ g : NUCat.Hom M.cat (EMPath A n),
      (∀ a, g.toFun (NUCat.Hom.toFun i.functor a) = f.toFun a) ∧
      ∀ y, M.gen y → (∀ a, L.gen a → NUCat.Hom.toFun i.functor a ≠ y) → M.cat.dim y = n →
        EMPath.val (g.toFun y) = v := by
  -- all functors in this square are 0, so it commutes
  have sq : NUCat.Hom.comp i.functor (EM.zero M.cat A n) = f.comp (EM.zero (EMPath A n) A n) :=
    NUCat.Hom.ext (funext fun a =>
      EM.ext ((NUCat.Hom.dim_map i.functor a).trans (f.dim_map a).symm) rfl)
  obtain ⟨g, h₁, -, h₂⟩ := L.isPoly.exists_lift M.isPoly i.functor i.map_gen hi
    (EM.zero (EMPath A n) A n) f (EM.zero M.cat A n) sq
    (fun y e => M.cat.dim y = n → EMPath.val e = v) (by
      intro y _ _ k σ hσ
      have hk : M.cat.dim y = k := EM.hasDim_iff.mp hσ.hasDim
      obtain ⟨e, he, hv⟩ := EMPath.exists_fills_val σ v
      have de : (EMPath A n).dim e = k := NUCat.dim_eq_iff.2 he.hasDim
      exact ⟨e, he, EM.ext (de.trans hk.symm) rfl, fun h => hv (hk.symm.trans h)⟩)
  exact ⟨g, fun a => congrFun (congrArg NUCat.Hom.toFun h₁) a, h₂⟩

/-- If `x` occurs once in `w`, then the element at `w` is the element at `x` plus a constant. This
is `EM.once_value` for functors to `EMPath A n`. -/
theorem EMPath.once_val {U V : NUCat.{u}} {i : NUCat.Hom U V} {x w : V.carrier}
    (h : NUCat.Once i x w) (f : NUCat.Hom U (EM A n)) :
    ∃ c : A, ∀ g : NUCat.Hom V (EMPath A n),
      (∀ a, g.toFun (i.toFun a) = (EM.diag A n).toFun (f.toFun a)) →
        EMPath.val (g.toFun w) = EMPath.val (g.toFun x) + c := by
  induction h with
  | self => exact ⟨0, fun g _ => (add_zero _).symm⟩
  | left k w a h _ ih =>
    obtain ⟨c, hc⟩ := ih
    rcases Nat.lt_or_ge k n with hk | hk
    · refine ⟨c + EM.value f a, fun g hg => ?_⟩
      obtain ⟨h', e⟩ := g.map_comp k w (i.toFun a) h
      have e₁ : EMPath.val (g.toFun (i.toFun a)) = EM.value f a := congrArg EMPath.val (hg a)
      refine (congrArg EMPath.val e).trans ((PathCell.comp_val_lt _ _ hk).trans ?_)
      change EMPath.val (g.toFun w) + EMPath.val (g.toFun (i.toFun a)) = _
      rw [hc g hg, e₁, add_assoc]
    · refine ⟨c, fun g hg => ?_⟩
      obtain ⟨h', e⟩ := g.map_comp k w (i.toFun a) h
      exact (congrArg EMPath.val e).trans ((PathCell.comp_val_ge _ _ hk).trans (hc g hg))
  | right k w a h _ ih =>
    obtain ⟨c, hc⟩ := ih
    rcases Nat.lt_or_ge k n with hk | hk
    · refine ⟨c + EM.value f a, fun g hg => ?_⟩
      obtain ⟨h', e⟩ := g.map_comp k (i.toFun a) w h
      have e₁ : EMPath.val (g.toFun (i.toFun a)) = EM.value f a := congrArg EMPath.val (hg a)
      refine (congrArg EMPath.val e).trans ((PathCell.comp_val_lt _ _ hk).trans ?_)
      change EMPath.val (g.toFun (i.toFun a)) + EMPath.val (g.toFun w) = _
      rw [hc g hg, e₁, add_comm (EM.value f a), add_assoc]
    · refine ⟨c, fun g hg => ?_⟩
      obtain ⟨h', e⟩ := g.map_comp k (i.toFun a) w h
      obtain ⟨-, p₁, p₂⟩ := PathCell.glue_iff.mp h'
      have hd : EMPath.dif (g.toFun (i.toFun a)) = 0 := congrArg EMPath.dif (hg a)
      have e₂ : EMPath.val (g.toFun (i.toFun a)) = EMPath.val (g.toFun w) := by
        rcases Nat.lt_or_eq_of_le hk with hk | hk
        · exact (p₂ hk).1
        · exact ((add_zero _).symm.trans
            (congrArg (EMPath.val (g.toFun (i.toFun a)) + ·) hd.symm)).trans (p₁ hk.symm)
      exact (congrArg EMPath.val e).trans
        ((PathCell.comp_val_ge _ _ hk).trans (e₂.trans (hc g hg)))

/-! ## Extending a functor to `EM A n` along an anodyne map -/

/-- **Functors to `EM A n` extend along the anodyne maps of polygraphs.** -/
theorem EM.exists_extension {L M : Polygraph.{u}} {i : L ⟶ M} {m : ℕ} {x t : M.cat.carrier}
    (h : Polygraph.Anodyne i m x t) (f : NUCat.Hom L.cat (EM A n)) :
    ∃ g : NUCat.Hom M.cat (EM A n),
      ∀ a, g.toFun (NUCat.Hom.toFun i.functor a) = f.toFun a := by
  have dx : M.cat.str.HasDim m x := NUCat.dim_eq_iff.1 h.dim_x
  have dt : M.cat.str.HasDim (m + 1) t := NUCat.dim_eq_iff.1 h.dim_t
  have hm₁ := Nat.lt_succ_self m
  have par : M.cat.Parallel m (M.cat.str.src m t) (M.cat.str.tgt m t) :=
    ⟨M.cat.nonUnital.src_dim m _ t dt hm₁, M.cat.nonUnital.tgt_dim m _ t dt hm₁, fun k hk =>
      ⟨(M.cat.str.src_src_lt t hk).trans (M.cat.str.src_tgt_lt t hk).symm,
        (M.cat.str.tgt_src_lt t hk).trans (M.cat.str.tgt_tgt_lt t hk).symm⟩⟩
  -- `w` and `i a` are the two ends of `t`, in one of the two orders
  obtain ⟨w, a, hw, ends⟩ : ∃ w a, NUCat.Once i.functor x w ∧
      ((M.cat.str.src m t = w ∧ M.cat.str.tgt m t = NUCat.Hom.toFun i.functor a) ∨
        (M.cat.str.tgt m t = w ∧ M.cat.str.src m t = NUCat.Hom.toFun i.functor a)) := by
    rcases h.once with ⟨hw, a, ha⟩ | ⟨hw, a, ha⟩
    · exact ⟨_, a, hw, Or.inl ⟨rfl, ha.symm⟩⟩
    · exact ⟨_, a, hw, Or.inr ⟨rfl, ha.symm⟩⟩
  -- the functor to `EMPath A n`
  obtain ⟨c, hc⟩ := EMPath.once_val hw f
  obtain ⟨g, hg, hx⟩ := EMPath.exists_extension h.cof (f.comp (EM.diag A n)) (EM.value f a - c)
  have old (b : L.cat.carrier) : EMPath.dif (g.toFun (NUCat.Hom.toFun i.functor b)) = 0 :=
    congrArg EMPath.dif (hg b)
  have hd : EMPath.dif (g.toFun w) = EMPath.dif (g.toFun x) := EM.once_dif hw g old
  -- its second element is 0 at `x`
  have x₀ : EMPath.dif (g.toFun x) = 0 := by
    rcases Nat.lt_or_ge n m with hm | hm
    · have e : g.toFun (M.cat.str.src m t) = g.toFun (M.cat.str.tgt m t) :=
        EMPath.eq_of_parallel hm (par.map g)
      rw [← hd]
      rcases ends with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · rw [e₁, e₂] at e
        rw [e]
        exact old a
      · rw [e₁, e₂] at e
        rw [← e]
        exact old a
    · exact PathCell.flat _ ((PathCell.hasDim_iff.mp (g.map_dim m x dx)).trans_le hm)
  -- and at `t`
  have t₀ : EMPath.dif (g.toFun t) = 0 := by
    rcases Nat.lt_trichotomy m n with hm | hm | hm
    · exact PathCell.flat _ ((PathCell.hasDim_iff.mp (g.map_dim (m + 1) t dt)).trans_le hm)
    · have ex : EMPath.val (g.toFun x) = EM.value f a - c :=
        hx x h.gen_x h.new_x (h.dim_x.trans hm)
      have ea : EMPath.val (g.toFun (NUCat.Hom.toFun i.functor a)) = EM.value f a :=
        congrArg EMPath.val (hg a)
      have ew : EMPath.val (g.toFun w) = EMPath.val (g.toFun (NUCat.Hom.toFun i.functor a)) := by
        rw [hc g hg, ex, sub_add_cancel, ea]
      have e₁ : EMPath.val (g.toFun (M.cat.str.src m t)) = EMPath.val (g.toFun t) :=
        (congrArg EMPath.val (g.map_src m t)).trans (PathCell.src_val_ge _ hm.symm.le)
      have e₂ : EMPath.val (g.toFun (M.cat.str.tgt m t)) =
          EMPath.val (g.toFun t) + EMPath.dif (g.toFun t) :=
        (congrArg EMPath.val (g.map_tgt m t)).trans (PathCell.tgt_val_eq _ hm)
      have e : EMPath.val (g.toFun (M.cat.str.src m t)) =
          EMPath.val (g.toFun (M.cat.str.tgt m t)) := by
        rcases ends with ⟨p, q⟩ | ⟨p, q⟩
        · rw [p, q, ew]
        · rw [p, q, ew]
      rw [e₁, e₂] at e
      exact (add_left_cancel ((add_zero _).trans e)).symm
    · have e : EMPath.dif (g.toFun (M.cat.str.src m t)) = EMPath.dif (g.toFun t) :=
        (congrArg EMPath.dif (g.map_src m t)).trans (PathCell.src_dif_gt _ hm)
      rw [← e]
      rcases ends with ⟨p, -⟩ | ⟨-, q⟩
      · rw [p]
        exact hd.trans x₀
      · rw [q]
        exact old a
  -- so it is 0 at all generators, and therefore everywhere
  have gens (y : M.cat.carrier) (hy : M.gen y) : EMPath.dif (g.toFun y) = 0 := by
    rcases h.gens y hy with e | e | ⟨b, -, e⟩
    · rw [e]
      exact x₀
    · rw [e]
      exact t₀
    · rw [← e]
      exact old b
  have all : g.comp (EMPath.toDif A n) = EM.zero M.cat A (n + 1) :=
    M.isPoly.hom_ext fun y hy => EM.ext
      (PathCell.hasDim_iff.mp (g.map_dim _ y (M.cat.hasDim_dim y))) (gens y hy)
  obtain ⟨k, hk⟩ := EMPath.exists_diag g fun y =>
    congrArg EM.val (congrFun (congrArg NUCat.Hom.toFun all) y)
  exact ⟨k, fun b => EM.diag_injective ((congrFun (congrArg NUCat.Hom.toFun hk) _).trans (hg b))⟩

namespace Polygraph

/-- **The polygraph of `EM A n` is fibrant.** -/
theorem fibrant_ofCat_EM (A : Type u) [AddCommGroup A] (n : ℕ) : Fibrant (ofCat (EM A n)) := by
  intro L M i m x t h f
  obtain ⟨g, hg⟩ := EM.exists_extension h (f.functor ≫ out (EM A n))
  obtain ⟨F, ⟨gens, hF⟩, -⟩ := M.isPoly.existsUnique_polyOf g
  obtain ⟨G, -, uniq⟩ := L.isPoly.existsUnique_polyOf (f.functor ≫ out (EM A n))
  refine ⟨({ functor := F, map_gen := gens } : Polygraph.Hom M (ofCat (EM A n))), hom_ext ?_⟩
  refine (uniq (NUCat.Hom.comp i.functor F) ⟨fun y hy => gens _ (i.map_gen y hy), ?_⟩).trans
    (uniq f.functor ⟨f.map_gen, rfl⟩).symm
  exact NUCat.Hom.ext (funext fun b => (congrFun (congrArg NUCat.Hom.toFun hF) _).trans (hg b))

end Polygraph

end Simpson
