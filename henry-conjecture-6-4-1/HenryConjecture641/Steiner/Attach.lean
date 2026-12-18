/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Free
public import HenryConjecture641.StrictCat.Maps

/-!
# One more basis element is one more free cell

Let the complex `K` have one basis element `b` more than the complex `L`, both with a unital,
strongly loop-free basis. Then the category `νK` is `νL` with one cell freely added, the atom of `b`
(`steiner_attach`). And an arrow of the dimension of `b` in which `b` occurs once is built from this
atom by composing with arrows of `νL` (`steiner_once`).

The mathematics is R. Steiner's, *Omega-categories and chain complexes*, arXiv:math/0403237,
Theorems 5.6, 5.7 and 6.1.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

namespace DirCx

variable {L K : DirCx} (i : Incl L K) {b : K.B}

theorem Incl.sum_eq (hb : ∀ a, a ∈ Set.range i.toFun ↔ a ≠ b) {M : Type*} [AddCommMonoid M]
    (F : K.B → M) : ∑ c, F c = F b + ∑ a, F (i.toFun a) := by
  have h : (Finset.univ : Finset K.B) = insert b (Finset.univ.map ⟨i.toFun, i.inj⟩) := by
    ext c
    refine ⟨fun _ => ?_, fun _ => Finset.mem_univ c⟩
    by_cases hc : c = b
    · exact Finset.mem_insert.2 (Or.inl hc)
    · obtain ⟨a, ha⟩ := (hb c).2 hc
      exact Finset.mem_insert.2 (Or.inr (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩))
  have h' : b ∉ Finset.univ.map ⟨i.toFun, i.inj⟩ := by
    intro hm
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 hm
    exact (hb b).1 ⟨a, ha⟩ rfl
  rw [h, Finset.sum_insert h', Finset.sum_map]
  rfl

/-- An arrow that does not contain `b` comes from the smaller complex. -/
theorem Incl.exists_push (hb : ∀ a, a ∈ Set.range i.toFun ↔ a ≠ b) (x : K.Cell)
    (h0 : ∀ e, x.x e b = 0) : ∃ y : L.Cell, i.push y = x := by
  refine ⟨⟨fun e a => x.x e (i.toFun a), fun e => ?_, fun e a => ?_⟩, cell_eq fun e c => ?_⟩
  · have h1 := x.aug e
    rw [Finset.sum_filter, i.sum_eq hb, h0 e, ite_self, zero_add] at h1
    simp only [i.dim_eq] at h1
    rw [Finset.sum_filter]
    exact h1
  · have h1 := x.bdry e (i.toFun a)
    rw [i.sum_eq hb, h0 e, Nat.cast_zero, zero_mul, zero_add] at h1
    simp only [i.d_eq] at h1
    exact h1
  · by_cases hc : c = b
    · subst hc
      rw [i.push_out _ e fun h => (hb c).1 h rfl, h0 e]
    · obtain ⟨a, rfl⟩ := (hb c).2 hc
      rw [i.push_f]

theorem Incl.push_injective {y y' : L.Cell} (h : i.push y = i.push y') : y = y' :=
  cell_eq fun e a => by rw [← i.push_f y e a, h, i.push_f]

theorem cut_cut_le {e : Bool} {n m : ℕ} (x : K.Cell) (h : n ≤ m) :
    (x.cut e m).cut e n = x.cut e n := by
  rcases Nat.eq_or_lt_of_le h with rfl | h'
  · exact Cell.cut_cut_ge x le_rfl
  · exact Cell.cut_cut_lt x h'

/-- Pairs of an arrow of `νL`, seen in `νK`, and its image under a functor are built from the pairs
over the atoms. -/
theorem gen_push {hL : L.Good} {hK : K.Good} {D : NUCat.{0}} (f : L.nu hL ⟶ D)
    {γ : K.B → D.carrier} (hγ : ∀ a, γ (i.toFun a) = f.toFun (atom hL a)) (y : L.Cell) :
    (K.cat.prod D.str).Gen (graph hK γ) (i.push y, f.toFun y) := by
  induction gen_atoms hL y with
  | gen a =>
    have h1 : (i.push (atom hL a), f.toFun (atom hL a)) = graph hK γ (i.toFun a) :=
      Prod.ext (i.functor_atom hL hK a) (hγ a).symm
    rw [h1]
    exact .gen _
  | @comp n x y z h _ _ ih ih' =>
    obtain ⟨a, rfl⟩ := h
    obtain ⟨a₁, e₁⟩ := i.toCh.push_comp n x y a
    obtain ⟨a₂, e₂⟩ := f.map_comp n x y a
    refine .comp (n := n) ?_ ih ih'
    exact InfCat.prod_is_iff.2 ⟨⟨a₁, e₁.symm⟩, ⟨a₂, e₂.symm⟩⟩

/-- **The freeness.** A functor on `νL` and an arrow whose ends fit are the same as a functor on
`νK`. -/
theorem exists_extension {hL : L.Good} {hK : K.Good} (hb : ∀ a, a ∈ Set.range i.toFun ↔ a ≠ b)
    (D : NUCat.{0}) (f : L.nu hL ⟶ D) (d : D.carrier) (hd : D.str.HasDim (K.dim b) d)
    (hs : ∀ m y, K.dim b = m + 1 → i.push y = (atom hK b).cut false m →
      D.str.src m d = f.toFun y)
    (ht : ∀ m y, K.dim b = m + 1 → i.push y = (atom hK b).cut true m →
      D.str.tgt m d = f.toFun y) :
    ∃ g : K.nu hK ⟶ D, (i.functor hL hK ≫ g = f ∧ g.toFun (atom hK b) = d) ∧
      ∀ g' : K.nu hK ⟶ D, (i.functor hL hK ≫ g' = f ∧ g'.toFun (atom hK b) = d) → g' = g := by
  classical
  -- the values on the atoms
  let γ : K.B → D.carrier := fun c =>
    if h : ∃ a, i.toFun a = c then f.toFun (atom hL h.choose) else d
  have hγi : ∀ a, γ (i.toFun a) = f.toFun (atom hL a) := by
    intro a
    have h : ∃ a', i.toFun a' = i.toFun a := ⟨a, rfl⟩
    refine (dite_eq_left h).trans ?_
    rw [i.inj h.choose_spec]
  have hγb : γ b = d := dite_eq_right fun ⟨a, ha⟩ => (hb b).1 ⟨a, ha⟩ rfl
  have hγ : ∀ c, D.str.HasDim (K.dim c) (γ c) := by
    intro c
    by_cases hc : c = b
    · rw [hc, hγb]
      exact hd
    · obtain ⟨a, rfl⟩ := (hb c).2 hc
      rw [hγi, i.dim_eq]
      exact f.map_dim _ _ (isAtom_atom hL a).hasDim
  have hgen := gen_push i (hK := hK) f hγi
  -- the ends of the values fit
  have hs' : ∀ c n, n < K.dim c → (K.cat.prod D.str).Gen (graph hK γ)
      (K.cat.src n (atom hK c), D.str.src n (γ c)) := by
    intro c n hn
    by_cases hc : c = b
    · subst hc
      obtain ⟨m, hm⟩ : ∃ m, K.dim c = m + 1 := ⟨K.dim c - 1, by omega⟩
      obtain ⟨y, hy⟩ := i.exists_push hb ((atom hK c).cut false m) fun e =>
        Cell.cut_gt _ e (by omega)
      have h1 : D.str.src m d = f.toFun y := hs m y hm hy
      have h2 : (i.push (y.cut false n), f.toFun (y.cut false n)) =
          (K.cat.src n (atom hK c), D.str.src n (γ c)) := by
        refine Prod.ext ?_ ?_
        · refine (i.toCh.push_cut false n y).trans ?_
          exact (congrArg (Cell.cut false n) hy).trans (cut_cut_le _ (by omega))
        · refine (f.map_src n y).trans ?_
          rw [← h1, hγb]
          rcases Nat.eq_or_lt_of_le (show n ≤ m by omega) with rfl | h3
          · exact D.str.src_src_ge d le_rfl
          · exact D.str.src_src_lt d h3
      rw [← h2]
      exact hgen _
    · obtain ⟨a, rfl⟩ := (hb c).2 hc
      have h2 : (i.push ((atom hL a).cut false n), f.toFun ((atom hL a).cut false n)) =
          (K.cat.src n (atom hK (i.toFun a)), D.str.src n (γ (i.toFun a))) := by
        refine Prod.ext ?_ ?_
        · exact (i.toCh.push_cut false n _).trans
            (congrArg (Cell.cut false n) (i.functor_atom hL hK a))
        · exact (f.map_src n _).trans (congrArg (D.str.src n) (hγi a).symm)
      rw [← h2]
      exact hgen _
  have ht' : ∀ c n, n < K.dim c → (K.cat.prod D.str).Gen (graph hK γ)
      (K.cat.tgt n (atom hK c), D.str.tgt n (γ c)) := by
    intro c n hn
    by_cases hc : c = b
    · subst hc
      obtain ⟨m, hm⟩ : ∃ m, K.dim c = m + 1 := ⟨K.dim c - 1, by omega⟩
      obtain ⟨y, hy⟩ := i.exists_push hb ((atom hK c).cut true m) fun e =>
        Cell.cut_gt _ e (by omega)
      have h1 : D.str.tgt m d = f.toFun y := ht m y hm hy
      have h2 : (i.push (y.cut true n), f.toFun (y.cut true n)) =
          (K.cat.tgt n (atom hK c), D.str.tgt n (γ c)) := by
        refine Prod.ext ?_ ?_
        · refine (i.toCh.push_cut true n y).trans ?_
          exact (congrArg (Cell.cut true n) hy).trans (cut_cut_le _ (by omega))
        · refine (f.map_tgt n y).trans ?_
          rw [← h1, hγb]
          rcases Nat.eq_or_lt_of_le (show n ≤ m by omega) with rfl | h3
          · exact D.str.tgt_tgt_ge d le_rfl
          · exact D.str.tgt_tgt_lt d h3
      rw [← h2]
      exact hgen _
    · obtain ⟨a, rfl⟩ := (hb c).2 hc
      have h2 : (i.push ((atom hL a).cut true n), f.toFun ((atom hL a).cut true n)) =
          (K.cat.tgt n (atom hK (i.toFun a)), D.str.tgt n (γ (i.toFun a))) := by
        refine Prod.ext ?_ ?_
        · exact (i.toCh.push_cut true n _).trans
            (congrArg (Cell.cut true n) (i.functor_atom hL hK a))
        · exact (f.map_tgt n _).trans (congrArg (D.str.tgt n) (hγi a).symm)
      rw [← h2]
      exact hgen _
  obtain ⟨φ, hφ⟩ := exists_functor hK hγ hs' ht'
  refine ⟨φ, ⟨nu_hom_ext fun a => ?_, (hφ b).trans hγb⟩, ?_⟩
  · refine (congrArg φ.toFun (i.functor_atom hL hK a)).trans ?_
    rw [hφ, hγi]
  · rintro ψ ⟨h1, h2⟩
    refine nu_hom_ext fun c => ?_
    by_cases hc : c = b
    · rw [hc, h2, hφ, hγb]
    · obtain ⟨a, rfl⟩ := (hb c).2 hc
      rw [hφ, hγi, ← h1]
      exact (congrArg ψ.toFun (i.functor_atom hL hK a)).symm

end DirCx

/-- **Steiner's freeness theorem, one cell at a time.** `K` has one basis element `b` more than `L`.
Then the category of `K` is that of `L` with one cell freely added, the atom of `b`. -/
theorem steiner_attach (L K : DirCx) (hL : L.Good) (hK : K.Good) (i : DirCx.Incl L K) (b : K.B)
    (hb : ∀ a, a ∈ Set.range i.toFun ↔ a ≠ b) :
    ∃ σ, NUCat.Attach (i.functor hL hK) (K.dim b) σ (DirCx.atom hK b) := by
  have hdim := (DirCx.isAtom_atom hK b).hasDim
  have hfree := DirCx.exists_extension i (hL := hL) (hK := hK) hb
  generalize K.dim b = n at hdim hfree ⊢
  cases n with
  | zero =>
    exact ⟨PUnit.unit, .zero hdim fun D f d hd => hfree D f d hd
      (fun m _ hm => absurd hm.symm (Nat.succ_ne_zero m))
      (fun m _ hm => absurd hm.symm (Nat.succ_ne_zero m))⟩
  | succ m =>
    have hbm : m < K.dim b := by
      by_contra hlt
      have h1 := hdim.2 (K.dim b) (by omega)
      exact h1 (DirCx.isAtom_atom hK b).hasDim.1
    obtain ⟨s, hs⟩ := i.exists_push hb ((DirCx.atom hK b).cut false m) fun e =>
      DirCx.Cell.cut_gt _ e hbm
    obtain ⟨t, ht⟩ := i.exists_push hb ((DirCx.atom hK b).cut true m) fun e =>
      DirCx.Cell.cut_gt _ e hbm
    have ds : L.cat.HasDim m s := by
      refine (NUCat.Hom.hasDim_iff (i.functor hL hK)).1 ?_
      have h1 := (DirCx.nonUnital hK).src_dim m _ _ hdim (Nat.lt_succ_self m)
      exact Eq.mpr (congrArg (K.cat.HasDim m) hs) h1
    have dt : L.cat.HasDim m t := by
      refine (NUCat.Hom.hasDim_iff (i.functor hL hK)).1 ?_
      have h1 := (DirCx.nonUnital hK).tgt_dim m _ _ hdim (Nat.lt_succ_self m)
      exact Eq.mpr (congrArg (K.cat.HasDim m) ht) h1
    have hpar : (L.nu hL).Parallel m s t := by
      refine ⟨ds, dt, fun k hk => ⟨i.push_injective ?_, i.push_injective ?_⟩⟩
      · refine (i.toCh.push_cut false k s).trans (Eq.trans ?_ (i.toCh.push_cut false k t).symm)
        refine (congrArg (DirCx.Cell.cut false k) hs).trans
          (Eq.trans ?_ (congrArg (DirCx.Cell.cut false k) ht).symm)
        exact (DirCx.Cell.cut_cut_lt _ hk).trans (DirCx.Cell.cut_cut_lt _ hk).symm
      · refine (i.toCh.push_cut true k s).trans (Eq.trans ?_ (i.toCh.push_cut true k t).symm)
        refine (congrArg (DirCx.Cell.cut true k) hs).trans
          (Eq.trans ?_ (congrArg (DirCx.Cell.cut true k) ht).symm)
        exact (DirCx.Cell.cut_cut_lt _ hk).trans (DirCx.Cell.cut_cut_lt _ hk).symm
    refine ⟨_, .succ hpar hdim hs.symm ht.symm fun D f d hd h1 h2 => hfree D f d hd ?_ ?_⟩
    · intro m' y hm' hy
      obtain rfl : m = m' := by omega
      rw [i.push_injective (hy.trans hs.symm)]
      exact h1
    · intro m' y hm' hy
      obtain rfl : m = m' := by omega
      rw [i.push_injective (hy.trans ht.symm)]
      exact h2

/-- If `b` occurs once in an arrow of its own dimension, then this arrow is built from the atom of
`b` by composing with arrows that don't contain `b`. In its own dimension an arrow has the same
source and target values, so it doesn't matter for which `e` the value 1 is given. -/
theorem steiner_once (L K : DirCx) (hL : L.Good) (hK : K.Good) (i : DirCx.Incl L K) (b : K.B)
    (hb : ∀ a, a ∈ Set.range i.toFun ↔ a ≠ b) (x : K.Cell) (hx : K.cat.HasDim (K.dim b) x)
    {e : Bool} (h1 : x.x e b = 1) :
    NUCat.Once (i.functor hL hK) (DirCx.atom hK b) x := by
  have h1' : x.x true b = 1 := by
    cases e
    · exact (x.flat (DirCx.hasDim_iff.1 hx).1 rfl).trans h1
    · exact h1
  have key : ∀ x, K.cat.Gen (DirCx.atom hK) x → (∀ e c, K.dim b < K.dim c → x.x e c = 0) →
      x.x true b = 1 → NUCat.Once (i.functor hL hK) (DirCx.atom hK b) x := by
    intro x hg
    induction hg with
    | gen c =>
      intro h0 h2
      have hd : K.dim c ≤ K.dim b := by
        by_contra hlt
        have h3 := h0 true c (by omega)
        change K.atomX c true c = 0 at h3
        rw [DirCx.atomX_self] at h3
        exact one_ne_zero h3
      have hcb : b = c := by
        by_contra hne
        change K.atomX c true b = 1 at h2
        rw [DirCx.atomX_eq_zero true hd hne] at h2
        exact zero_ne_one h2
      rw [hcb]
      exact .self
    | @comp j y z x h hy hz ihy ihz =>
      intro h0 h2
      obtain ⟨a, rfl⟩ := h
      obtain ⟨p, hp⟩ := K.cat.exists_hasDim y
      obtain ⟨q, hq⟩ := K.cat.exists_hasDim z
      have hpq := DirCx.comp_dim a hp hq
      have hle : max p q ≤ K.dim b := by
        by_contra hlt
        exact hpq.2 (K.dim b) (by omega) ((DirCx.cut_eq_self_iff (s := false)).2 h0)
      have hy0 := (DirCx.hasDim_iff.1 hp).1
      have hz0 := (DirCx.hasDim_iff.1 hq).1
      rcases Nat.lt_or_ge j (K.dim b) with hj | hj
      · have h3 : y.x true b + z.x true b = 1 := (DirCx.Cell.comp_gt a true hj).symm.trans h2
        have top (w : K.Cell) (hw : ∀ e c, K.dim b < K.dim c → w.x e c = 0)
            (hw' : w.x true b = 0) (e : Bool) : w.x e b = 0 := by
          cases e
          · rw [← w.flat hw rfl]
            exact hw'
          · exact hw'
        have hy1 : ∀ e c, K.dim b < K.dim c → y.x e c = 0 := fun e c hc => hy0 e c (by omega)
        have hz1 : ∀ e c, K.dim b < K.dim c → z.x e c = 0 := fun e c hc => hz0 e c (by omega)
        by_cases h4 : z.x true b = 0
        · obtain ⟨z', rfl⟩ := i.exists_push hb z (top z hz1 h4)
          exact NUCat.Once.left (i := i.functor hL hK) (x := DirCx.atom hK b) j y z' a
            (ihy hy1 (by omega))
        · obtain ⟨y', rfl⟩ := i.exists_push hb y (top y hy1 (by omega))
          exact NUCat.Once.right (i := i.functor hL hK) (x := DirCx.atom hK b) j z y' a
            (ihz hz1 (by omega))
      · -- nothing above dimension `j`: all three arrows are the same
        have h3 : K.cat.Is j y z z :=
          InfCat.is_left (a.symm.trans (hp.tgt_ge (by omega)))
        have h4 : K.cat.Is j y z (K.cat.comp j y z a) := ⟨a, rfl⟩
        have h5 := h4.unique h3
        rw [h5] at h0 h2 ⊢
        exact ihz h0 h2
  exact key x (DirCx.gen_atoms hK x) (DirCx.hasDim_iff.1 hx).1 h1'

end HenryConjecture641.Lib
