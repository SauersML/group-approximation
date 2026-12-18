/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Cocycle
public import HenryConjecture641.StrictCat.Extend
public import HenryConjecture641.StrictCat.Sub
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Order.Fin.Basic

/-!
# Functors into `EM A n` on a join

`DirCx.Acyclic.extend_dim`, said for the cocycles `DirCx.Cocycle` and for functors into `EM A n`, and
the values of such functors.

* `DirCx.Acyclic.extend_cocycle`, `DirCx.Acyclic.extend_functor`: let `K` be good and acyclic
  modulo 2 and let `T` lie in no boundary of `M`. A cocycle modulo 2, or a functor to
  `EM (ZMod 2 × ZMod 2) n`, that is given on the elements of `K ⋆ M` other than `T` and `c ⋆ T`
  extends to `K ⋆ M`.
* `DirCx.value_push`: a functor into `EM A n` is additive over the image of an atom under a chain
  map.
* `DirCx.pair_cocycle`: the cocycle condition at `b ⋆ m`, written out.
* `DirCx.sum_d_full`: modulo 2 the boundary of the whole simplex is the sum of its faces.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

namespace DirCx

variable {K L M : DirCx} {n : ℕ}

/-! ## Cocycles -/

section Cocycle

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- Another coefficient group. -/
def Cocycle.map (φ : A →+ B) (c : K.Cocycle A n) : K.Cocycle B n :=
  ⟨fun b => φ (c.1 b), fun e he => by
    have h := congrArg φ (c.2 e he)
    rw [map_sum, map_zero] at h
    exact (Finset.sum_congr rfl fun b _ => (map_zsmul φ _ _).symm).trans h⟩

/-- Two cocycles together. -/
def Cocycle.prod (c : K.Cocycle A n) (c' : K.Cocycle B n) : K.Cocycle (A × B) n :=
  ⟨fun b => (c.1 b, c'.1 b), fun e he => by
    refine Prod.ext ?_ ?_
    · refine (map_sum (AddMonoidHom.fst A B) _ _).trans (Eq.trans ?_ (c.2 e he))
      exact Finset.sum_congr rfl fun b _ => map_zsmul (AddMonoidHom.fst A B) _ _
    · refine (map_sum (AddMonoidHom.snd A B) _ _).trans (Eq.trans ?_ (c'.2 e he))
      exact Finset.sum_congr rfl fun b _ => map_zsmul (AddMonoidHom.snd A B) _ _⟩

end Cocycle

/-- A function on the elements of dimension `n`, with the value 0 on all others. -/
def ext0 (c : {b // K.dim b = n} → ZMod 2) (b : K.B) : ZMod 2 :=
  if h : K.dim b = n then c ⟨b, h⟩ else 0

theorem ext0_eq (c : {b // K.dim b = n} → ZMod 2) (b : {b // K.dim b = n}) :
    ext0 c b.1 = c b := dite_eq_left b.2

theorem ext0_zero (c : {b // K.dim b = n} → ZMod 2) {b : K.B} (h : K.dim b ≠ n) :
    ext0 c b = 0 := dite_eq_right h

/-- The sum over the elements of dimension `n` is a sum over all elements. -/
theorem sum_dim (x : K.B → ZMod 2) (e : K.B)
    (hx : ∀ b, K.dim b ≠ n → ((K.d e b : ℤ) : ZMod 2) * x b = 0) :
    ∑ b : {b // K.dim b = n}, K.d e b.1 • x b.1 = ∑ b, ((K.d e b : ℤ) : ZMod 2) * x b := by
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_)
    (sum_part (S := fun b => K.dim b = n) (fun b => ((K.d e b : ℤ) : ZMod 2) * x b) hx)
  exact zsmul_eq_mul _ _

theorem cocycle_ext0 (c : K.Cocycle (ZMod 2) n) (e : K.B) :
    ∑ b, ((K.d e b : ℤ) : ZMod 2) * ext0 c.1 b = 0 := by
  by_cases he : K.dim e = n + 1
  · refine (sum_dim (n := n) (ext0 c.1) e fun b hb => ?_).symm.trans
      (Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (c.2 e he))
    · rw [ext0_zero c.1 hb, mul_zero]
    · rw [ext0_eq c.1 b]
  · refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : K.dim b = n
    · rw [d_eq_zero (by omega), Int.cast_zero, zero_mul]
    · rw [ext0_zero c.1 hb, mul_zero]

/-- A function on all elements that satisfies the cocycle condition, as a cocycle. -/
def cocycleOf (x : K.B → ZMod 2) (h₀ : ∀ b, K.dim b ≠ n → x b = 0)
    (h : ∀ e, ∑ b, ((K.d e b : ℤ) : ZMod 2) * x b = 0) : K.Cocycle (ZMod 2) n :=
  ⟨fun b => x b.1, fun e _ =>
    (sum_dim x e fun b hb => by rw [h₀ b hb, mul_zero]).trans (h e)⟩

/-! ## The elements other than `T` and `c ⋆ T` -/

/-- The elements of `K ⋆ M` other than `T` and `c ⋆ T`. -/
def Off (T : M.B) (r : (K.join M).B) : Prop := r.1.2 ≠ some T

instance (T : M.B) : DecidablePred (Off (K := K) T) := fun r =>
  inferInstanceAs (Decidable (r.1.2 ≠ some T))

theorem off_closed {T : M.B} (hT : ∀ e b, M.bd e b T = 0) : (K.join M).Closed (Off T) := by
  intro e p r hp h hr
  have hr' : r.1.2 = some T := hr
  rcases jbd_cases h with ⟨h₁, _⟩ | ⟨_, h₂⟩
  · exact hp (h₁.trans hr')
  · rw [hr'] at h₂
    cases hb : p.1.2 with
    | none =>
      rw [hb] at h₂
      exact h₂ (obd_none _ _)
    | some b =>
      rw [hb] at h₂
      exact h₂ (hT _ b)

/-- The part of `K ⋆ M` without `T` and all `c ⋆ T`. -/
def rest (K : DirCx) {T : M.B} (hT : ∀ e b, M.bd e b T = 0) : DirCx :=
  (K.join M).sub (Off T) (off_closed hT)

/-- This part, as an inclusion. -/
def restIncl (K : DirCx) {T : M.B} (hT : ∀ e b, M.bd e b T = 0) :
    Incl (rest K hT) (K.join M) := subIncl (off_closed hT)

theorem rest_good (hK : K.Good) (hM : M.Good) {T : M.B} (hT : ∀ e b, M.bd e b T = 0) :
    (rest K hT).Good := sub_good (off_closed hT) (join_good hK hM)

/-! ## The extension -/

/-- The extension over the join, for cocycles modulo 2. -/
theorem Acyclic.extend_cocycle (hA : K.Acyclic) (hK : K.Good) {T : M.B}
    (hT : ∀ e b, M.bd e b T = 0) (c : (rest K hT).Cocycle (ZMod 2) n) :
    ∃ c' : (K.join M).Cocycle (ZMod 2) n, ∀ b : {b // (rest K hT).dim b = n},
      c'.1 ⟨b.1.1, b.2⟩ = c.1 b := by
  obtain ⟨x, hx₁, hx₀⟩ : ∃ x : (K.join M).B → ZMod 2,
      (∀ (r : (K.join M).B) (h : Off T r), x r = ext0 (K := rest K hT) c.1 ⟨r, h⟩) ∧
        ∀ r, ¬ Off T r → x r = 0 :=
    ⟨fun r => if h : Off T r then ext0 (K := rest K hT) c.1 ⟨r, h⟩ else 0,
      fun _ h => dite_eq_left h, fun _ h => dite_eq_right h⟩
  obtain ⟨x', h₁, h₂, h₃⟩ := hA.extend_dim hK hT n x
    (fun r hr hd => (hx₁ r hr).trans (ext0_zero (K := rest K hT) c.1 hd))
    (fun p hp => by
      have h₀ (r : (K.join M).B) (hr : ¬ Off T r) :
          (((K.join M).d p r : ℤ) : ZMod 2) * x r = 0 := by rw [hx₀ r hr, mul_zero]
      have h := sum_part (S := Off T) (fun r => (((K.join M).d p r : ℤ) : ZMod 2) * x r) h₀
      refine h.symm.trans (Eq.trans (Finset.sum_congr rfl fun r _ => ?_)
        (cocycle_ext0 (K := rest K hT) c ⟨p, hp⟩))
      exact congrArg (fun v => (((K.join M).d p r.1 : ℤ) : ZMod 2) * v) (hx₁ r.1 r.2))
  refine ⟨cocycleOf x' h₂ h₃, fun b => ?_⟩
  exact (h₁ b.1.1 b.1.2).trans ((hx₁ b.1.1 b.1.2).trans (ext0_eq (K := rest K hT) c.1 b))

section Functor

variable {A : Type} [AddCommGroup A]

theorem onAtoms_incl {hK : K.Good} {hL : L.Good} (i : Incl K L) (F : L.nu hL ⟶ EM A n)
    (b : {b // K.dim b = n}) :
    onAtoms (i.functor hK hL ≫ F) b = onAtoms F ⟨i.toFun b.1, (i.dim_eq b.1).trans b.2⟩ :=
  congrArg (EM.value F) (i.functor_atom hK hL b.1)

/-- The extension over the join, for functors to `EM (ZMod 2 × ZMod 2) n`. -/
theorem Acyclic.extend_functor (hA : K.Acyclic) (hK : K.Good) (hM : M.Good) {T : M.B}
    (hT : ∀ e b, M.bd e b T = 0)
    (f : (rest K hT).nu (rest_good hK hM hT) ⟶ EM (ZMod 2 × ZMod 2) n) :
    ∃ g : (K.join M).nu (join_good hK hM) ⟶ EM (ZMod 2 × ZMod 2) n,
      (restIncl K hT).functor (rest_good hK hM hT) (join_good hK hM) ≫ g = f := by
  let c := EM_homEquiv (rest_good hK hM hT) (ZMod 2 × ZMod 2) n f
  obtain ⟨c₁, h₁⟩ := hA.extend_cocycle hK hT (c.map (AddMonoidHom.fst (ZMod 2) (ZMod 2)))
  obtain ⟨c₂, h₂⟩ := hA.extend_cocycle hK hT (c.map (AddMonoidHom.snd (ZMod 2) (ZMod 2)))
  let g := (EM_homEquiv (join_good hK hM) (ZMod 2 × ZMod 2) n).symm (c₁.prod c₂)
  have hg : onAtoms g = (c₁.prod c₂).1 := congrArg Subtype.val
    ((EM_homEquiv (join_good hK hM) (ZMod 2 × ZMod 2) n).apply_symm_apply (c₁.prod c₂))
  refine ⟨g, (EM_homEquiv (rest_good hK hM hT) (ZMod 2 × ZMod 2) n).injective
    (Subtype.ext (funext fun b => ?_))⟩
  refine (onAtoms_incl (restIncl K hT) g b).trans ((congrFun hg _).trans ?_)
  exact Prod.ext (h₁ b) (h₂ b)

/-! ## Values -/

/-- In the dimension of `b` the image of the atom of `b` is the row of `b` in the matrix. -/
theorem ChMap.push_atom (g : ChMap K L) (hK : K.Good) {b : K.B} {a : L.B}
    (h : L.dim a = K.dim b) (e : Bool) : (g.push (atom hK b)).x e a = g.c b a := by
  have hA := isAtom_atom hK b
  rw [ChMap.push_x, Finset.sum_eq_single b]
  · rw [hA.top e b rfl, ite_eq_left rfl, one_mul]
  · intro b' _ hb'
    by_cases hd : K.dim b' = K.dim b
    · rw [hA.top e b' hd, ite_eq_right hb', zero_mul]
    · rw [g.c_zero (by omega), mul_zero]
  · exact fun h' => absurd (Finset.mem_univ b) h'

/-- The value on the image of an atom is the sum of the values on the atoms in it. -/
theorem value_push (g : ChMap K L) (hK : K.Good) {hL : L.Good} (F : L.nu hL ⟶ EM A n)
    (b : K.B) (hb : K.dim b = n) :
    EM.value F (g.push (atom hK b)) = ∑ a, g.c b a • EM.value F (atom hL a) := by
  have h₀ (a : L.B) (ha : ¬ L.dim a = n) : g.c b a • EM.value F (atom hL a) = 0 := by
    have h : g.c b a = 0 := g.c_zero fun h' => ha (h'.trans hb)
    rw [h, zero_smul]
  refine (value_eq F (g.push (atom hK b))).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
    (sum_part (S := fun a => L.dim a = n) (fun a => g.c b a • EM.value F (atom hL a)) h₀)
  exact congrArg (fun k : ℕ => k • EM.value F (atom hL a.1))
    (g.push_atom hK (a.2.trans hb.symm) false)

/-- The cocycle condition for the values of a functor, modulo 2 through `φ`. -/
theorem value_cocycle {hK : K.Good} (F : K.nu hK ⟶ EM A n) (φ : A →+ ZMod 2) (e : K.B)
    (he : K.dim e = n + 1) :
    ∑ b, ((K.d e b : ℤ) : ZMod 2) * φ (EM.value F (atom hK b)) = 0 := by
  let c : K.Cocycle (ZMod 2) n := (EM_homEquiv hK A n F).map φ
  refine (sum_dim (n := n) (fun b => φ (EM.value F (atom hK b))) e fun b hb => ?_).symm.trans
    (c.2 e he)
  rw [d_eq_zero (by omega), Int.cast_zero, zero_mul]

end Functor

/-! ## The cocycle condition on a join -/

theorem od_none_mul (b : K.B) (t : ZMod 2) :
    ((K.od (some b) none : ℤ) : ZMod 2) * t = if K.dim b = 0 then t else 0 := by
  rw [od_some_none]
  by_cases hb : K.dim b = 0
  · rw [ite_eq_left hb, ite_eq_left hb, Int.cast_one, one_mul]
  · rw [ite_eq_right hb, ite_eq_right hb, Int.cast_zero, zero_mul]

/-- The cocycle condition at `b ⋆ m`: over `∂b ⋆ m` and `b ⋆ ∂m`. -/
theorem pair_cocycle (x : (K.join M).B → ZMod 2) (b : K.B) (m : M.B)
    (h : ∑ r, (((K.join M).d (joinPair b m) r : ℤ) : ZMod 2) * x r = 0) :
    ((if K.dim b = 0 then x ((joinInr K M).toFun m) else 0) +
      ∑ a, ((K.d b a : ℤ) : ZMod 2) * x (joinPair a m)) +
    ((if M.dim m = 0 then x ((joinInl K M).toFun b) else 0) +
      ∑ m', ((M.d m m' : ℤ) : ZMod 2) * x (joinPair b m')) = 0 := by
  have h' := (jd_sum ((some b, some m) : Option K.B × Option M.B) (ez x)).symm.trans
    ((sum_ez x (joinPair b m)).symm.trans h)
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) h'
  · refine Eq.trans ?_ (Fintype.sum_option _).symm
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun a _ => ?_)
    · refine (od_none_mul b _).symm.trans ?_
      exact congrArg (fun v => ((K.od (some b) none : ℤ) : ZMod 2) * v)
        (ez_val x ((joinInr K M).toFun m)).symm
    · exact congrArg (fun v => ((K.d b a : ℤ) : ZMod 2) * v) (ez_val x (joinPair a m)).symm
  · refine Eq.trans ?_ (Fintype.sum_option _).symm
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m' _ => ?_)
    · refine (od_none_mul m _).symm.trans ?_
      exact congrArg (fun v => ((M.od (some m) none : ℤ) : ZMod 2) * v)
        (ez_val x ((joinInl K M).toFun b)).symm
    · exact congrArg (fun v => ((M.d m m' : ℤ) : ZMod 2) * v) (ez_val x (joinPair b m')).symm

/-! ## The boundary of the whole simplex -/

/-- The whole simplex. -/
def full (k : ℕ) : (simplex k).B := ⟨Finset.univ, Finset.univ_nonempty⟩

theorem full_dim (k : ℕ) : (simplex k).dim (full k) = k := by
  change (Finset.univ : Finset (Fin (k + 1))).card - 1 = k
  rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

theorem full_out {k : ℕ} (e : Bool) (b : (simplex k).B) : (simplex k).bd e b (full k) = 0 :=
  simplexOn_top e b

/-- The face opposite to the vertex `i`. -/
def facet {k : ℕ} (i : Fin (k + 2)) : (simplex (k + 1)).B :=
  (simplexIncl (Fin.succAboveOrderEmb i)).toFun (full k)

theorem facet_val {k : ℕ} (i : Fin (k + 2)) : (facet i).1 = Finset.univ.erase i := by
  refine Finset.ext fun j => Iff.trans Finset.mem_map (Iff.trans ?_ Finset.mem_erase.symm)
  constructor
  · rintro ⟨a, _, rfl⟩
    exact ⟨Fin.succAbove_ne i a, Finset.mem_univ _⟩
  · rintro ⟨hj, _⟩
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hj
    exact ⟨a, Finset.mem_univ a, ha⟩

theorem facet_injective {k : ℕ} : Function.Injective (facet (k := k)) := by
  intro i i' h
  have h₁ : (Finset.univ : Finset (Fin (k + 2))).erase i = Finset.univ.erase i' :=
    (facet_val i).symm.trans ((congrArg Subtype.val h).trans (facet_val i'))
  refine Classical.byContradiction fun hne => ?_
  have h₂ : i ∈ (Finset.univ : Finset (Fin (k + 2))).erase i' :=
    Finset.mem_erase.2 ⟨hne, Finset.mem_univ i⟩
  rw [← h₁] at h₂
  exact Finset.notMem_erase i _ h₂

/-- Modulo 2 the boundary of the whole simplex is the sum of its faces. -/
theorem sum_d_full (k : ℕ) (x : (simplex (k + 1)).B → ZMod 2) :
    ∑ m, (((simplex (k + 1)).d (full (k + 1)) m : ℤ) : ZMod 2) * x m = ∑ i, x (facet i) := by
  refine (Fintype.sum_of_injective facet facet_injective _ _ (fun m hm => ?_) fun i => ?_).symm
  · have h (e : Bool) : (simplex (k + 1)).bd e (full (k + 1)) m = 0 := by
      refine Classical.byContradiction fun h => hm ?_
      obtain ⟨v, _, hv, _⟩ := Simplex.exists_of_fbd h
      exact ⟨v, Subtype.ext ((facet_val v).trans hv.symm)⟩
    rw [d, h, h, Nat.cast_zero, sub_zero, Int.cast_zero, zero_mul]
  · have hi : insert i (facet i).1 = (Finset.univ : Finset (Fin (k + 2))) := by
      rw [facet_val]
      exact Finset.insert_erase (Finset.mem_univ i)
    have hn : i ∉ (facet i).1 := by
      rw [facet_val]
      exact Finset.notMem_erase i _
    have h₁ : (simplex (k + 1)).d (full (k + 1)) (facet i) =
        Simplex.sgn (Simplex.par (facet i).1 i) :=
      (congrArg (fun s => Simplex.sd s (facet i).1) hi.symm).trans (Simplex.sd_insert hn)
    have h₂ : ((Simplex.sgn (Simplex.par (facet i).1 i) : ℤ) : ZMod 2) = 1 := by
      cases Simplex.par (facet i).1 i
      · change ((-1 : ℤ) : ZMod 2) = 1
        rw [Int.cast_neg, Int.cast_one]
        exact ZMod.neg_eq_self_mod_two 1
      · exact Int.cast_one
    rw [h₁, h₂, one_mul]

/-- The boundary of a point is empty, up to the empty face. -/
theorem sum_d_point (x : (simplex 0).B → ZMod 2) :
    ∑ m, (((simplex 0).d (full 0) m : ℤ) : ZMod 2) * x m = 0 := by
  refine Finset.sum_eq_zero fun m _ => ?_
  have h := full_dim 0
  rw [d_eq_zero (by omega), Int.cast_zero, zero_mul]

end DirCx

end HenryConjecture641.Lib
