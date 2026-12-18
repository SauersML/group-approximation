/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Fibration
public import HenryConjecture641.StrictCat.ExtendCocycle
public import HenryConjecture641.StrictCat.JoinMap
public import HenryConjecture641.StrictCat.Orientals

/-!
# Filling a simplex over a pasting shape

Let `K` be a good complex that is acyclic modulo 2, and let `p : E ⟶ EM (ZMod 2 × ZMod 2) n` be a
trivial fibration. A functor `K ⋆ Δ^k ⟶ E` can be chosen with prescribed values on `K` and on
`K ⋆ (proper faces)`, if these agree with one another (`DirCx.exists_filler`): the prescribed
functors are glued, the composite with `p` is a pair of cocycles and extends because `K` is
acyclic, and the extension lifts along `p`.

`DirCx.cone hK k` is the category of `K ⋆ Δ^k`. It comes with the functors `coneBase` from `K`,
`coneTop` from the oriental, `coneFace` along a face and `coneMap` along a chain map of `K`.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

namespace DirCx

variable {K L N : DirCx} {k m l : ℕ}

/-! ## The category of `K ⋆ Δ^k` -/

/-- The category of the join of `K` with a simplex. -/
abbrev cone (hK : K.Good) (k : ℕ) : NUCat.{0} :=
  (K.join (simplex k)).nu (join_good hK (simplex_good k))

/-- The first part. -/
def coneBase (hK : K.Good) (k : ℕ) : K.nu hK ⟶ cone hK k :=
  (joinInl K (simplex k)).functor hK (join_good hK (simplex_good k))

/-- The second part. -/
def coneTop (hK : K.Good) (k : ℕ) : oriental k ⟶ cone hK k :=
  (joinInr K (simplex k)).functor (simplex_good k) (join_good hK (simplex_good k))

/-- A face of the simplex. -/
def coneFace (hK : K.Good) (f : Fin (m + 1) ↪o Fin (k + 1)) : cone hK m ⟶ cone hK k :=
  ((simplexIncl f).joinRight K).functor (join_good hK (simplex_good m))
    (join_good hK (simplex_good k))

/-- A chain map in the first place. -/
def coneMap (g : ChMap K L) (hK : K.Good) (hL : L.Good) (k : ℕ) : cone hK k ⟶ cone hL k :=
  (g.join (simplex k)).functor (join_good hK (simplex_good k)) (join_good hL (simplex_good k))

theorem coneBase_face (hK : K.Good) (f : Fin (m + 1) ↪o Fin (k + 1)) :
    coneBase hK m ≫ coneFace hK f = coneBase hK k := by
  have h : (joinInl K (simplex m)).trans ((simplexIncl f).joinRight K) = joinInl K (simplex k) :=
    Incl.ext' fun _ => rfl
  have h₁ := Incl.functor_trans (joinInl K (simplex m)) ((simplexIncl f).joinRight K) hK
    (join_good hK (simplex_good m)) (join_good hK (simplex_good k))
  rw [h] at h₁
  exact h₁.symm

theorem coneTop_face (hK : K.Good) (f : Fin (m + 1) ↪o Fin (k + 1)) :
    orientalMap f ≫ coneTop hK k = coneTop hK m ≫ coneFace hK f := by
  have h : (simplexIncl f).trans (joinInr K (simplex k)) =
      (joinInr K (simplex m)).trans ((simplexIncl f).joinRight K) := Incl.ext' fun _ => rfl
  have h₁ := Incl.functor_trans (simplexIncl f) (joinInr K (simplex k)) (simplex_good m)
    (simplex_good k) (join_good hK (simplex_good k))
  have h₂ := Incl.functor_trans (joinInr K (simplex m)) ((simplexIncl f).joinRight K)
    (simplex_good m) (join_good hK (simplex_good m)) (join_good hK (simplex_good k))
  rw [h] at h₁
  exact h₁.symm.trans h₂

theorem coneFace_refl (hK : K.Good) (k : ℕ) :
    coneFace hK (RelEmbedding.refl (· ≤ ·) : Fin (k + 1) ↪o Fin (k + 1)) = 𝟙 (cone hK k) := by
  have h : (simplexIncl (RelEmbedding.refl (· ≤ ·) : Fin (k + 1) ↪o Fin (k + 1))).joinRight K =
      Incl.refl (K.join (simplex k)) := by
    rw [simplexIncl_refl]
    exact Incl.ext' fun q => Subtype.ext (Prod.ext rfl (Incl.o_refl q.1.2))
  rw [coneFace, h]
  exact Incl.functor_refl _

theorem coneBase_map (g : ChMap K L) (hK : K.Good) (hL : L.Good) (k : ℕ) :
    coneBase hK k ≫ coneMap g hK hL k = g.functor hK hL ≫ coneBase hL k := by
  have h₁ := ChMap.functor_trans (joinInl K (simplex k)).toCh (g.join (simplex k)) hK
    (join_good hK (simplex_good k)) (join_good hL (simplex_good k))
  have h₂ := ChMap.functor_trans g (joinInl L (simplex k)).toCh hK hL
    (join_good hL (simplex_good k))
  rw [joinInl_ch] at h₁
  exact h₁.symm.trans h₂

theorem coneTop_map (g : ChMap K L) (hK : K.Good) (hL : L.Good) (k : ℕ) :
    coneTop hK k ≫ coneMap g hK hL k = coneTop hL k := by
  have h₁ := ChMap.functor_trans (joinInr K (simplex k)).toCh (g.join (simplex k))
    (simplex_good k) (join_good hK (simplex_good k)) (join_good hL (simplex_good k))
  rw [joinInr_ch] at h₁
  exact h₁.symm

theorem coneFace_map (g : ChMap K L) (hK : K.Good) (hL : L.Good)
    (f : Fin (m + 1) ↪o Fin (k + 1)) :
    coneFace hK f ≫ coneMap g hK hL k = coneMap g hK hL m ≫ coneFace hL f := by
  have h₁ := ChMap.functor_trans ((simplexIncl f).joinRight K).toCh (g.join (simplex k))
    (join_good hK (simplex_good m)) (join_good hK (simplex_good k))
    (join_good hL (simplex_good k))
  have h₂ := ChMap.functor_trans (g.join (simplex m)) ((simplexIncl f).joinRight L).toCh
    (join_good hK (simplex_good m)) (join_good hL (simplex_good m))
    (join_good hL (simplex_good k))
  rw [joinRight_ch] at h₁
  exact h₁.symm.trans h₂

theorem coneMap_trans (g : ChMap K L) (h : ChMap L N) (hK : K.Good) (hL : L.Good) (hN : N.Good)
    (k : ℕ) : coneMap (g.trans h) hK hN k = coneMap g hK hL k ≫ coneMap h hL hN k := by
  rw [coneMap, ChMap.join_trans]
  exact ChMap.functor_trans _ _ _ _ _

theorem toFun_congr {C D : NUCat.{0}} {f g : C ⟶ D} (h : f = g) (x : C.carrier) :
    f.toFun x = g.toFun x := by
  rw [h]

/-- A functor on the larger complex, at an atom of the smaller one. -/
theorem comp_atom {E : NUCat.{0}} (i : Incl K L) (hK : K.Good) (hL : L.Good) (F : L.nu hL ⟶ E)
    (a : K.B) : (i.functor hK hL ≫ F).toFun (atom hK a) = F.toFun (atom hL (i.toFun a)) :=
  congrArg F.toFun (i.functor_atom hK hL a)

/-- The element `x ⋆ Δ^l`, where `x` may be the empty face. -/
def withFull (x : Option K.B) (l : ℕ) : (K.join (simplex l)).B :=
  ⟨(x, some (full l)), fun h => Option.some_ne_none (full l) (congrArg Prod.snd h)⟩

/-- An order embedding is determined by a set of the right size that contains its values. -/
theorem emb_eq {s : Finset (Fin (k + 1))} (hs : s.card = l + 1)
    {u u' : Fin (l + 1) ↪o Fin (k + 1)} (hu : ∀ x, u x ∈ s) (hu' : ∀ x, u' x ∈ s) : u = u' :=
  (Finset.orderEmbOfFin_unique' hs hu).trans (Finset.orderEmbOfFin_unique' hs hu').symm

/-- Every simplex in `Δ^m` is a face. -/
theorem exists_face (s : (simplex m).B) : ∃ (l : ℕ) (g : Fin (l + 1) ↪o Fin (m + 1)),
    (simplexIncl g).toFun (full l) = s ∧ l + 1 = s.1.card := by
  have h₀ := Finset.card_pos.2 s.2
  have h : s.1.card = s.1.card - 1 + 1 := by omega
  exact ⟨s.1.card - 1, s.1.orderEmbOfFin h, Subtype.ext (Finset.map_orderEmbOfFin_univ s.1 h),
    h.symm⟩

/-- A face is determined by its set of vertices. -/
theorem face_inj {u : Fin (l + 1) ↪o Fin (k + 1)} {u' : Fin (m + 1) ↪o Fin (k + 1)}
    (h : (simplexIncl u).toFun (full l) = (simplexIncl u').toFun (full m)) :
    (⟨l, u⟩ : Σ j : ℕ, Fin (j + 1) ↪o Fin (k + 1)) = ⟨m, u'⟩ := by
  have h₁ : (Finset.univ : Finset (Fin (l + 1))).map u.toEmbedding =
      (Finset.univ : Finset (Fin (m + 1))).map u'.toEmbedding := congrArg Subtype.val h
  have h₂ := congrArg Finset.card h₁
  rw [Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin] at h₂
  obtain rfl : l = m := by omega
  refine congrArg (Sigma.mk l) (emb_eq (s := Finset.univ.map u.toEmbedding) ?_
    (fun y => Finset.mem_map_of_mem u.toEmbedding (Finset.mem_univ y)) fun y => ?_)
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rw [h₁]
    exact Finset.mem_map_of_mem u'.toEmbedding (Finset.mem_univ y)

/-! ## The prescribed parts -/

/-- The parts of `K ⋆ Δ^k` on which the functor is prescribed: `K`, and `K ⋆ Δ^m` for every proper
face. -/
inductive Part (k : ℕ) : Type
  | base : Part k
  | face (m : ℕ) (f : Fin (m + 1) ↪o Fin (k + 1)) (hm : m < k) : Part k

namespace Part

/-- The complex of a part. -/
def cx (K : DirCx) : Part k → DirCx
  | base => K
  | face m _ _ => K.join (simplex m)

theorem good (hK : K.Good) : ∀ j : Part k, (j.cx K).Good
  | base => hK
  | face m _ _ => join_good hK (simplex_good m)

/-- Its place in `K ⋆ Δ^k`. -/
def incl (K : DirCx) : ∀ j : Part k, Incl (j.cx K) (K.join (simplex k))
  | base => joinInl K (simplex k)
  | face _ f _ => (simplexIncl f).joinRight K

/-- The prescribed functor on it. -/
def fn {hK : K.Good} {E : NUCat.{0}} (f₀ : K.nu hK ⟶ E)
    (G : ∀ (m : ℕ) (_ : Fin (m + 1) ↪o Fin (k + 1)), m < k → (cone hK m ⟶ E)) :
    ∀ j : Part k, (j.cx K).nu (j.good hK) ⟶ E
  | base => f₀
  | face m f hm => G m f hm

theorem off : ∀ (j : Part k) (a : (j.cx K).B), Off (full k) ((j.incl K).toFun a)
  | base, _ => fun h => Option.some_ne_none (full k) h.symm
  | face m f hm, a => by
    intro h
    have h₁ : (simplexIncl f).o a.1.2 = some (full k) := h
    cases ha : a.1.2 with
    | none =>
      rw [ha] at h₁
      exact Option.some_ne_none (full k) h₁.symm
    | some s =>
      rw [ha] at h₁
      have h₂ : s.1.map f.toEmbedding = Finset.univ := congrArg Subtype.val (Option.some.inj h₁)
      have h₃ := congrArg Finset.card h₂
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h₃
      have h₄ := Finset.card_le_univ s.1
      rw [Fintype.card_fin] at h₄
      omega

/-- The parts cover everything except `Δ^k` and `c ⋆ Δ^k`. -/
theorem cover (r : (K.join (simplex k)).B) (hr : Off (full k) r) :
    ∃ (j : Part k) (a : (j.cx K).B), (j.incl K).toFun a = r := by
  obtain ⟨⟨x, b⟩, hne⟩ := r
  cases b with
  | none =>
    cases x with
    | none => exact absurd rfl hne
    | some c => exact ⟨base, c, rfl⟩
  | some s =>
    obtain ⟨l, g, hg, hl⟩ := exists_face s
    have hs : s.1 ≠ Finset.univ := fun h => hr (congrArg some (Subtype.ext h))
    have h₁ := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs)
    rw [Finset.card_univ, Fintype.card_fin] at h₁
    exact ⟨face l g (by omega), withFull x l,
      Subtype.ext (Prod.ext rfl (congrArg some hg))⟩

variable {hK : K.Good} {E : NUCat.{0}} {f₀ : K.nu hK ⟶ E}
  {G : ∀ (m : ℕ) (_ : Fin (m + 1) ↪o Fin (k + 1)), m < k → (cone hK m ⟶ E)}

/-- The prescribed value on an atom is a value of `f₀`, or a value of `G` on some `x ⋆ Δ^l`. -/
theorem value_cases (h₀ : ∀ m f hm, coneBase hK m ≫ G m f hm = f₀)
    (h₁ : ∀ (l m : ℕ) (g : Fin (l + 1) ↪o Fin (m + 1)) (f : Fin (m + 1) ↪o Fin (k + 1))
      (hl : l < k) (hm : m < k), coneFace hK g ≫ G m f hm = G l (g.trans f) hl) :
    ∀ (j : Part k) (a : (j.cx K).B),
      (∃ c, (j.incl K).toFun a = (joinInl K (simplex k)).toFun c ∧
        (fn f₀ G j).toFun (atom (j.good hK) a) = f₀.toFun (atom hK c)) ∨
      ∃ (l : ℕ) (u : Fin (l + 1) ↪o Fin (k + 1)) (hl : l < k) (x : Option K.B),
        (j.incl K).toFun a = ((simplexIncl u).joinRight K).toFun (withFull x l) ∧
          (fn f₀ G j).toFun (atom (j.good hK) a) =
            (G l u hl).toFun (atom (join_good hK (simplex_good l)) (withFull x l))
  | base, a => Or.inl ⟨a, rfl, rfl⟩
  | face m f hm, a => by
    obtain ⟨⟨x, b⟩, hne⟩ := a
    cases b with
    | none =>
      cases x with
      | none => exact absurd rfl hne
      | some c =>
        refine Or.inl ⟨c, rfl, ?_⟩
        have h := comp_atom (joinInl K (simplex m)) hK (join_good hK (simplex_good m)) (G m f hm) c
        exact h.symm.trans (toFun_congr (h₀ m f hm) (atom hK c))
    | some s =>
      obtain ⟨l, g, hg, hl⟩ := exists_face s
      have hc := Finset.card_le_univ s.1
      rw [Fintype.card_fin] at hc
      have hlk : l < k := by omega
      have he : ((simplexIncl g).joinRight K).toFun (withFull x l) =
          (⟨(x, some s), hne⟩ : (K.join (simplex m)).B) :=
        Subtype.ext (Prod.ext rfl (congrArg some hg))
      refine Or.inr ⟨l, g.trans f, hlk, x, ?_, ?_⟩
      · refine Subtype.ext (Prod.ext rfl (congrArg some ?_))
        have h := congrArg (fun i => Incl.toFun i (full l)) (simplexIncl_trans g f)
        exact (congrArg (simplexIncl f).toFun hg).symm.trans h.symm
      · have h := comp_atom ((simplexIncl g).joinRight K) (join_good hK (simplex_good l))
          (join_good hK (simplex_good m)) (G m f hm) (withFull x l)
        rw [he] at h
        exact h.symm.trans (toFun_congr (h₁ l m g f hlk hm)
          (atom (join_good hK (simplex_good l)) (withFull x l)))

/-- The prescribed functors agree on common atoms. -/
theorem agree (h₀ : ∀ m f hm, coneBase hK m ≫ G m f hm = f₀)
    (h₁ : ∀ (l m : ℕ) (g : Fin (l + 1) ↪o Fin (m + 1)) (f : Fin (m + 1) ↪o Fin (k + 1))
      (hl : l < k) (hm : m < k), coneFace hK g ≫ G m f hm = G l (g.trans f) hl)
    (j j' : Part k) (a : (j.cx K).B) (a' : (j'.cx K).B)
    (h : (j.incl K).toFun a = (j'.incl K).toFun a') :
    (fn f₀ G j).toFun (atom (j.good hK) a) = (fn f₀ G j').toFun (atom (j'.good hK) a') := by
  rcases value_cases h₀ h₁ j a with ⟨c, e, v⟩ | ⟨l, u, hl, x, e, v⟩ <;>
    rcases value_cases h₀ h₁ j' a' with ⟨c', e', v'⟩ | ⟨l', u', hl', x', e', v'⟩
  · have hc : c = c' := (joinInl K (simplex k)).inj (e.symm.trans (h.trans e'))
    rw [v, v', hc]
  · have h₂ := congrArg (fun r : (K.join (simplex k)).B => r.1.2) (e.symm.trans (h.trans e'))
    exact absurd h₂.symm (Option.some_ne_none _)
  · have h₂ := congrArg (fun r : (K.join (simplex k)).B => r.1.2) (e.symm.trans (h.trans e'))
    exact absurd h₂ (Option.some_ne_none _)
  · have h₂ := e.symm.trans (h.trans e')
    have hx : x = x' := congrArg (fun r : (K.join (simplex k)).B => r.1.1) h₂
    have h₃ : (simplexIncl u).toFun (full l) = (simplexIncl u').toFun (full l') :=
      Option.some.inj (congrArg (fun r : (K.join (simplex k)).B => r.1.2) h₂)
    cases face_inj h₃
    subst hx
    exact v.trans v'.symm

end Part

/-! ## The filler -/

/-- A functor on `K ⋆ Δ^k` with prescribed values on `K` and on all `K ⋆ (proper face)`. -/
theorem exists_filler (hK : K.Good) (hA : K.Acyclic) {E : NUCat.{0}} {n : ℕ}
    {p : E ⟶ EM (ZMod 2 × ZMod 2) n} (hp : NUCat.TrivFib p) (f₀ : K.nu hK ⟶ E)
    (G : ∀ (m : ℕ) (_ : Fin (m + 1) ↪o Fin (k + 1)), m < k → (cone hK m ⟶ E))
    (h₀ : ∀ m f hm, coneBase hK m ≫ G m f hm = f₀)
    (h₁ : ∀ (l m : ℕ) (g : Fin (l + 1) ↪o Fin (m + 1)) (f : Fin (m + 1) ↪o Fin (k + 1))
      (hl : l < k) (hm : m < k), coneFace hK g ≫ G m f hm = G l (g.trans f) hl) :
    ∃ F : cone hK k ⟶ E, coneBase hK k ≫ F = f₀ ∧
      ∀ (m : ℕ) (f : Fin (m + 1) ↪o Fin (k + 1)) (hm : m < k), coneFace hK f ≫ F = G m f hm := by
  have hT : ∀ e b, (simplex k).bd e b (full k) = 0 := full_out
  have hR := rest_good hK (simplex_good k) hT
  have hJ := join_good hK (simplex_good k)
  obtain ⟨g, hg⟩ := exists_glue hR (fun j : Part k => j.cx K) (fun j => j.good hK)
    (fun j => (j.incl K).toSub (off_closed hT) j.off) (Part.fn f₀ G)
    (fun r => by
      obtain ⟨j, a, ha⟩ := Part.cover r.1 r.2
      exact ⟨j, a, Subtype.ext ha⟩)
    (fun j j' a a' h => Part.agree h₀ h₁ j j' a a' (congrArg Subtype.val h))
  obtain ⟨g', hg'⟩ := hA.extend_functor hK (simplex_good k) hT (g ≫ p)
  obtain ⟨F, hF, _⟩ := exists_lift (restIncl K hT) hR hJ hp g g' hg'.symm
  have key (j : Part k) : (j.incl K).functor (j.good hK) hJ ≫ F = Part.fn f₀ G j := by
    have h := Incl.functor_trans ((j.incl K).toSub (off_closed hT) j.off) (restIncl K hT)
      (j.good hK) hR hJ
    have h' : ((j.incl K).toSub (off_closed hT) j.off).trans (restIncl K hT) = j.incl K :=
      Incl.toSub_trans (off_closed hT) (j.incl K) j.off
    rw [h'] at h
    refine (congrArg (fun q => q ≫ F) h).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (fun q => ((j.incl K).toSub (off_closed hT) j.off).functor (j.good hK) hR ≫ q)
      hF).trans (hg j)
  exact ⟨F, key .base, fun m f hm => key (.face m f hm)⟩

end DirCx

end HenryConjecture641.Lib
