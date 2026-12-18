/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Filler
public import HenryConjecture641.StrictCat.Pieces
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Abel

/-!
# A diagram of pasting shapes gives a map of nerves

Let `D` be a finite diagram of acyclic pasting shapes over `E`, and let `E` have a trivial fibration
to `EM (ZMod 2 × ZMod 2) 3`. For every chain `t₀ < ... < t_k` of the poset and every `p ≤ t₀` there
is a functor `D_p ⋆ Δ^k ⟶ E`, and these functors fit together (`Diagram.Family`): on `D_p` it is the
functor of the diagram, a face of `Δ^k` gives the functor of the smaller chain, and it is natural in
`p`. They are chosen by induction on `k` (`Diagram.Family.succ`), each with `DirCx.exists_filler`.

On `Δ^k` this is the map from the nerve of the poset to that of `E` (`Diagram.Family.nerveMap`).
The cocycle condition at `b ⋆ Δ^k` says that a strict cocycle, pulled back along this map,
represents its values on the shapes (`hasNerveMap`).
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

open DirCx

namespace Diagram

variable {E : NUCat.{0}} (D : Diagram E)

/-- Functors `D_p ⋆ Δ^k ⟶ E` for all chains `t` with fewer than `N + 1` elements and all `p ≤ t 0`,
which fit together. -/
structure Family (N : ℕ) where
  G : ∀ {k : ℕ} (t : Fin (k + 1) → D.P), StrictMono t → k < N → ∀ p, p ≤ t 0 →
    (cone (D.good p) k ⟶ E)
  base : ∀ {k : ℕ} (t : Fin (k + 1) → D.P) (ht : StrictMono t) (hk : k < N) (p : D.P)
    (hp : p ≤ t 0), coneBase (D.good p) k ≫ G t ht hk p hp = D.map p
  face : ∀ {m k : ℕ} (f : Fin (m + 1) ↪o Fin (k + 1)) (t : Fin (k + 1) → D.P) (ht : StrictMono t)
    (hk : k < N) (hm : m < N) (p : D.P) (hp : p ≤ t 0) (hp' : p ≤ (t ∘ f) 0),
    coneFace (D.good p) f ≫ G t ht hk p hp = G (t ∘ f) (ht.comp f.strictMono) hm p hp'
  mid : ∀ {k : ℕ} (t : Fin (k + 1) → D.P) (ht : StrictMono t) (hk : k < N) (p r : D.P)
    (h : p ≤ r) (hr : r ≤ t 0) (hp : p ≤ t 0),
    coneMap (D.incl h) (D.good p) (D.good r) k ≫ G t ht hk r hr = G t ht hk p hp

theorem fin_card_le {m k : ℕ} (f : Fin (m + 1) ↪o Fin (k + 1)) : m ≤ k := by
  have h := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_fin, Fintype.card_fin] at h
  omega

theorem emb_refl {k : ℕ} (f : Fin (k + 1) ↪o Fin (k + 1)) : f = RelEmbedding.refl (· ≤ ·) := by
  refine emb_eq (s := Finset.univ) ?_ (fun x => Finset.mem_univ _) fun x => Finset.mem_univ _
  rw [Finset.card_univ, Fintype.card_fin]

variable {D}

/-- One more step: functors for the chains with one more element. -/
theorem Family.succ {p : E ⟶ EM (ZMod 2 × ZMod 2) 3} (hp : NUCat.TrivFib p) {N : ℕ}
    (F : D.Family N) : Nonempty (D.Family (N + 1)) := by
  have ex (k : ℕ) (t : Fin (k + 1) → D.P) (ht : StrictMono t) (hk : k ≤ N) :
      ∃ H : cone (D.good (t 0)) k ⟶ E, coneBase (D.good (t 0)) k ≫ H = D.map (t 0) ∧
        ∀ (m : ℕ) (f : Fin (m + 1) ↪o Fin (k + 1)) (hm : m < k),
          coneFace (D.good (t 0)) f ≫ H = F.G (t ∘ f) (ht.comp f.strictMono)
            (Nat.lt_of_lt_of_le hm hk) (t 0) (ht.monotone (Fin.zero_le _)) :=
    exists_filler (D.good (t 0)) (D.acyclic (t 0)) hp (D.map (t 0))
      (fun m f hm => F.G (t ∘ f) (ht.comp f.strictMono) (Nat.lt_of_lt_of_le hm hk) (t 0)
        (ht.monotone (Fin.zero_le _)))
      (fun m f hm => F.base _ _ _ _ _)
      (fun l m g f hl hm => F.face g (t ∘ f) _ _ (Nat.lt_of_lt_of_le hl hk) _ _
        (ht.monotone (Fin.zero_le _)))
  choose H hb hf using ex
  -- the new functors, for all `p` below the chain
  let G' (k : ℕ) (t : Fin (k + 1) → D.P) (ht : StrictMono t) (hk : k ≤ N) (p : D.P)
      (hp : p ≤ t 0) : cone (D.good p) k ⟶ E :=
    coneMap (D.incl hp) (D.good p) (D.good (t 0)) k ≫ H k t ht hk
  have b' (k : ℕ) (t : Fin (k + 1) → D.P) (ht : StrictMono t) (hk : k ≤ N) (p : D.P)
      (hp : p ≤ t 0) : coneBase (D.good p) k ≫ G' k t ht hk p hp = D.map p := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [coneBase_map, Category.assoc, hb]
    exact D.incl_map hp
  have f' (m k : ℕ) (f : Fin (m + 1) ↪o Fin (k + 1)) (t : Fin (k + 1) → D.P) (ht : StrictMono t)
      (hk : k ≤ N) (hm : m < k) (hm' : m < N) (p : D.P) (hp : p ≤ t 0) (hp' : p ≤ (t ∘ f) 0) :
      coneFace (D.good p) f ≫ G' k t ht hk p hp =
        F.G (t ∘ f) (ht.comp f.strictMono) hm' p hp' := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [coneFace_map, Category.assoc, hf k t ht hk m f hm]
    exact F.mid _ _ _ _ _ _ _ _
  have m' (k : ℕ) (t : Fin (k + 1) → D.P) (ht : StrictMono t) (hk : k ≤ N) (p r : D.P)
      (h : p ≤ r) (hr : r ≤ t 0) (hp : p ≤ t 0) :
      coneMap (D.incl h) (D.good p) (D.good r) k ≫ G' k t ht hk r hr = G' k t ht hk p hp := by
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (fun q => q ≫ H k t ht hk)
      ((coneMap_trans (D.incl h) (D.incl hr) (D.good p) (D.good r) (D.good (t 0)) k).symm.trans
        (congrArg (fun q => coneMap q (D.good p) (D.good (t 0)) k) (D.incl_comp h hr)))
  exact ⟨{
    G := fun {k} t ht hk p hp =>
      if h : k < N then F.G t ht h p hp else G' k t ht (Nat.le_of_lt_succ hk) p hp
    base := fun {k} t ht hk p hp => by
      by_cases h : k < N
      · exact (congrArg (fun q => coneBase (D.good p) k ≫ q) (dite_eq_left h)).trans
          (F.base t ht h p hp)
      · exact (congrArg (fun q => coneBase (D.good p) k ≫ q) (dite_eq_right h)).trans
          (b' k t ht (Nat.le_of_lt_succ hk) p hp)
    face := fun {m k} f t ht hk hm p hp hp' => by
      have hmk := fin_card_le f
      by_cases h : k < N
      · have h' : m < N := by omega
        exact (congrArg (fun q => coneFace (D.good p) f ≫ q) (dite_eq_left h)).trans
          ((F.face f t ht h h' p hp hp').trans (Eq.symm (dite_eq_left h')))
      · by_cases h' : m < k
        · have h'' : m < N := by omega
          exact (congrArg (fun q => coneFace (D.good p) f ≫ q) (dite_eq_right h)).trans
            ((f' m k f t ht (Nat.le_of_lt_succ hk) h' h'' p hp hp').trans
              (Eq.symm (dite_eq_left h'')))
        · obtain rfl : m = k := by omega
          obtain rfl := emb_refl f
          exact (congrArg (fun q => q ≫ _) (coneFace_refl (D.good p) _)).trans
            (Category.id_comp _)
    mid := fun {k} t ht hk p r h hr hp => by
      by_cases h' : k < N
      · exact (congrArg (fun q => coneMap (D.incl h) (D.good p) (D.good r) k ≫ q)
          (dite_eq_left h')).trans ((F.mid t ht h' p r h hr hp).trans (Eq.symm (dite_eq_left h')))
      · exact (congrArg (fun q => coneMap (D.incl h) (D.good p) (D.good r) k ≫ q)
          (dite_eq_right h')).trans ((m' k t ht (Nat.le_of_lt_succ hk) p r h hr hp).trans
            (Eq.symm (dite_eq_right h'))) }⟩

theorem exists_family {p : E ⟶ EM (ZMod 2 × ZMod 2) 3} (hp : NUCat.TrivFib p) (N : ℕ) :
    Nonempty (D.Family N) := by
  induction N with
  | zero =>
    exact ⟨{
      G := fun _ _ hk => absurd hk (Nat.not_lt_zero _)
      base := fun _ _ hk => absurd hk (Nat.not_lt_zero _)
      face := fun _ _ _ hk => absurd hk (Nat.not_lt_zero _)
      mid := fun _ _ hk => absurd hk (Nat.not_lt_zero _) }⟩
  | succ N ih =>
    obtain ⟨F⟩ := ih
    exact F.succ hp

/-- A chain has at most as many elements as the poset. -/
theorem chain_lt {k : ℕ} {t : Fin (k + 1) → D.P} (ht : StrictMono t) : k < Fintype.card D.P := by
  have h := Fintype.card_le_of_injective t ht.injective
  rw [Fintype.card_fin] at h
  exact h

namespace Family

variable (F : D.Family (Fintype.card D.P))

/-- The functor `D_p ⋆ Δ^k ⟶ E` of a chain `t` and `p ≤ t 0`. -/
def fn {k : ℕ} (t : Fin (k + 1) → D.P) (ht : StrictMono t) (p : D.P) (hp : p ≤ t 0) :
    cone (D.good p) k ⟶ E := F.G t ht (chain_lt ht) p hp

/-- The map of nerves. -/
def nerveMap : D.NerveMap where
  app {k} t ht := coneTop (D.good (t 0)) k ≫ F.fn t ht (t 0) le_rfl
  face {m n} f t ht := by
    have h₀ : t 0 ≤ t (f 0) := ht.monotone (Fin.zero_le _)
    have h₁ := coneTop_face (D.good (t 0)) f
    have h₂ : coneFace (D.good (t 0)) f ≫ F.fn t ht (t 0) le_rfl =
        F.fn (t ∘ f) (ht.comp f.strictMono) (t 0) h₀ := F.face f t ht _ _ (t 0) le_rfl h₀
    have h₃ : coneMap (D.incl h₀) (D.good (t 0)) (D.good (t (f 0))) m ≫
        F.fn (t ∘ f) (ht.comp f.strictMono) (t (f 0)) le_rfl =
          F.fn (t ∘ f) (ht.comp f.strictMono) (t 0) h₀ :=
      F.mid (t ∘ f) _ _ (t 0) (t (f 0)) h₀ le_rfl h₀
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun q => q ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun q => coneTop (D.good (t 0)) m ≫ q) (h₂.trans h₃.symm)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (fun q => q ≫ F.fn (t ∘ f) (ht.comp f.strictMono) (t (f 0)) le_rfl)
      (coneTop_map (D.incl h₀) (D.good (t 0)) (D.good (t (f 0))) m)

/-! ## The values of a strict cocycle -/

section Values

variable {A : Type} [AddCommGroup A] {n : ℕ} (z : E ⟶ EM A n) (φ : A →+ ZMod 2)

/-- The value of the cocycle on the arrow of `b ⋆ Δ^k`, or of `Δ^k`, or of `b`. -/
def val {k : ℕ} (t : Fin (k + 1) → D.P) (ht : StrictMono t) (p : D.P) (hp : p ≤ t 0)
    (r : ((D.shape p).join (simplex k)).B) : ZMod 2 :=
  φ (EM.value (F.fn t ht p hp ≫ z) (atom (join_good (D.good p) (simplex_good k)) r))

open Classical in
/-- The cochain whose coboundary is the difference. -/
noncomputable def u (k : ℕ) (t : Fin (k + 1) → D.P) (p : D.P) (b : (D.shape p).B) : ZMod 2 :=
  if h : StrictMono t ∧ p ≤ t 0 then F.val z φ t h.1 p h.2 (joinPair b (full k)) else 0

theorem u_eq {k : ℕ} (t : Fin (k + 1) → D.P) (ht : StrictMono t) (p : D.P) (hp : p ≤ t 0)
    (b : (D.shape p).B) : F.u z φ k t p b = F.val z φ t ht p hp (joinPair b (full k)) :=
  dite_eq_left ⟨ht, hp⟩

theorem val_base {k : ℕ} (t : Fin (k + 1) → D.P) (ht : StrictMono t) (p : D.P) (hp : p ≤ t 0)
    (b : (D.shape p).B) (hb : (D.shape p).dim b = n) :
    F.val z φ t ht p hp ((joinInl (D.shape p) (simplex k)).toFun b) = D.onShapes z φ p b := by
  refine Eq.trans ?_ (ite_eq_left hb).symm
  have h := comp_atom (joinInl (D.shape p) (simplex k)) (D.good p)
    (join_good (D.good p) (simplex_good k)) (F.fn t ht p hp) b
  have h' := toFun_congr (F.base t ht (chain_lt ht) p hp) (atom (D.good p) b)
  exact congrArg (fun v => φ (EM.val (z.toFun v))) (h.symm.trans h')

theorem val_top {k : ℕ} (t : Fin (k + 1) → D.P) (ht : StrictMono t) :
    F.val z φ t ht (t 0) le_rfl ((joinInr (D.shape (t 0)) (simplex k)).toFun (full k)) =
      F.nerveMap.onChains z φ k t := by
  refine Eq.trans ?_ (dite_eq_left ht).symm
  have h := comp_atom (joinInr (D.shape (t 0)) (simplex k)) (simplex_good k)
    (join_good (D.good (t 0)) (simplex_good k)) (F.fn t ht (t 0) le_rfl) (full k)
  rw [atom_simplexOn] at h
  exact congrArg (fun v => φ (EM.val (z.toFun v))) h.symm

theorem val_facet {k : ℕ} (t : Fin (k + 2) → D.P) (ht : StrictMono t) (p : D.P) (hp : p ≤ t 0)
    (i : Fin (k + 2)) (hp' : p ≤ (t ∘ i.succAbove) 0) (b : (D.shape p).B) :
    F.val z φ t ht p hp (joinPair b (facet i)) =
      F.val z φ (t ∘ i.succAbove) (ht.comp (Fin.strictMono_succAbove i)) p hp'
        (joinPair b (full k)) := by
  have h := comp_atom ((simplexIncl (Fin.succAboveOrderEmb i)).joinRight (D.shape p))
    (join_good (D.good p) (simplex_good k)) (join_good (D.good p) (simplex_good (k + 1)))
    (F.fn t ht p hp) (joinPair b (full k))
  have h' := toFun_congr (F.face (Fin.succAboveOrderEmb i) t ht (chain_lt ht)
    (chain_lt (ht.comp (Fin.strictMono_succAbove i))) p hp hp')
    (atom (join_good (D.good p) (simplex_good k)) (joinPair b (full k)))
  exact congrArg (fun v => φ (EM.val (z.toFun v))) (h.symm.trans h')

/-- The sum over a row of `g ⋆ id`. -/
theorem sum_row {K L M : DirCx} (g : ChMap K L) (b : K.B) (m : M.B) (y : (L.join M).B → A) :
    ∑ r, (g.join M).c (joinPair b m) r • y r = ∑ a, g.c b a • y (joinPair a m) := by
  refine (Fintype.sum_of_injective (fun a : L.B => (joinPair a m : (L.join M).B)) ?_ _ _
    (fun r hr => ?_) fun a => ?_).symm
  · exact fun a a' h => Option.some.inj (congrArg (fun r : (L.join M).B => r.1.1) h)
  · have h : (g.join M).c (joinPair b m) r = 0 := by
      refine Classical.byContradiction fun h => hr ?_
      obtain ⟨h₁, h₂⟩ := g.jc_ne h
      obtain ⟨⟨a, m'⟩, hr'⟩ := r
      cases a with
      | none => exact absurd rfl h₂
      | some a => exact ⟨a, Subtype.ext (Prod.ext rfl h₁)⟩
    rw [h, zero_smul]
  · have h : g.jc ((some b, some m) : Option K.B × Option M.B) (some a, some m) = g.c b a :=
      ite_eq_left rfl
    exact congrArg (fun k : ℕ => k • y (joinPair a m)) h.symm

theorem val_mid {k : ℕ} (t : Fin (k + 1) → D.P) (ht : StrictMono t) (p r : D.P) (h : p ≤ r)
    (hr : r ≤ t 0) (hp : p ≤ t 0) (b : (D.shape p).B) (hb : (D.shape p).dim b + k + 1 = n) :
    F.val z φ t ht p hp (joinPair b (full k)) =
      ∑ a, ((D.incl h).c b a : ZMod 2) * F.val z φ t ht r hr (joinPair a (full k)) := by
  have hd : ((D.shape p).join (simplex k)).dim (joinPair b (full k)) = n := by
    have h₁ := full_dim k
    change (D.shape p).dim b + 1 + ((simplex k).dim (full k) + 1) - 1 = n
    omega
  have h₁ := value_push ((D.incl h).join (simplex k)) (join_good (D.good p) (simplex_good k))
    (F.fn t ht r hr ≫ z) (joinPair b (full k)) hd
  have h₂ := toFun_congr (F.mid t ht (chain_lt ht) p r h hr hp)
    (atom (join_good (D.good p) (simplex_good k)) (joinPair b (full k)))
  have h₃ : EM.value (F.fn t ht p hp ≫ z)
      (atom (join_good (D.good p) (simplex_good k)) (joinPair b (full k))) =
        ∑ a, (D.incl h).c b a • EM.value (F.fn t ht r hr ≫ z)
          (atom (join_good (D.good r) (simplex_good k)) (joinPair a (full k))) :=
    (congrArg (fun v => EM.val (z.toFun v)) h₂.symm).trans (h₁.trans (sum_row _ _ _ _))
  refine (congrArg φ h₃).trans ((map_sum φ _ _).trans (Finset.sum_congr rfl fun a _ => ?_))
  exact (map_nsmul φ _ _).trans (nsmul_eq_mul _ _)

/-- The cocycle condition at `b ⋆ Δ^k`. -/
theorem val_cocycle {k : ℕ} (t : Fin (k + 1) → D.P) (ht : StrictMono t) (p : D.P) (hp : p ≤ t 0)
    (b : (D.shape p).B) (hb : (D.shape p).dim b + k = n) :
    ∑ r, ((((D.shape p).join (simplex k)).d (joinPair b (full k)) r : ℤ) : ZMod 2) *
      F.val z φ t ht p hp r = 0 := by
  refine value_cocycle (F.fn t ht p hp ≫ z) φ (joinPair b (full k)) ?_
  have h₁ := full_dim k
  change (D.shape p).dim b + 1 + ((simplex k).dim (full k) + 1) - 1 = n + 1
  omega

/-- The pullback of a strict cocycle to the nerve represents its values on the shapes. -/
theorem represents :
    D.Represents n (D.onShapes z φ) (F.nerveMap.onChains z φ) (F.u z φ) where
  zero t b hb := by
    have ht : StrictMono t := Subsingleton.strictMono t
    have h := pair_cocycle (F.val z φ t ht (t 0) le_rfl) b (full 0)
      (F.val_cocycle z φ t ht (t 0) le_rfl b (by omega))
    rw [ite_eq_left (full_dim 0), sum_d_point, F.val_top z φ t ht,
      F.val_base z φ t ht (t 0) le_rfl b hb] at h
    have h' : ∑ a, (((D.shape (t 0)).d b a : ℤ) : ZMod 2) * F.u z φ 0 t (t 0) a =
        ∑ a, (((D.shape (t 0)).d b a : ℤ) : ZMod 2) *
          F.val z φ t ht (t 0) le_rfl (joinPair a (full 0)) :=
      Finset.sum_congr rfl fun a _ => by rw [F.u_eq z φ t ht (t 0) le_rfl a]
    rw [h']
    refine eq_of_add_two (Eq.trans ?_ h)
    abel
  succ k t ht b hb := by
    have hs (i : Fin (k + 2)) : StrictMono (t ∘ i.succAbove) :=
      ht.comp (Fin.strictMono_succAbove i)
    have h₀ (i : Fin (k + 2)) : t 0 ≤ (t ∘ i.succAbove) 0 := ht.monotone (Fin.zero_le _)
    have h := pair_cocycle (F.val z φ t ht (t 0) le_rfl) b (full (k + 1))
      (F.val_cocycle z φ t ht (t 0) le_rfl b (by omega))
    have hk : (simplex (k + 1)).dim (full (k + 1)) ≠ 0 := by
      rw [full_dim]
      exact Nat.succ_ne_zero k
    rw [ite_eq_right hk, sum_d_full, Fin.sum_univ_succ, F.val_top z φ t ht] at h
    -- the terms on the right
    have e₁ : ∑ a, (((D.shape (t 0)).d b a : ℤ) : ZMod 2) * F.u z φ (k + 1) t (t 0) a =
        ∑ a, (((D.shape (t 0)).d b a : ℤ) : ZMod 2) *
          F.val z φ t ht (t 0) le_rfl (joinPair a (full (k + 1))) :=
      Finset.sum_congr rfl fun a _ => by rw [F.u_eq z φ t ht (t 0) le_rfl a]
    have e₂ : ∑ i : Fin (k + 1), F.u z φ k (t ∘ i.succ.succAbove) (t 0) b =
        ∑ i : Fin (k + 1), F.val z φ t ht (t 0) le_rfl (joinPair b (facet i.succ)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [F.u_eq z φ _ (hs i.succ) (t 0) (h₀ i.succ) b,
          F.val_facet z φ t ht (t 0) le_rfl i.succ (h₀ i.succ) b]
    have e₃ : ∑ a, ((D.incl (ht.monotone (Fin.zero_le 1))).c b a : ZMod 2) *
        F.u z φ k (t ∘ Fin.succ) (t 1) a =
          F.val z φ t ht (t 0) le_rfl (joinPair b (facet 0)) := by
      have h₁ : t 1 ≤ (t ∘ (0 : Fin (k + 2)).succAbove) 0 := le_rfl
      refine Eq.trans ?_ (F.val_facet z φ t ht (t 0) le_rfl 0 (h₀ 0) b).symm
      refine Eq.trans ?_ (F.val_mid z φ _ (hs 0) (t 0) (t 1) (ht.monotone (Fin.zero_le 1)) h₁
        (h₀ 0) b (by omega)).symm
      exact Finset.sum_congr rfl fun a _ =>
        congrArg (fun v => ((D.incl (ht.monotone (Fin.zero_le 1))).c b a : ZMod 2) * v)
          (F.u_eq z φ (t ∘ (0 : Fin (k + 2)).succAbove) (hs 0) (t 1) h₁ a)
    rw [e₁, e₂, e₃]
    refine eq_of_add_two (Eq.trans ?_ h)
    abel

end Values

end Family

end Diagram

/-- **The functors on the shapes extend to a map of nerves**, and the pullback of a strict cocycle
represents its values on the shapes. -/
theorem hasNerveMap : HasNerveMap := by
  intro E p hp D
  obtain ⟨F⟩ := Diagram.exists_family (D := D) hp (Fintype.card D.P)
  exact ⟨F.nerveMap, fun A _ n z φ => ⟨F.u z φ, F.represents z φ⟩⟩

end HenryConjecture641.Lib
