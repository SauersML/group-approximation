import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic

/-!
# A row of groups in which each kills the next

The algebraic core of `research/aspherical-degree-one-self-map-with-kernel-proof.md` (the row of
Section 8, points (b), (c), (e) and the last sentence of (f), and the end of Section 7; the theorem there now uses
another row). Manifolds, asphericity and acyclicity are not treated here, so this file does not prove the theorem of
that page.

A *cell* is a group `A` with two copies `m P` and `p P` of a group `P`, such that killing the first copy
kills `A`, and killing the second leaves a copy of `P`.

* `cellOf`: every perfect group that is the normal closure of one element `a` has a cell.
* In the HNN extension `⟨A, t | t (m x) t⁻¹ = p x⟩` let `A(k) = t^k A t^-k`, and let `R` be the normal closure
  of `A(0)` in the kernel of the map to `ℤ`. Then `A(k) ≤ R` for `k ≥ 0` (`row_right`), and `A(-1)` is not
  contained in `R` if `P` is not trivial (`row_left`).
* `exists_surjective_not_injective`: an automorphism that maps a normal subgroup `Q` strictly into itself
  makes the quotient by `Q` a group that is not Hopfian.
-/

namespace AsphericalRow

open Subgroup
open scoped commutatorElement

noncomputable section

/-! ## Cells -/

/-- A group `A` with two copies of `P`: killing the first kills `A`, killing the second leaves `P`. -/
structure Cell (P A : Type*) [Group P] [Group A] where
  /-- the first copy, `P_-` -/
  m : P →* A
  /-- the second copy, `P_+` -/
  p : P →* A
  /-- a map to `P` that kills the second copy and is the identity on the first -/
  r : A →* P
  r_m : ∀ x, r (m x) = x
  r_p : ∀ x, r (p x) = 1
  p_inj : Function.Injective p
  kill : normalClosure (Set.range m) = ⊤

namespace Cell

variable {P A : Type*} [Group P] [Group A] (c : Cell P A)

theorem m_inj : Function.Injective c.m := fun x y h => by
  rw [← c.r_m x, ← c.r_m y, h]

end Cell

/-! ## Construction of a cell

`A = (P ∗ P) / ⟨⟨[z, p x] : x ∈ P⟩⟩` with `z = (p a)⁻¹ (m a)`. If `a` has infinite
order, this is the amalgam `P_- *_{a = (a, z)} (P_+ × ⟨z⟩)` of Section 8, with `w = u = a`. -/

section Construction

open Monoid

variable {P : Type*} [Group P] (a : P)

/-- the central letter `z` -/
def zeta : Coprod P P := (Coprod.inr a)⁻¹ * Coprod.inl a

/-- the relators: `z` commutes with the second copy -/
def rels : Set (Coprod P P) := Set.range fun x : P => ⁅zeta a, (Coprod.inr x : Coprod P P)⁆

/-- the group `A` -/
abbrev CellGroup : Type _ := Coprod P P ⧸ normalClosure (rels a)

/-- `P_- → A` -/
def cm : P →* CellGroup a := (QuotientGroup.mk' (normalClosure (rels a))).comp Coprod.inl

/-- `P_+ → A` -/
def cp : P →* CellGroup a := (QuotientGroup.mk' (normalClosure (rels a))).comp Coprod.inr

/-- the map of the free product to `P × P`: diagonal on the first copy, `x ↦ (x, 1)` on the second -/
def preTest : Coprod P P →* P × P :=
  Coprod.lift ((MonoidHom.id P).prod (MonoidHom.id P)) ((MonoidHom.id P).prod 1)

theorem preTest_inl (x : P) : preTest (Coprod.inl x) = (x, x) := by
  simp [preTest]

theorem preTest_inr (x : P) : preTest (Coprod.inr x) = (x, 1) := by
  simp [preTest]

theorem rels_le_ker : normalClosure (rels a) ≤ (preTest (P := P)).ker := by
  refine normalClosure_le_normal ?_
  rintro _ ⟨x, rfl⟩
  show preTest ⁅zeta a, (Coprod.inr x : Coprod P P)⁆ = 1
  rw [map_commutatorElement, zeta, map_mul, map_inv, preTest_inl, preTest_inr, preTest_inr,
    commutatorElement_def]
  ext <;> simp

/-- the map `A → P × P` -/
def test : CellGroup a →* P × P :=
  QuotientGroup.lift _ preTest fun _ hy => rels_le_ker a hy

theorem test_cm (x : P) : test a (cm a x) = (x, x) := preTest_inl x

theorem test_cp (x : P) : test a (cp a x) = (x, 1) := preTest_inr x

/-- the relation in `A` -/
theorem cell_rel (x : P) :
    Commute ((cp a a)⁻¹ * cm a a) (cp a x) := by
  have h : (QuotientGroup.mk' (normalClosure (rels a))) ⁅zeta a, (Coprod.inr x : Coprod P P)⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).2 (subset_normalClosure ⟨x, rfl⟩)
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h
  rw [zeta, map_mul, map_inv] at h
  exact h

variable {a}

/-- If `P` is perfect and the normal closure of `a`, then killing the first copy kills `A`. -/
theorem cell_kill (hperf : _root_.commutator P = ⊤) (ha : normalClosure {a} = ⊤) :
    normalClosure (Set.range (cm a)) = ⊤ := by
  set N : Subgroup (CellGroup a) := normalClosure (Set.range (cm a))
  haveI : N.Normal := normalClosure_normal
  let f : P →* CellGroup a ⧸ N := (QuotientGroup.mk' N).comp (cp a)
  have hm : ∀ x, (QuotientGroup.mk' N) (cm a x) = 1 := fun x =>
    (QuotientGroup.eq_one_iff _).2 (subset_normalClosure ⟨x, rfl⟩)
  -- the image of `a` is central in the image of `P_+`
  have hcomm : ∀ x, Commute (f a) (f x) := fun x => by
    have h := (cell_rel a x).map (QuotientGroup.mk' N)
    rw [map_mul, map_inv, hm, mul_one] at h
    exact (Commute.inv_left_iff).1 h
  -- so everything is central in the image of `P_+`
  have hcen : ∀ y x, Commute (f y) (f x) := by
    have hle : normalClosure {a} ≤ (center f.range).comap f.rangeRestrict := by
      refine normalClosure_le_normal ?_
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      show f.rangeRestrict a ∈ center f.range
      refine mem_center_iff.2 ?_
      rintro ⟨_, x, rfl⟩
      exact Subtype.ext (hcomm x).symm.eq
    intro y x
    have hy0 : y ∈ normalClosure {a} := ha ▸ mem_top y
    have hy : f.rangeRestrict y ∈ center f.range := hle hy0
    have h := mem_center_iff.1 hy (f.rangeRestrict x)
    exact (congrArg Subtype.val h).symm
  -- so the image of `P_+` is abelian and perfect
  have hone : ∀ x, f x = 1 := by
    have hle : _root_.commutator P ≤ f.ker := by
      rw [_root_.commutator_def]
      refine commutator_le.2 fun y _ x _ => ?_
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact hcen y x
    intro x
    have hx : x ∈ _root_.commutator P := hperf ▸ mem_top x
    exact hle hx
  refine (Subgroup.eq_top_iff' N).2 fun y => ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  induction y using Coprod.induction_on with
  | inl x => exact subset_normalClosure ⟨x, rfl⟩
  | inr x => exact (QuotientGroup.eq_one_iff _).1 (hone x)
  | mul x y hx hy => exact mul_mem hx hy

/-- **Section 8, (b) and (c).** A perfect group that is the normal closure of one element has a cell. -/
def cellOf (hperf : _root_.commutator P = ⊤) (ha : normalClosure {a} = ⊤) : Cell P (CellGroup a) where
  m := cm a
  p := cp a
  r := (MonoidHom.snd P P).comp (test a)
  r_m x := congrArg Prod.snd (test_cm a x)
  r_p x := congrArg Prod.snd (test_cp a x)
  p_inj x y h := by
    have := congrArg (fun z => (test a z).1) h
    simpa [test_cp] using this
  kill := cell_kill hperf ha

end Construction

/-! ## The row -/

section Row

variable {P A : Type*} [Group P] [Group A] (c : Cell P A)

/-- the isomorphism from the first copy to the second -/
def glue : c.m.range ≃* c.p.range :=
  (MonoidHom.ofInjective c.m_inj).symm.trans (MonoidHom.ofInjective c.p_inj)

theorem glue_apply (x : P) (h : c.m x ∈ c.m.range) : ((glue c ⟨c.m x, h⟩ : c.p.range) : A) = c.p x := by
  have : (⟨c.m x, h⟩ : c.m.range) = MonoidHom.ofInjective c.m_inj x := Subtype.ext rfl
  have h2 : glue c ⟨c.m x, h⟩ = MonoidHom.ofInjective c.p_inj x := by
    rw [this, glue, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  exact congrArg Subtype.val h2

/-- `A^ = ⟨A, t | t (m x) t⁻¹ = p x⟩` -/
abbrev Hat : Type _ := HNNExtension A c.m.range c.p.range (glue c)

/-- the inclusion of `A` -/
abbrev inc : A →* Hat c := HNNExtension.of

/-- the stable letter -/
abbrev st : Hat c := HNNExtension.t

theorem st_mul (x : P) : st c * inc c (c.m x) = inc c (c.p x) * st c := by
  have h := HNNExtension.t_mul_of (φ := glue c) ⟨c.m x, x, rfl⟩
  rwa [glue_apply] at h

theorem st_conj (x : P) : inc c (c.p x) = st c * inc c (c.m x) * (st c)⁻¹ := by
  rw [st_mul, mul_inv_cancel_right]

/-- the height `A^ → ℤ` -/
def height : Hat c →* Multiplicative ℤ :=
  HNNExtension.lift 1 (Multiplicative.ofAdd 1) fun _ => by simp

@[simp] theorem height_inc (x : A) : height c (inc c x) = 1 := by simp [height]

@[simp] theorem height_st : height c (st c) = Multiplicative.ofAdd 1 := by simp [height]

/-- `A(k) = t^k A t^-k`, as a map to the kernel of the height -/
def conjA (k : ℤ) : A →* (height c).ker :=
  ((MulAut.conj (st c ^ k)).toMonoidHom.comp (inc c)).codRestrict (height c).ker fun x => by
    show height c (st c ^ k * inc c x * (st c ^ k)⁻¹) = 1
    rw [map_mul, map_mul, map_inv, height_inc, mul_one, mul_inv_cancel]

theorem conjA_coe (k : ℤ) (x : A) : (conjA c k x : Hat c) = st c ^ k * inc c x * (st c ^ k)⁻¹ := rfl

/-- the second copy in `A(k)` is the first copy in `A(k+1)` -/
theorem conjA_succ (k : ℤ) (x : P) : conjA c (k + 1) (c.m x) = conjA c k (c.p x) := by
  refine Subtype.ext ?_
  rw [conjA_coe, conjA_coe, st_conj, zpow_add_one]
  group

/-- `R`, the normal closure of `A(0)` in the kernel of the height -/
def R : Subgroup (height c).ker := normalClosure (Set.range (conjA c 0))

instance : (R c).Normal := normalClosure_normal

/-- **Section 8, (e).** `A(k) ≤ R` for `k ≥ 0`. -/
theorem row_right (k : ℕ) (x : A) : conjA c k x ∈ R c := by
  induction k generalizing x with
  | zero =>
    rw [Nat.cast_zero]
    exact subset_normalClosure ⟨x, rfl⟩
  | succ k ih =>
    have hle : normalClosure (Set.range c.m) ≤ (R c).comap (conjA c ((k + 1 : ℕ) : ℤ)) := by
      refine normalClosure_le_normal ?_
      rintro _ ⟨y, rfl⟩
      show conjA c ((k + 1 : ℕ) : ℤ) (c.m y) ∈ R c
      rw [Nat.cast_add_one, conjA_succ]
      exact ih _
    exact hle (c.kill ▸ mem_top x)

/-! ### The action that sees `A(-1)`

`A^` acts on `ℤ × A^`. The letter `t` lowers the first coordinate by one. An element `x` of `A` multiplies the
second coordinate over `n` by `F n x`: this is `t^n x t^-n` for `n ≤ -2`, it is `t⁻¹ (m (r x)) t` for `n = -1`,
and 1 for `n ≥ 0`. -/

/-- the factor over `n` -/
def F (n : ℤ) : A →* Hat c :=
  if n ≤ -2 then (MulAut.conj (st c ^ n)).toMonoidHom.comp (inc c)
  else if n = -1 then (MulAut.conj (st c ^ (-1 : ℤ))).toMonoidHom.comp ((inc c).comp (c.m.comp c.r))
  else 1

theorem F_low {n : ℤ} (h : n ≤ -2) (x : A) : F c n x = st c ^ n * inc c x * (st c ^ n)⁻¹ := by
  rw [F, if_pos h]; rfl

theorem F_neg_one (x : A) :
    F c (-1) x = st c ^ (-1 : ℤ) * inc c (c.m (c.r x)) * (st c ^ (-1 : ℤ))⁻¹ := by
  rw [F, if_neg (by norm_num), if_pos rfl]; rfl

theorem F_high {n : ℤ} (h : 0 ≤ n) (x : A) : F c n x = 1 := by
  rw [F, if_neg (by omega), if_neg (by omega), MonoidHom.one_apply]

/-- the factors respect the relation `t (m x) t⁻¹ = p x` -/
theorem F_rel (n : ℤ) (x : P) : F c n (c.m x) = F c (n - 1) (c.p x) := by
  have key : ∀ k : ℤ, st c ^ k * inc c (c.m x) * (st c ^ k)⁻¹ =
      st c ^ (k - 1) * inc c (c.p x) * (st c ^ (k - 1))⁻¹ := fun k => by
    rw [st_conj, zpow_sub_one]
    group
  rcases lt_trichotomy n (-1) with h | h | h
  · rw [F_low c (by omega), F_low c (by omega), key]
  · subst h
    rw [F_neg_one, c.r_m, F_low c (by norm_num), key]
  · rcases (show n = 0 ∨ 1 ≤ n by omega) with h0 | h1
    · subst h0
      rw [F_high c le_rfl, zero_sub, F_neg_one, c.r_p, map_one, map_one, mul_one, mul_inv_cancel]
    · rw [F_high c (by omega), F_high c (by omega)]

/-- the action of `A` -/
def actA : A →* Equiv.Perm (ℤ × Hat c) where
  toFun x :=
    { toFun := fun q => (q.1, F c q.1 x * q.2)
      invFun := fun q => (q.1, (F c q.1 x)⁻¹ * q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  map_one' := by ext q <;> simp
  map_mul' x y := by ext q <;> simp [mul_assoc]

/-- the action of `t` -/
def shift : Equiv.Perm (ℤ × Hat c) where
  toFun q := (q.1 - 1, q.2)
  invFun q := (q.1 + 1, q.2)
  left_inv q := by simp
  right_inv q := by simp

/-- the action of `A^` on `ℤ × A^` -/
def act : Hat c →* Equiv.Perm (ℤ × Hat c) :=
  HNNExtension.lift (actA c) (shift c) (by
    rintro ⟨_, x, rfl⟩
    rw [glue_apply]
    refine Equiv.ext fun q => ?_
    show (q.1 - 1, F c q.1 (c.m x) * q.2) = (q.1 - 1, F c (q.1 - 1) (c.p x) * q.2)
    rw [F_rel])

theorem act_inc (x : A) (q : ℤ × Hat c) : act c (inc c x) q = (q.1, F c q.1 x * q.2) := by
  rw [act, HNNExtension.lift_of]; rfl

theorem act_st (q : ℤ × Hat c) : act c (st c) q = (q.1 - 1, q.2) := by
  rw [act, HNNExtension.lift_t]; rfl

/-- the first coordinate moves by the height -/
theorem act_fst (y : Hat c) : ∀ q, (act c y q).1 = q.1 - Multiplicative.toAdd (height c y) := by
  induction y using HNNExtension.induction_on with
  | of x => intro q; rw [act_inc, height_inc]; simp
  | t => intro q; rw [act_st, height_st]; simp
  | mul x y hx hy =>
    intro q
    rw [map_mul, Equiv.Perm.mul_apply, hx, hy, map_mul, toAdd_mul]
    ring
  | inv x hx =>
    intro q
    have h := hx (act c x⁻¹ q)
    have h2 : act c x (act c x⁻¹ q) = q := by
      rw [map_inv]
      exact (act c x).apply_symm_apply q
    rw [h2] at h
    rw [map_inv (height c), toAdd_inv]
    omega

/-- the elements of height 0 that fix every point over 0 -/
def Fix : Subgroup (height c).ker where
  carrier := {y | ∀ g, act c (y : Hat c) (0, g) = (0, g)}
  one_mem' := by
    show ∀ g, act c (1 : Hat c) (0, g) = (0, g)
    intro g
    rw [map_one, Equiv.Perm.one_apply]
  mul_mem' {y z} hy hz := by
    show ∀ g, act c ((y : Hat c) * z) (0, g) = (0, g)
    intro g
    have h1 : act c (y : Hat c) (0, g) = (0, g) := hy g
    have h2 : act c (z : Hat c) (0, g) = (0, g) := hz g
    rw [map_mul, Equiv.Perm.mul_apply, h2, h1]
  inv_mem' {y} hy := by
    show ∀ g, act c ((y : Hat c)⁻¹) (0, g) = (0, g)
    intro g
    have h1 : act c (y : Hat c) (0, g) = (0, g) := hy g
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq]
    exact h1.symm

instance : (Fix c).Normal where
  conj_mem y hy z := by
    show ∀ g, act c ((z : Hat c) * y * (z : Hat c)⁻¹) (0, g) = (0, g)
    intro g
    have hz : height c (z : Hat c) = 1 := z.2
    have h0 : (act c (z : Hat c)⁻¹ (0, g)).1 = 0 := by
      rw [act_fst, map_inv, hz]; simp
    obtain ⟨g', hg'⟩ : ∃ g', act c (z : Hat c)⁻¹ (0, g) = (0, g') :=
      ⟨_, Prod.ext h0 rfl⟩
    have h1 : act c (y : Hat c) (0, g') = (0, g') := hy g'
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg', h1, ← hg', map_inv]
    exact (act c (z : Hat c)).apply_symm_apply (0, g)

theorem R_le_Fix : R c ≤ Fix c := by
  refine normalClosure_le_normal ?_
  rintro _ ⟨x, rfl⟩
  show ∀ g, act c (conjA c 0 x : Hat c) (0, g) = (0, g)
  intro g
  rw [conjA_coe, zpow_zero, one_mul, inv_one, mul_one, act_inc]
  show ((0 : ℤ), F c 0 x * g) = (0, g)
  rw [F_high c le_rfl, one_mul]

/-- **Section 8, (f).** `A(-1)` is not contained in `R`: no element of its first copy of `P`, except 1,
lies in `R`. -/
theorem conjA_neg_one_mem_R {x : P} (h : conjA c (-1) (c.m x) ∈ R c) : x = 1 := by
  have h1 : act c (conjA c (-1) (c.m x) : Hat c) (0, 1) = (0, 1) := R_le_Fix c h 1
  rw [conjA_coe, zpow_neg_one, inv_inv, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    act_st, act_inc, map_inv, Equiv.Perm.inv_eq_iff_eq, act_st] at h1
  have h2 : F c (0 - 1) (c.m x) * 1 = 1 := congrArg Prod.snd h1
  rw [zero_sub, mul_one, F_neg_one, c.r_m, conj_eq_one_iff] at h2
  exact c.m_inj (by rw [map_one]; exact HNNExtension.of_injective _ (by rw [h2, map_one]))

/-- **Section 8, (f).** If `P` is not trivial, then `A(-1)` is not contained in `R`. -/
theorem row_left [Nontrivial P] : ∃ x : A, conjA c (-1) x ∉ R c := by
  obtain ⟨x, hx⟩ := exists_ne (1 : P)
  exact ⟨c.m x, fun h => hx (conjA_neg_one_mem_R c h)⟩

end Row

/-! ## Groups `P` that can be used: the statement is not empty -/

/-- Every simple group that is not abelian is perfect and the normal closure of each element that does not
commute with some other one (these are all elements except 1). -/
theorem simple_perfect (P : Type*) [Group P] [IsSimpleGroup P] {x y : P} (hxy : ¬ Commute x y) :
    _root_.commutator P = ⊤ ∧ normalClosure {x} = ⊤ := by
  constructor
  · refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (_root_.commutator P) inferInstance).resolve_left ?_
    intro h
    have hm : ⁅x, y⁆ ∈ _root_.commutator P := by
      rw [_root_.commutator_def]
      exact commutator_mem_commutator (mem_top x) (mem_top y)
    rw [h, mem_bot, commutatorElement_eq_one_iff_commute] at hm
    exact hxy hm
  · refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ normalClosure_normal).resolve_left ?_
    intro h
    have hm : x ∈ normalClosure {x} := subset_normalClosure rfl
    rw [h, mem_bot] at hm
    exact hxy (by rw [hm]; exact Commute.one_left y)

/-! ## The end -/

/-- **The algebraic end of Section 7.** If an automorphism maps a normal subgroup `Q` strictly into itself, then
the quotient by `Q` has a surjective endomorphism that is not injective. -/
theorem exists_surjective_not_injective {E : Type*} [Group E] (Q : Subgroup E) [Q.Normal] (α : E ≃* E)
    (h : Q.map α.toMonoidHom < Q) :
    ∃ f : E ⧸ Q →* E ⧸ Q, Function.Surjective f ∧ ¬ Function.Injective f := by
  have hle : Q ≤ Q.comap α.toMonoidHom := map_le_iff_le_comap.1 h.le
  refine ⟨QuotientGroup.map Q Q α.toMonoidHom hle, ?_, ?_⟩
  · intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨QuotientGroup.mk (α.symm y), ?_⟩
    rw [QuotientGroup.map_mk]
    exact congrArg (QuotientGroup.mk (s := Q)) (α.apply_symm_apply y)
  · intro hinj
    obtain ⟨q, hq, hq'⟩ := SetLike.exists_of_lt h
    have h1 : QuotientGroup.map Q Q α.toMonoidHom hle (QuotientGroup.mk (α.symm q)) = 1 := by
      rw [QuotientGroup.map_mk]
      show (QuotientGroup.mk (α (α.symm q)) : E ⧸ Q) = 1
      rw [α.apply_symm_apply]
      exact (QuotientGroup.eq_one_iff q).2 hq
    have h2 : (QuotientGroup.mk (α.symm q) : E ⧸ Q) = 1 := hinj (h1.trans (map_one _).symm)
    exact hq' ⟨α.symm q, (QuotientGroup.eq_one_iff _).1 h2, α.apply_symm_apply q⟩

end

end AsphericalRow
