import GroupApproximation.DeepDeadEnds.Config
import GroupApproximation.DeepDeadEnds.Criterion

/-!
# The group

The free group `F` acts on good configurations from the right, by `(shift g c) x = c (g x)`. A
finite set `A` of lamps is seen as the function `c ↦ ∑_{x ∈ A} c x` on good configurations. So there
is a lamp at each element of `F`, and two finite sets of lamps are the same *pattern* if no good
configuration can tell them apart. In particular, for each level `Y` and each `g`, the sets
`{g · pt Y i} + g A`, `i = (A, w)` in `Y`, are all the same.

The patterns form a commutative group `Pattern` on which `F` acts by `act`, and each pattern is a
product of translates of the one lamp at `1`. Our group is `Pattern ⋊[act] F`.
-/

namespace DeadEnds

lemma sum_symmDiff (A B : Finset F) (f : F → ZMod 2) :
    ∑ x ∈ symmDiff A B, f x = ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff,
    ← Finset.sum_inter_add_sum_sdiff A B f, ← Finset.sum_inter_add_sum_sdiff B A f,
    Finset.inter_comm B A]
  have h := CharTwo.add_self_eq_zero (∑ x ∈ A ∩ B, f x)
  linear_combination -h

/-- The good configurations. -/
abbrev Conf := {c : F → ZMod 2 // Good c}

/-- The action of the free group on good configurations, from the right. -/
def shift (g : F) (c : Conf) : Conf := ⟨fun x => c.1 (g * x), c.2.shift g⟩

lemma shift_one (c : Conf) : shift 1 c = c :=
  Subtype.ext (funext fun x => congrArg c.1 (one_mul x))

lemma shift_shift (g h : F) (c : Conf) : shift h (shift g c) = shift (g * h) c :=
  Subtype.ext (funext fun x => congrArg c.1 (mul_assoc g h x).symm)

/-- The functions on good configurations that are given by a finite set of lamps, written as a
multiplicative group. -/
def patterns : Subgroup (Conf → Multiplicative (ZMod 2)) where
  carrier := {f | ∃ A : Finset F, ∀ c, f c = Multiplicative.ofAdd (∑ x ∈ A, c.1 x)}
  mul_mem' := by
    rintro f g ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨symmDiff A B, fun c => ?_⟩
    rw [Pi.mul_apply, hA, hB, sum_symmDiff, ofAdd_add]
  one_mem' := ⟨∅, fun c => congrArg (fun z : ZMod 2 => Multiplicative.ofAdd z)
    (Finset.sum_empty (f := c.1)).symm⟩
  inv_mem' := by
    rintro f ⟨A, hA⟩
    refine ⟨A, fun c => ?_⟩
    rw [Pi.inv_apply, hA, ← ofAdd_neg, CharTwo.neg_eq]

/-- The commutative group of all patterns. -/
abbrev Pattern : Type := patterns

instance : SMul F Pattern where
  smul g f := ⟨fun c => f.1 (shift g c), by
    obtain ⟨A, hA⟩ := f.2
    refine ⟨translate g A, fun c => ?_⟩
    have h : ∑ x ∈ translate g A, c.1 x = ∑ x ∈ A, (shift g c).1 x :=
      Finset.sum_map A (mulLeftEmbedding g) c.1
    rw [h]
    exact hA (shift g c)⟩

instance : MulDistribMulAction F Pattern where
  one_smul f := Subtype.ext (funext fun c => congrArg f.1 (shift_one c))
  mul_smul g h f := Subtype.ext (funext fun c => congrArg f.1 (shift_shift g h c).symm)
  smul_one _ := Subtype.ext (funext fun _ => rfl)
  smul_mul _ _ _ := Subtype.ext (funext fun _ => rfl)

/-- The action of the free group on patterns, as a homomorphism to the automorphisms. -/
abbrev act : F →* MulAut Pattern := MulDistribMulAction.toMulAut F Pattern

/-- The lamp at `1`. -/
def lamp : Pattern := ⟨fun c => Multiplicative.ofAdd (c.1 1), {1}, fun c =>
  congrArg (fun z : ZMod 2 => Multiplicative.ofAdd z) (Finset.sum_singleton c.1 1).symm⟩

lemma act_lamp_apply (h : F) (c : Conf) : (act h lamp).1 c = Multiplicative.ofAdd (c.1 h) := by
  have e : (act h lamp).1 c = Multiplicative.ofAdd (c.1 (h * 1)) := rfl
  rw [e, mul_one]

lemma prod_lamp (A : Finset F) (c : Conf) :
    (∏ h ∈ A, act h lamp).1 c = Multiplicative.ofAdd (∑ h ∈ A, c.1 h) := by
  induction A using Finset.induction_on with
  | empty =>
    have e : (1 : Pattern).1 c = Multiplicative.ofAdd (0 : ZMod 2) := rfl
    rw [Finset.prod_empty, Finset.sum_empty, e]
  | insert h A hA ih =>
    have e : (∏ k ∈ insert h A, act k lamp).1 c =
        (act h lamp).1 c * (∏ k ∈ A, act k lamp).1 c :=
      congrArg (fun n : Pattern => n.1 c) (Finset.prod_insert hA)
    rw [e, Finset.sum_insert hA, ofAdd_add, ih, act_lamp_apply]

lemma lamp_mul_lamp : lamp * lamp = 1 :=
  Subtype.ext (funext fun c =>
    congrArg (fun z : ZMod 2 => Multiplicative.ofAdd z) (CharTwo.add_self_eq_zero (c.1 1)))

lemma exists_prod_lamp (n : Pattern) : ∃ A : Finset F, ∏ h ∈ A, act h lamp = n := by
  obtain ⟨A, hA⟩ := n.2
  exact ⟨A, Subtype.ext (funext fun c => (prod_lamp A c).trans (hA c).symm)⟩

/-- All `i = (A, w)` in a level give the same pattern: the lamps in `A` and one lamp at the far
point `pt Y i`. -/
lemma relation {Y : Level} {i k : Idx} (hi : i ∈ Y) (hk : k ∈ Y) :
    act (pt Y i) lamp * ∏ h ∈ i.1, act h lamp = act (pt Y k) lamp * ∏ h ∈ k.1, act h lamp := by
  have e : ∀ (i : Idx) (c : Conf), (act (pt Y i) lamp * ∏ h ∈ i.1, act h lamp).1 c =
      Multiplicative.ofAdd (c.1 (1 * pt Y i) + val c.1 1 i.1) := by
    intro i c
    have h1 : val c.1 1 i.1 = ∑ h ∈ i.1, c.1 h :=
      Finset.sum_congr rfl fun x _ => by rw [one_mul]
    have h2 : (act (pt Y i) lamp * ∏ h ∈ i.1, act h lamp).1 c =
        (act (pt Y i) lamp).1 c * (∏ h ∈ i.1, act h lamp).1 c := rfl
    rw [h2, act_lamp_apply, prod_lamp, h1, one_mul, ofAdd_add]
  exact Subtype.ext (funext fun c => ((e i c).trans
    (congrArg (fun z : ZMod 2 => Multiplicative.ofAdd z) (c.2 Y 1 i hi k hk))).trans
      (e k c).symm)

end DeadEnds
