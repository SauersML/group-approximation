import GroupApproximation.Contracting.Sections
import GroupApproximation.Contracting.SpectralGap

/-!
# Contracting self-similar groups: a spectral gap, and no Haagerup property

Let `A` be a finite set.  The group `grp A` of `Tree.lean` and `Sections.lean` acts on words whose letters are the
pairs `(i, t)` with `i` in `Fin 5` and `t` in `A`.  It contains commuting copies of itself, one for every `t` in `A`:
the copy at `t` works behind the letter `(0, t)`.  Running a generator in all copies at once takes at most nine
generators (`short_run`).  So `SpectralGap.lean` applies as soon as `A` has at least `82 = 9 ^ 2 + 1` elements
(`selfCopies_grp`), and we get more than `Answer.lean` says:

* `spectral_gap_grp`: there is a `d > 0` such that in every unitary representation of `grp A` with coefficients
  tending to `0`, every vector `x` is moved by some generator by at least `d |x|`;
* `not_hasHaagerupProperty_grp`: `grp A` does not have the Haagerup property;
* `exists_contracting_with_gap`: all of this for one finitely generated contracting group, with an alphabet of
  `5 * 82 = 410` letters.
-/

set_option autoImplicit false

open Equiv Filter
open scoped InnerProductSpace Topology
open GroupApproximation GroupApproximation.Amenability
open GroupApproximation.Contracting (SelfCopies Short short_gen)

namespace ContractingGroup

universe v

variable {A : Type}

/-! ### The generators as elements of the group -/

/-- `rt`, with values in the group. -/
def rtG : (A → Alt5) →* grp A := rt.codRestrict (grp A) fun q => Subgroup.subset_closure (rt_mem q)

/-- `mark`, with values in the group. -/
def markG : (A → Alt5) →* grp A := mark.codRestrict (grp A) fun q => Subgroup.subset_closure (mark_mem q)

/-- All generators of the group, in one family. -/
def gen (A : Type) : (A → Alt5) ⊕ (A → Alt5) → grp A := Sum.elim rtG markG

theorem gen_mem : ∀ i, (gen A i : Perm (List (Fin 5 × A))) ∈ gens A
  | Sum.inl q => rt_mem q
  | Sum.inr q => mark_mem q

theorem closure_gen : Subgroup.closure (Set.range (gen A)) = ⊤ := by
  have h : Set.range (gen A) = ((↑) : grp A → Perm (List (Fin 5 × A))) ⁻¹' gens A := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact gen_mem i
    · rintro g (⟨q, hq⟩ | ⟨q, hq⟩)
      · exact ⟨Sum.inl q, Subtype.ext hq⟩
      · exact ⟨Sum.inr q, Subtype.ext hq⟩
  rw [h]
  exact Subgroup.closure_closure_coe_preimage (k := gens A)

/-! ### The group contains its copies -/

theorem comm_mem {g h : Perm (List (Fin 5 × A))} (hg : g ∈ grp A) (hh : h ∈ grp A) : comm g h ∈ grp A :=
  mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh)

theorem conj_mem (q : A → Alt5) {g : Perm (List (Fin 5 × A))} (hg : g ∈ grp A) : rt q * g * (rt q)⁻¹ ∈ grp A :=
  mul_mem (mul_mem (rtG q).2 hg) (inv_mem (rtG q).2)

theorem every_rt_mem (q : A → Alt5) : every (rt q) ∈ grp A := by
  obtain ⟨a, b, h⟩ := exists_comm q
  rw [← h, every_rt]
  exact comm_mem (conj_mem _ (markG a).2) (conj_mem _ (markG b).2)

theorem every_mark_mem (q : A → Alt5) : every (mark q) ∈ grp A := by
  obtain ⟨a, b, h⟩ := exists_comm q
  rw [← h, every_mark]
  exact comm_mem (markG a).2 (conj_mem _ (markG b).2)

theorem copy_mem [DecidableEq A] (t : A) {g : Perm (List (Fin 5 × A))} (hg : g ∈ grp A) : copy t g ∈ grp A := by
  have h : grp A ≤ (grp A).comap (copy t) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · show copy t (rt q) ∈ grp A
      obtain ⟨a, b, hab⟩ := exists_comm q
      rw [← hab, map_comm, copy_comm]
      exact comm_mem (every_rt_mem a) (conj_mem _ (every_rt_mem b))
    · show copy t (mark q) ∈ grp A
      obtain ⟨a, b, hab⟩ := exists_comm q
      rw [← hab, map_comm, copy_comm]
      exact comm_mem (every_mark_mem a) (conj_mem _ (every_mark_mem b))
  exact h hg

/-- The work of `k t` behind the letter `(0, t)`, for all `t` at once. -/
def runFun : (A → grp A) →* Perm (List (Fin 5 × A)) :=
  spread.comp (MonoidHom.mk'
    (fun (k : A → grp A) (x : Fin 5 × A) => if x.1 = 0 then (k x.2 : Perm (List (Fin 5 × A))) else 1) (by
      intro k l
      funext x
      show (if x.1 = 0 then (k x.2 : Perm (List (Fin 5 × A))) * (l x.2 : Perm (List (Fin 5 × A))) else 1)
        = (if x.1 = 0 then (k x.2 : Perm (List (Fin 5 × A))) else 1)
          * (if x.1 = 0 then (l x.2 : Perm (List (Fin 5 × A))) else 1)
      by_cases h : x.1 = 0
      · rw [if_pos h, if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, if_neg h, mul_one]))

theorem runFun_const (g : grp A) : runFun (fun _ => g) = every (g : Perm (List (Fin 5 × A))) := rfl

theorem runFun_single [DecidableEq A] (t : A) (g : grp A) :
    runFun (Pi.mulSingle (M := fun _ : A => grp A) t g) = copy t (g : Perm (List (Fin 5 × A))) := by
  refine congrArg (⇑spread) (funext ?_)
  rintro ⟨i, s⟩
  show (if i = 0 then ((Pi.mulSingle (M := fun _ : A => grp A) t g s : grp A) : Perm (List (Fin 5 × A))) else 1)
    = Pi.mulSingle (M := fun _ : Fin 5 × A => Perm (List (Fin 5 × A))) (0, t) (g : Perm (List (Fin 5 × A))) (i, s)
  by_cases hi : i = 0
  · subst hi
    by_cases hs : s = t
    · subst hs
      rw [if_pos rfl, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [if_pos rfl, Pi.mulSingle_eq_of_ne hs, Pi.mulSingle_eq_of_ne fun h' => hs (Prod.mk.inj h').2]
      rfl
  · rw [if_neg hi, Pi.mulSingle_eq_of_ne fun h' => hi (Prod.mk.inj h').1]

theorem runFun_mem [Finite A] [DecidableEq A] (k : A → grp A) : runFun k ∈ grp A := by
  have h : k ∈ (grp A).comap runFun := by
    refine Subgroup.pi_mem_of_mulSingle_mem k fun t => ?_
    show runFun (Pi.mulSingle (M := fun _ : A => grp A) t (k t)) ∈ grp A
    rw [runFun_single]
    exact copy_mem t (k t).2
  exact h

/-- The group acts on all places at once. -/
def run [Finite A] [DecidableEq A] : (A → grp A) →* grp A := runFun.codRestrict (grp A) runFun_mem

/-! ### Nine generators do the work of one generator at all places -/

/-- Nine generators in a row. -/
def nine (r s a b : A → Alt5) : grp A :=
  rtG r * markG a * rtG (r⁻¹ * s) * markG b * rtG (s⁻¹ * r) * markG a⁻¹ * rtG (r⁻¹ * s) * markG b⁻¹ * rtG s⁻¹

theorem short_nine (r s a b : A → Alt5) : Short (gen A) 9 (nine r s a b) := by
  have h1 : ∀ q : A → Alt5, Short (gen A) 1 (rtG q) := fun q => short_gen (s := gen A) (Sum.inl q)
  have h2 : ∀ q : A → Alt5, Short (gen A) 1 (markG q) := fun q => short_gen (s := gen A) (Sum.inr q)
  exact ((((((((h1 _).mul (h2 _)).mul (h1 _)).mul (h2 _)).mul (h1 _)).mul (h2 _)).mul (h1 _)).mul (h2 _)).mul (h1 _)

/-- They are a commutator of two conjugates of marked copies. -/
theorem nine_eq (r s a b : A → Alt5) : (nine r s a b : Perm (List (Fin 5 × A)))
    = comm (rt r * mark a * (rt r)⁻¹) (rt s * mark b * (rt s)⁻¹) := by
  show rt r * mark a * rt (r⁻¹ * s) * mark b * rt (s⁻¹ * r) * mark a⁻¹ * rt (r⁻¹ * s) * mark b⁻¹ * rt s⁻¹ = _
  simp only [comm, map_mul, map_inv]
  group

theorem short_run [Finite A] [DecidableEq A] : ∀ i, Short (gen A) 9 (run fun _ => gen A i)
  | Sum.inl q => by
    obtain ⟨a, b, h⟩ := exists_comm q
    have h1 : (run fun _ => gen A (Sum.inl q)) = nine (fun _ => turnTwo) (fun _ => turnThree) a b := by
      refine Subtype.ext ?_
      rw [nine_eq]
      show every (rt q) = _
      rw [← h, every_rt]
    rw [h1]
    exact short_nine _ _ _ _
  | Sum.inr q => by
    obtain ⟨a, b, h⟩ := exists_comm q
    have h1 : (run fun _ => gen A (Sum.inr q)) = nine 1 (fun _ => turn) a b := by
      refine Subtype.ext ?_
      rw [nine_eq]
      show every (mark q) = _
      rw [← h, every_mark, map_one, inv_one, one_mul, mul_one]
    rw [h1]
    exact short_nine _ _ _ _

/-! ### The theorem -/

/-- **The group contains enough commuting copies of itself.** -/
theorem selfCopies_grp [Fintype A] [DecidableEq A] (hA : 82 ≤ Fintype.card A) : SelfCopies (gen A) run 9 where
  not_comm := by
    haveI : Nonempty A := Fintype.card_pos_iff.1 (lt_of_lt_of_le (by norm_num) hA)
    obtain ⟨t⟩ := ‹Nonempty A›
    obtain ⟨a, b, hab⟩ := exists_comm fun _ : A => turnTwo
    refine ⟨rtG a, rtG b, fun h => ?_⟩
    have h1 : rt a * rt b = rt b * rt a := congrArg Subtype.val h
    have h2 : rt (fun _ : A => turnTwo) = 1 := by
      rw [← hab, map_comm, comm, h1]
      group
    have h3 : ((turnTwo : Perm (Fin 5)) 1, t) :: ([] : List (Fin 5 × A)) = (1, t) :: [] :=
      congrArg (fun g : Perm (List (Fin 5 × A)) => g [(1, t)]) h2
    have h4 : (turnTwo : Perm (Fin 5)) 1 = 1 := congrArg Prod.fst (List.cons.inj h3).1
    exact absurd h4 (by decide +kernel)
  isOfFinOrder
    | Sum.inl q => rtG.isOfFinOrder (isOfFinOrder_of_finite q)
    | Sum.inr q => markG.isOfFinOrder (isOfFinOrder_of_finite q)
  generate := closure_gen
  injective := by
    intro t g h hgh
    have h1 : copy t (g : Perm (List (Fin 5 × A))) = copy t (h : Perm (List (Fin 5 × A))) := by
      rw [← runFun_single, ← runFun_single]
      exact congrArg Subtype.val hgh
    have h2 : ∀ (k : Perm (List (Fin 5 × A))) (w : List (Fin 5 × A)), copy t k ((0, t) :: w) = (0, t) :: k w := by
      intro k w
      rw [copy_apply, spread_cons, Pi.mulSingle_eq_same]
    refine Subtype.ext (Equiv.ext fun w => ?_)
    have h3 := h2 g w
    rw [h1, h2] at h3
    exact (List.cons.inj h3).2.symm
  short := short_run
  one_le := by norm_num
  many := lt_of_lt_of_le (by norm_num) hA

/-- **A spectral gap.**  In every unitary representation of the group with coefficients tending to `0`, every vector
`x` is moved by some generator by at least `d |x|`, and `d` does not depend on the representation. -/
theorem spectral_gap_grp [Fintype A] [DecidableEq A] (hA : 82 ≤ Fintype.card A) :
    ∃ d : ℝ, 0 < d ∧ ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : grp A →* (H ≃ₗᵢ[ℂ] H)),
      (∀ x y, Tendsto (fun g => ⟪π g x, y⟫_ℂ) cofinite (𝓝 0)) →
        ∀ x, ∃ g : grp A, (g : Perm (List (Fin 5 × A))) ∈ gens A ∧ d * ‖x‖ ≤ ‖π g x - x‖ := by
  haveI := Fintype.ofFinite ((A → Alt5) ⊕ (A → Alt5))
  obtain ⟨d, hd, h⟩ := (selfCopies_grp hA).spectral_gap
  refine ⟨d, hd, ?_⟩
  intro H _ _ π hπ x
  obtain ⟨i, hi⟩ := h H π hπ x
  exact ⟨gen A i, gen_mem i, hi⟩

/-- **No proper action by affine isometries on a Hilbert space.** -/
theorem not_hasHaagerupProperty_grp [Fintype A] [DecidableEq A] (hA : 82 ≤ Fintype.card A) :
    ¬ Haagerup.HasHaagerupProperty.{0, v} (grp A) := by
  haveI := Fintype.ofFinite ((A → Alt5) ⊕ (A → Alt5))
  exact (selfCopies_grp hA).not_hasHaagerupProperty

/-- The group is not amenable, already for 82 places. -/
theorem not_isAmenable_grp_of_le [Fintype A] [DecidableEq A] (hA : 82 ≤ Fintype.card A) : ¬ IsAmenable (grp A) := by
  haveI := Fintype.ofFinite ((A → Alt5) ⊕ (A → Alt5))
  exact (selfCopies_grp hA).not_isAmenable

/-- **A contracting group with a spectral gap.**  There is a group of automorphisms of the rooted tree of words over a
finite alphabet, generated by a finite set `S`, which is contracting in both senses, is not amenable, does not have the
Haagerup property, and has a spectral gap in all unitary representations with coefficients tending to `0`. -/
theorem exists_contracting_with_gap : ∃ (X : Type) (_ : Finite X) (S : Set (Perm (List X))), S.Finite ∧
    IsContracting (Subgroup.closure S) ∧ IsLengthContracting S ∧ ¬ IsAmenable (Subgroup.closure S) ∧
    ¬ Haagerup.HasHaagerupProperty.{0, v} (Subgroup.closure S) ∧
    ∃ d : ℝ, 0 < d ∧ ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (π : Subgroup.closure S →* (H ≃ₗᵢ[ℂ] H)), (∀ x y, Tendsto (fun g => ⟪π g x, y⟫_ℂ) cofinite (𝓝 0)) →
        ∀ x, ∃ g : Subgroup.closure S, (g : Perm (List X)) ∈ S ∧ d * ‖x‖ ≤ ‖π g x - x‖ := by
  have h : 82 ≤ Fintype.card (Fin 82) := le_of_eq (Fintype.card_fin 82).symm
  exact ⟨Fin 5 × Fin 82, inferInstance, gens (Fin 82), finite_gens, isContracting_grp, isLengthContracting_gens,
    not_isAmenable_grp_of_le h, not_hasHaagerupProperty_grp h, spectral_gap_grp h⟩

end ContractingGroup
