import GroupApproximation.FiniteShadows.Marking
import GroupApproximation.Higman.BridgeWordProblem
import GroupApproximation.Higman.OmegaSharedProof

/-!
# The group `S` lies in a finitely presented group

Let `T` be a set of natural numbers that a program can list.  Then a program can also list the
relators of

    S = ⟨ a, b, c | c commutes with bᵗ a b⁻ᵗ for all t in T ⟩,

and by Higman's embedding theorem `S` lies in a finitely presented group (`exists_overgroup`).
Higman's theorem is proved in this repository: `Higman.OmegaSharedProof.reBenign` and
`Higman.fpOvergroup_of_fgRecursive`.  `reBenign` is proved there without assumptions; the older
comment in `Higman/EmbeddingTheorem.lean` that it is missing is out of date.

The relators are first written with letters `0, 1, 2` among countably many letters, because the
tools for word problems are stated there.
-/

namespace GroupApproximation
namespace FiniteShadows

open Higman

/-! ## The relators as words -/

/-- The word `1 1 ⋯ 1` with `t` letters. -/
def powerWord (t : ℕ) : List (ℕ × Bool) := (List.range t).map fun _ ↦ (1, true)

/-- The word for `bᵗ a b⁻ᵗ`. -/
def turnWord (t : ℕ) : List (ℕ × Bool) := powerWord t ++ ([(0, true)] ++ invRaw (powerWord t))

/-- The word for `c x c⁻¹ x⁻¹`, where `x = bᵗ a b⁻ᵗ`. -/
def relWord (t : ℕ) : List (ℕ × Bool) :=
  [(2, true)] ++ (turnWord t ++ ([(2, false)] ++ invRaw (turnWord t)))

theorem primrec_powerWord : Primrec powerWord :=
  Primrec.list_map Primrec.list_range (Primrec₂.const (1, true))

theorem primrec_turnWord : Primrec turnWord :=
  Primrec.list_append.comp primrec_powerWord
    (Primrec.list_append.comp (Primrec.const [(0, true)])
      (primrec_invRaw.comp primrec_powerWord))

theorem primrec_relWord : Primrec relWord :=
  Primrec.list_append.comp (Primrec.const [(2, true)])
    (Primrec.list_append.comp primrec_turnWord
      (Primrec.list_append.comp (Primrec.const [(2, false)])
        (primrec_invRaw.comp primrec_turnWord)))

theorem evalRaw_powerWord {G : Type} [Group G] (x : ℕ → G) (t : ℕ) :
    evalRaw x (powerWord t) = x 1 ^ t := by
  induction t with
  | zero => rw [pow_zero]; rfl
  | succ t ih =>
    have h : powerWord (t + 1) = powerWord t ++ [(1, true)] := by
      rw [powerWord, List.range_succ, List.map_append]
      rfl
    rw [h, evalRaw_append, ih, pow_succ]
    refine congrArg (x 1 ^ t * ·) ?_
    change x 1 * 1 = x 1
    rw [mul_one]

theorem evalRaw_turnWord {G : Type} [Group G] (x : ℕ → G) (t : ℕ) :
    evalRaw x (turnWord t) = turn (x 0) (x 1) t := by
  have h : evalRaw x [(0, true)] = x 0 := by
    change x 0 * 1 = x 0
    rw [mul_one]
  rw [turnWord, evalRaw_append, evalRaw_append, evalRaw_invRaw, evalRaw_powerWord, h, turn,
    mul_assoc]

theorem freeEval_relWord (t : ℕ) :
    freeEval (relWord t) = FreeGroup.of 2 * turn (FreeGroup.of 0) (FreeGroup.of 1) t *
      (FreeGroup.of 2)⁻¹ * (turn (FreeGroup.of 0) (FreeGroup.of 1) t)⁻¹ := by
  have h : evalRaw FreeGroup.of [(2, true)] = FreeGroup.of 2 := by
    change FreeGroup.of 2 * 1 = FreeGroup.of 2
    rw [mul_one]
  have h' : evalRaw FreeGroup.of [(2, false)] = (FreeGroup.of 2)⁻¹ := by
    change (FreeGroup.of 2)⁻¹ * 1 = (FreeGroup.of 2)⁻¹
    rw [mul_one]
  rw [freeEval, relWord, evalRaw_append, evalRaw_append, evalRaw_append, evalRaw_invRaw,
    evalRaw_turnWord, h, h', mul_assoc, mul_assoc]

/-- The relators with letters among countably many. -/
def wideRels (T : Set ℕ) : Set (FreeGroup ℕ) := {x | ∃ t ∈ T, x = freeEval (relWord t)}

/-! ## A program lists the relators -/

theorem freeEval_append_invRaw (v w : List (ℕ × Bool)) :
    freeEval (v ++ invRaw w) = 1 ↔ freeEval v = freeEval w := by
  unfold freeEval
  rw [evalRaw_append, evalRaw_invRaw, mul_inv_eq_one]

theorem freeEval_append (v w : List (ℕ × Bool)) :
    freeEval (v ++ w) = 1 ↔ freeEval v = (freeEval w)⁻¹ := by
  unfold freeEval
  rw [evalRaw_append, mul_eq_one_iff_eq_inv]

/-- If a program lists `T`, then a program lists the words whose value is a relator or the inverse
of a relator. -/
theorem search_wideRels {T : Set ℕ} (hT : REPred fun t ↦ t ∈ T) :
    ∃ f : List (ℕ × Bool) → ℕ → Bool, Primrec₂ f ∧
      ∀ v, freeEval v ∈ symmetrize (wideRels T) ↔ ∃ n, f v n = true := by
  obtain ⟨F, hF, hFT⟩ := exists_primrec_of_rePred hT
  let g : List (ℕ × Bool) → ℕ × ℕ × List ℕ → Bool := fun v c ↦
    F c.1 c.2.1 &&
      (decide (Computability.applySteps (v ++ invRaw (relWord c.1)) c.2.2 = some []) ||
        decide (Computability.applySteps (v ++ relWord c.1) c.2.2 = some []))
  have hg : Primrec₂ g := by
    have h1 : Primrec fun p : List (ℕ × Bool) × (ℕ × ℕ × List ℕ) ↦ p.2.1 :=
      Primrec.fst.comp Primrec.snd
    have h2 : Primrec fun p : List (ℕ × Bool) × (ℕ × ℕ × List ℕ) ↦ p.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have h3 : Primrec fun p : List (ℕ × Bool) × (ℕ × ℕ × List ℕ) ↦ p.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    refine Primrec.and.comp (hF.comp h1 h2) (Primrec.or.comp ?_ ?_)
    · exact (Primrec.eq.comp (Computability.primrec_applySteps.comp
        (Primrec.list_append.comp Primrec.fst
          (primrec_invRaw.comp (primrec_relWord.comp h1))) h3)
        (Primrec.const (some []))).decide
    · exact (Primrec.eq.comp (Computability.primrec_applySteps.comp
        (Primrec.list_append.comp Primrec.fst (primrec_relWord.comp h1)) h3)
        (Primrec.const (some []))).decide
  obtain ⟨f, hf, hfg⟩ := search_reindex g hg
  refine ⟨f, hf, fun v ↦ Iff.trans ?_ (hfg v)⟩
  constructor
  · rintro (⟨t, ht, h⟩ | ⟨y, ⟨t, ht, rfl⟩, h⟩)
    · obtain ⟨n, hn⟩ := (hFT t).mp ht
      obtain ⟨l, hl⟩ := (freeEval_eq_one_iff _).mp ((freeEval_append_invRaw v (relWord t)).mpr h)
      exact ⟨(t, n, l), by simp [g, hn, hl]⟩
    · obtain ⟨n, hn⟩ := (hFT t).mp ht
      obtain ⟨l, hl⟩ := (freeEval_eq_one_iff _).mp ((freeEval_append v (relWord t)).mpr h.symm)
      exact ⟨(t, n, l), by simp [g, hn, hl]⟩
  · rintro ⟨⟨t, n, l⟩, hc⟩
    obtain ⟨hn, hl⟩ := (Bool.and_eq_true_iff).mp hc
    have ht : t ∈ T := (hFT t).mpr ⟨n, hn⟩
    rcases (Bool.or_eq_true_iff).mp hl with hl | hl
    · exact Or.inl ⟨t, ht, (freeEval_append_invRaw v (relWord t)).mp
        ((freeEval_eq_one_iff _).mpr ⟨l, of_decide_eq_true hl⟩)⟩
    · exact Or.inr ⟨freeEval (relWord t), ⟨t, ht, rfl⟩, ((freeEval_append v (relWord t)).mp
        ((freeEval_eq_one_iff _).mpr ⟨l, of_decide_eq_true hl⟩)).symm⟩

/-! ## Three letters and countably many -/

/-- The three letters among countably many. -/
def widen : FreeGroup (Fin 3) →* FreeGroup ℕ := FreeGroup.lift fun k ↦ FreeGroup.of (k : ℕ)

/-- Countably many letters read modulo three. -/
def narrow : FreeGroup ℕ →* FreeGroup (Fin 3) :=
  FreeGroup.lift fun k ↦ FreeGroup.of ⟨k % 3, Nat.mod_lt k (by decide)⟩

theorem narrow_widen (x : FreeGroup (Fin 3)) : narrow (widen x) = x := by
  have h : narrow.comp widen = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun k ↦ ?_
    rw [MonoidHom.comp_apply, widen, FreeGroup.lift_apply_of, narrow, FreeGroup.lift_apply_of]
    exact congrArg FreeGroup.of (Fin.ext (Nat.mod_eq_of_lt k.2))
  exact DFunLike.congr_fun h x

theorem widen_relator (t : ℕ) :
    widen (FreeGroup.of 2 * turn (FreeGroup.of 0) (FreeGroup.of 1) t * (FreeGroup.of 2)⁻¹ *
      (turn (FreeGroup.of 0) (FreeGroup.of 1) t)⁻¹) = freeEval (relWord t) := by
  have h0 : widen (FreeGroup.of 0) = FreeGroup.of 0 := FreeGroup.lift_apply_of
  have h1 : widen (FreeGroup.of 1) = FreeGroup.of 1 := FreeGroup.lift_apply_of
  have h2 : widen (FreeGroup.of 2) = FreeGroup.of 2 := FreeGroup.lift_apply_of
  rw [freeEval_relWord, map_mul, map_mul, map_mul, map_inv, map_inv, map_turn, h0, h1, h2]

theorem widen_rawToFree (v : List (ℕ × Bool)) :
    widen (rawToFree 2 v) = freeEval (relabel (fun k ↦ k % 3) v) := by
  rw [freeEval, evalRaw_relabel]
  exact BridgeWP.lift_rawToFree 2 (fun k : Fin 3 ↦ FreeGroup.of (k : ℕ)) v

/-- A word in three letters is trivial in `S` exactly if it is a consequence of the relators among
countably many letters. -/
theorem widen_mem_iff (T : Set ℕ) (x : FreeGroup (Fin 3)) :
    widen x ∈ Subgroup.normalClosure (wideRels T) ↔ x ∈ Subgroup.normalClosure (rels T) := by
  constructor
  · intro h
    have hle : Subgroup.normalClosure (wideRels T) ≤
        (Subgroup.normalClosure (rels T)).comap narrow := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨t, ht, rfl⟩
      change narrow (freeEval (relWord t)) ∈ Subgroup.normalClosure (rels T)
      rw [← widen_relator, narrow_widen]
      exact Subgroup.subset_normalClosure ⟨t, ht, rfl⟩
    have h' : narrow (widen x) ∈ Subgroup.normalClosure (rels T) := hle h
    rwa [narrow_widen] at h'
  · intro h
    have hle : Subgroup.normalClosure (rels T) ≤
        (Subgroup.normalClosure (wideRels T)).comap widen := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨t, ht, rfl⟩
      change widen _ ∈ Subgroup.normalClosure (wideRels T)
      rw [widen_relator]
      exact Subgroup.subset_normalClosure ⟨t, ht, rfl⟩
    exact hle h

/-! ## Higman's theorem -/

/-- If a program lists `T`, then a program lists the words in `a, b, c` that are trivial
in `S`. -/
theorem secret_recursive {T : Set ℕ} (hT : REPred fun t ↦ t ∈ T) :
    Nonempty (FGRecursive (Secret T)) := by
  obtain ⟨f, hf, hfT⟩ := search_wideRels hT
  have h1 := rePred_wordProblem_of_relators f _ (wideRels T)
    (evalRaw_presentedGroup_eq_one_iff (wideRels T)) hf hfT
  have h2 : Computable (relabel fun k ↦ k % 3) :=
    (primrec_relabel (Primrec.nat_mod.comp Primrec.id (Primrec.const 3))).to_comp
  refine ⟨⟨2, PresentedGroup.mk (rels T), PresentedGroup.mk_surjective _,
    (BridgeWP.rePred_comp h1 h2).of_eq fun v ↦ ?_⟩⟩
  rw [evalRaw_presentedGroup_eq_one_iff, ← widen_rawToFree, widen_mem_iff]
  exact PresentedGroup.mk_eq_one_iff.symm

/-- **If a program lists `T`, then `S` lies in a finitely presented group.** -/
theorem exists_overgroup {T : Set ℕ} (hT : REPred fun t ↦ t ∈ T) :
    ∃ (W : Type) (_ : Group W) (_ : Group.IsFinitelyPresented W) (i : Secret T →* W),
      Function.Injective i := by
  obtain ⟨p⟩ := secret_recursive hT
  obtain ⟨u⟩ := fpOvergroup_of_fgRecursive OmegaSharedProof.reBenign p
  exact ⟨u.K, u.group, u.fp, u.emb, u.emb_injective⟩

end FiniteShadows
end GroupApproximation
