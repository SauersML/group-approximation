import GroupApproximation.Computability.MFRadicalComputer

/-!
# Theorem D: the MF radical contains an undecidable computer

MF invisibility is not a synonym for "small central noise".  There is one fixed
finitely presented group `U` and a computable family of words `p ↦ r_p`, all of
them in the MF radical of `U`, for which deciding `r_p = 1` is undecidable.

So the word problem stays undecidable even when restricted to a promised
computable family lying entirely inside what MF approximation erases: the
invisible part can carry nonabelian derived structure and an undecidable
equality problem at the same time.

## Correction, 2026-12-16

Until this day the statement below spoke of a function `w : ℕ × ℕ → G` into the
group and did not say that it is computable; only the comment said so.  Without
that the last part says nothing: once some element of the radical is not `1`, a
function that takes the values `1` and this element along a set that is not
computable will do.  Now `w p` is a word in a finite list of generators, and
`Computable w` is part of the statement.  The mathematics is the same as before:
the computability was proved already (`MFRadicalComputer.computable_controlRawWord`).
-/

namespace GroupApproximation
namespace Manuscript
namespace MFRadicals

open AdianRabinWordProblem Computability MFRadicalComputer
open LiteralNonMFEndpoint LiteralNonMFLinearWitness LiteralNonMFPresentation
open scoped commutatorElement Monoid.Coprod

/-- Other names for the letters of a word. -/
theorem lift_mk_map_letters {α β H : Type*} [Group H] (x : β → H) (f : α → β)
    (L : List (α × Bool)) :
    FreeGroup.lift x (FreeGroup.mk (L.map fun q => (f q.1, q.2))) =
      FreeGroup.lift (fun a => x (f a)) (FreeGroup.mk L) := by
  simp [FreeGroup.lift_mk, Function.comp_def]

/-- A homomorphism takes the value of a word to the value of the same word. -/
theorem map_lift_mk {α H K : Type*} [Group H] [Group K] (φ : H →* K) (y : α → H)
    (L : List (α × Bool)) :
    φ (FreeGroup.lift y (FreeGroup.mk L)) =
      FreeGroup.lift (fun a => φ (y a)) (FreeGroup.mk L) := by
  have h : φ.comp (FreeGroup.lift y) = FreeGroup.lift fun a => φ (y a) := by
    ext a
    simp
  exact DFunLike.congr_fun h _

/-- The inverse of a word is primitive recursive. -/
theorem primrec_invRev_fin (n : ℕ) :
    Primrec fun L : List (Fin n × Bool) => FreeGroup.invRev L :=
  (Primrec.list_reverse.comp (Primrec.list_map Primrec.id
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂)).of_eq fun _ => rfl

/-- **The radical family, as words.**  The fixed group of `MFRadicalComputer` has a
finite list `x` of generators and a computable map `w` from configurations to words
in them, such that the word `w p` has the value `MFRadicalComputer.word p`. -/
theorem exists_computable_words :
    ∃ (n : ℕ) (x : Fin n → MFRadicalComputer.Carrier)
      (w : ℕ × ℕ → List (Fin n × Bool)),
      Subgroup.closure (Set.range x) = ⊤ ∧ Computable w ∧
        ∀ p, FreeGroup.lift x (FreeGroup.mk (w p)) = MFRadicalComputer.word p := by
  classical
  have hfp : Group.IsFinitelyPresented MarkedGroup := inferInstance
  obtain ⟨a, φ, hφ, -⟩ := hfp.out
  have hlift : (FreeGroup.lift fun i => φ (FreeGroup.of i)) = φ := by
    ext i
    simp
  obtain ⟨m, hm⟩ := hφ mark
  set c := finalGroupCode controlMachine controlMachine_size_ne_zero with hc
  let k := PresentationCodes.genCount c
  -- the generators of the first factor, then those of the second
  let x : Fin (a + k) → MFRadicalComputer.Carrier :=
    Fin.append (fun i => Monoid.Coprod.inl (φ (FreeGroup.of i)))
      (fun i => Monoid.Coprod.inr (PresentedGroup.of i : ControlGroup))
  have hxl : ∀ i : Fin a, x (Fin.castAdd k i) = Monoid.Coprod.inl (φ (FreeGroup.of i)) :=
    fun i => Fin.append_left _ _ i
  have hxr : ∀ i : Fin k,
      x (Fin.natAdd a i) = Monoid.Coprod.inr (PresentedGroup.of i : ControlGroup) :=
    fun i => Fin.append_right _ _ i
  -- the word of the mark, and the words of the controller
  let M : List (Fin (a + k) × Bool) := m.toWord.map fun q => (Fin.castAdd k q.1, q.2)
  let L : ℕ × ℕ → List (Fin (a + k) × Bool) := fun p =>
    (controlRawWord p).map fun q =>
      (Fin.natAdd a (PresentationCodes.letterOf c q.1), q.2)
  have hM : FreeGroup.lift x (FreeGroup.mk M) =
      (Monoid.Coprod.inl mark : MFRadicalComputer.Carrier) := by
    have h1 : FreeGroup.lift x (FreeGroup.mk M) =
        FreeGroup.lift (fun i => x (Fin.castAdd k i)) (FreeGroup.mk m.toWord) :=
      lift_mk_map_letters x (Fin.castAdd k) m.toWord
    have h2 := map_lift_mk (Monoid.Coprod.inl : MarkedGroup →* MFRadicalComputer.Carrier)
      (fun i => φ (FreeGroup.of i)) m.toWord
    rw [hlift, FreeGroup.mk_toWord, hm] at h2
    rw [h1, h2]
    simp only [hxl, FreeGroup.mk_toWord]
  have hof : (FreeGroup.lift fun i => (PresentedGroup.of i : ControlGroup)) =
      PresentedGroup.mk (relatorSet c) := by
    ext i
    exact (by simp : (FreeGroup.lift fun i => (PresentedGroup.of i : ControlGroup))
      (FreeGroup.of i) = PresentedGroup.of i)
  have hL : ∀ p, FreeGroup.lift x (FreeGroup.mk (L p)) =
      (Monoid.Coprod.inr (controlElement p) : MFRadicalComputer.Carrier) := by
    intro p
    have h1 : FreeGroup.lift x (FreeGroup.mk (L p)) =
        FreeGroup.lift (fun i => x (Fin.natAdd a i))
          (PresentationCodes.wordOf c (controlRawWord p)) := by
      have h := lift_mk_map_letters x
        (fun i : ℕ => Fin.natAdd a (PresentationCodes.letterOf c i)) (controlRawWord p)
      have h' := lift_mk_map_letters (fun i => x (Fin.natAdd a i))
        (PresentationCodes.letterOf c) (controlRawWord p)
      exact h.trans h'.symm
    have h2 : (Monoid.Coprod.inr (controlElement p) : MFRadicalComputer.Carrier) =
        FreeGroup.lift
          (fun i => (Monoid.Coprod.inr (PresentedGroup.of i : ControlGroup) :
            MFRadicalComputer.Carrier))
          (PresentationCodes.wordOf c (controlRawWord p)) := by
      have h := map_lift_mk
        (Monoid.Coprod.inr : ControlGroup →* MFRadicalComputer.Carrier)
        (fun i => (PresentedGroup.of i : ControlGroup))
        ((controlRawWord p).map fun q => (PresentationCodes.letterOf c q.1, q.2))
      rw [hof] at h
      exact h
    have h3 : (fun i => x (Fin.natAdd a i)) =
        fun i => Monoid.Coprod.inr (PresentedGroup.of i : ControlGroup) := funext hxr
    exact h1.trans ((congrArg (fun f : Fin k → MFRadicalComputer.Carrier =>
      FreeGroup.lift f (PresentationCodes.wordOf c (controlRawWord p))) h3).trans h2.symm)
  have hgen : Subgroup.closure (Set.range x) = ⊤ := by
    have hl : (Monoid.Coprod.inl : MarkedGroup →* MFRadicalComputer.Carrier).range ≤
        Subgroup.closure (Set.range x) := by
      rintro _ ⟨g, rfl⟩
      obtain ⟨v, rfl⟩ := hφ g
      have h : Subgroup.closure (Set.range (FreeGroup.of : Fin a → FreeGroup (Fin a))) ≤
          (Subgroup.closure (Set.range x)).comap
            ((Monoid.Coprod.inl : MarkedGroup →* MFRadicalComputer.Carrier).comp φ) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact Subgroup.subset_closure ⟨Fin.castAdd k i, hxl i⟩
      rw [FreeGroup.closure_range_of] at h
      exact h (Subgroup.mem_top v)
    have hr : (Monoid.Coprod.inr : ControlGroup →* MFRadicalComputer.Carrier).range ≤
        Subgroup.closure (Set.range x) := by
      rintro _ ⟨g, rfl⟩
      have h : Subgroup.closure
            (Set.range (PresentedGroup.of : Fin k → PresentedGroup (relatorSet c))) ≤
          (Subgroup.closure (Set.range x)).comap
            (Monoid.Coprod.inr : ControlGroup →* MFRadicalComputer.Carrier) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact Subgroup.subset_closure ⟨Fin.natAdd a i, hxr i⟩
      rw [PresentedGroup.closure_range_of] at h
      exact h (Subgroup.mem_top g)
    rw [eq_top_iff, ← Monoid.Coprod.range_inl_sup_range_inr]
    exact sup_le hl hr
  have hletter : Primrec fun i : ℕ => Fin.natAdd a (PresentationCodes.letterOf c i) :=
    Primrec.fin_val_iff.mp (Primrec.nat_add.comp (Primrec.const a)
      (Primrec.nat_mod.comp Primrec.id (Primrec.const (PresentationCodes.genCount c))))
  have hword : Primrec fun u : List (ℕ × Bool) =>
      u.map fun q => (Fin.natAdd a (PresentationCodes.letterOf c q.1), q.2) :=
    Primrec.list_map Primrec.id
      (Primrec.pair (hletter.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  have hLc : Computable L := hword.to_comp.comp computable_controlRawWord
  refine ⟨a + k, x,
    fun p => M ++ L p ++ FreeGroup.invRev M ++ FreeGroup.invRev (L p), hgen, ?_, ?_⟩
  · exact Computable.list_append.comp
      (Computable.list_append.comp
        (Computable.list_append.comp (Computable.const M) hLc)
        (Computable.const (FreeGroup.invRev M)))
      ((primrec_invRev_fin (a + k)).to_comp.comp hLc)
  · intro p
    have h : FreeGroup.lift x
        (FreeGroup.mk (M ++ L p ++ FreeGroup.invRev M ++ FreeGroup.invRev (L p))) =
        ⁅(Monoid.Coprod.inl mark : MFRadicalComputer.Carrier),
          (Monoid.Coprod.inr (controlElement p) : MFRadicalComputer.Carrier)⁆ := by
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
        ← FreeGroup.inv_mk, map_mul, map_mul, map_mul, map_inv, map_inv, hM, hL,
        commutatorElement_def]
    exact h

/-- **Theorem D.**  There is *one* finitely presented non-MF group `G`, with a finite
list `x` of generators and a **computable** family `w` of words in them, such that every
word of the family is invisible to MF approximation, and no algorithm decides for which
`p` the word `w p` is trivial in `G`.

Stated as the paper displays it -- an existential over the group and the family
-- rather than as the concrete package of `Computability/MFRadicalComputer`,
which additionally names the controller and its halting problem. -/
theorem manuscriptTheoremD :
    ∃ (G : Type) (_ : Group G) (n : ℕ) (x : Fin n → G)
      (w : ℕ × ℕ → List (Fin n × Bool)),
      Group.IsFinitelyPresented G ∧ ¬ IsOperatorMF G ∧
        Subgroup.closure (Set.range x) = ⊤ ∧ Computable w ∧
        (∀ p, NormMFInvisible (FreeGroup.lift x (FreeGroup.mk (w p)))) ∧
        ¬ ComputablePred fun p : ℕ × ℕ => FreeGroup.lift x (FreeGroup.mk (w p)) = 1 := by
  obtain ⟨hfp, hnot, _hraw, hinv, _hderived, _hspec, hcomp⟩ :=
    MFRadicalComputer.closed_package
  obtain ⟨n, x, w, hx, hw, hval⟩ := exists_computable_words
  exact ⟨MFRadicalComputer.Carrier, inferInstance, n, x, w, hfp, hnot, hx, hw,
    fun p => by rw [hval p]; exact hinv p,
    fun h => hcomp (h.of_eq fun p => by rw [hval p])⟩

end MFRadicals
end Manuscript
end GroupApproximation
