import GroupApproximation.StrictCat.CupOfEquivalence
import GroupApproximation.StrictCat.Nerve

/-!
# A strict cup product can be recognized on a cover of the nerve

Let `p : E ⟶ EM (ℤ/2 × ℤ/2) 3` be a trivial fibration of categories without identities and
`q : E ⟶ EM (ℤ/2) 6` a functor. To see that `q` represents the cup product of the two classes of
degree 3, it is enough to see this on a semi-simplicial set `K` with a map `a` to the nerve of `E`
such that `a`, followed by the nerve of `p`, is a trivial fibration (`strictCup_of_cover`).

The reason is a fact about semi-simplicial sets (`SSSet.TrivFib.exists_eq_δ_of_cover`). Let
`π : X ⟶ Y` be a trivial fibration onto a Kan complex, and `a : K ⟶ X` a map such that `a ≫ π` is a
trivial fibration. Then a cocycle on `X` is a coboundary if its pullback along `a` is one. Namely,
let `s` be a section of `a ≫ π`. The maps `π ≫ s ≫ a` and the identity of `X` are two lifts of `π`
through `π`, so they pull a cocycle back to cohomologous cocycles, and the first one factors
through `a`.

This is a step towards the general Simpson conjecture of S. Henry in its form for polygraphs,
arXiv:1807.02627, Conjecture 6.4.1; there `K` comes from the generators of a polygraph.
-/

set_option autoImplicit false

open CategoryTheory Opposite

namespace Simpson

/-- A cocycle pulled back along a map is a cocycle. -/
theorem SSSet.δ_pullback {X Y : SSSet} (f : X ⟶ Y) {A : Type*} [AddCommGroup A] {n : ℕ}
    {c : Y.obj (op ⟨n⟩) → A} (hc : SSSet.δ n c = 0) :
    SSSet.δ n (fun x => c (f.app (op ⟨n⟩) x)) = 0 :=
  funext fun x => (SSSet.δ_app f n c x).trans (congrFun hc _)

/-- The sum of two cocycles is a cocycle. -/
theorem SSSet.δ_add_eq_zero {X : SSSet} {A : Type*} [AddCommGroup A] {n : ℕ}
    {c c' : X.obj (op ⟨n⟩) → A} (hc : SSSet.δ n c = 0) (hc' : SSSet.δ n c' = 0) :
    SSSet.δ n (fun x => c x + c' x) = 0 := by
  have e : SSSet.δ n (c + c') = 0 := by rw [map_add, hc, hc', add_zero]
  exact e

/-- **A cocycle that becomes a coboundary on a cover is a coboundary.** Here `X` is trivially
fibred over a Kan complex `Y`, and so is `K` through its map to `X`. -/
theorem SSSet.TrivFib.exists_eq_δ_of_cover {K X Y : SSSet} {π : X ⟶ Y} (hπ : SSSet.TrivFib π)
    (hY : SSSet.Kan Y) {a : K ⟶ X} (ha : SSSet.TrivFib (a ≫ π)) {A : Type*} [AddCommGroup A]
    {N : ℕ} {c : X.obj (op ⟨N + 1⟩) → A} (hc : SSSet.δ (N + 1) c = 0) {v : K.obj (op ⟨N⟩) → A}
    (hv : ∀ z, c (a.app (op ⟨N + 1⟩) z) = SSSet.δ N v z) :
    ∃ w : X.obj (op ⟨N⟩) → A, ∀ z, c z = SSSet.δ N w z := by
  obtain ⟨s, hs⟩ := ha.exists_section
  have hb : (π ≫ s ≫ a) ≫ π = 𝟙 X ≫ π := by
    rw [Category.assoc, Category.assoc, hs, Category.comp_id, Category.id_comp]
  obtain ⟨u, hu⟩ := hπ.exists_eq_δ (hπ.kan hY) (π ≫ s ≫ a) (𝟙 X) hb c hc
  refine ⟨(fun y : X.obj (op ⟨N⟩) => v ((π ≫ s).app (op ⟨N⟩) y)) - u, fun z => ?_⟩
  have h₁ : c ((π ≫ s ≫ a).app (op ⟨N + 1⟩) z) =
      SSSet.δ N (fun y : X.obj (op ⟨N⟩) => v ((π ≫ s).app (op ⟨N⟩) y)) z :=
    (hv ((π ≫ s).app (op ⟨N + 1⟩) z)).trans (SSSet.δ_app (π ≫ s) N v z).symm
  have h₂ : c ((π ≫ s ≫ a).app (op ⟨N + 1⟩) z) - c z = SSSet.δ N u z := hu z
  have h₃ : c z = SSSet.δ N (fun y : X.obj (op ⟨N⟩) => v ((π ≫ s).app (op ⟨N⟩) y)) z -
      SSSet.δ N u z := by
    rw [← h₁, ← h₂, sub_sub_cancel]
  rw [map_sub]
  exact h₃

section

variable {E : NUCat.{0}} {p : E ⟶ EM (ZMod 2 × ZMod 2) 3} {q : E ⟶ EM (ZMod 2) 6}

/-- If the class of degree 6 of `q` and the cup product of the two classes of degree 3 of `p` are
cohomologous on the nerve of `E`, then `p` and `q` form a strict cup product. -/
theorem strictCup_of_cohomologous (hp : NUCat.TrivFib p)
    {w : (streetNerve.obj E).obj (op ⟨5⟩) → ZMod 2}
    (hw : ∀ s : (streetNerve.obj E).obj (op ⟨6⟩),
      SSSet.fundamental (ZMod 2) 6 ((streetNerve.map q).app (op ⟨6⟩) s) +
        SSSet.cupClass ((streetNerve.map p).app (op ⟨6⟩) s) =
          SSSet.δ (X := streetNerve.obj E) 5 w s) : Nonempty StrictCup := by
  -- the faces, written with order embeddings
  have h36 : 3 ≤ 6 := by omega
  have f₁ : SemiSimplexCategory.homEquiv (SSSet.front h36) =
      (Fin.castLEOrderEmb (by omega) : Fin 4 ↪o Fin 7) :=
    SemiSimplexCategory.homEquiv.apply_symm_apply _
  have f₂ : SemiSimplexCategory.homEquiv (SSSet.back h36) =
      (Fin.natAddOrderEmb 3 : Fin 4 ↪o Fin 7) :=
    (SemiSimplexCategory.homEquiv.apply_symm_apply _).trans
      (RelEmbedding.ext fun x => Fin.ext (Nat.add_comm x.val 3))
  have f₃ : ∀ i : Fin 7, SemiSimplexCategory.homEquiv (SSSet.coface (n := 5) i) =
      (Fin.succAboveOrderEmb i : Fin 6 ↪o Fin 7) :=
    fun i => SemiSimplexCategory.homEquiv.apply_symm_apply _
  have swap : ∀ a b d : ZMod 2, a + b = d → a = b + d := by decide
  refine ⟨⟨E, p, hp, q, w, fun s => ?_⟩⟩
  have h₁ : EM.val (q.toFun (s.toFun (top 6))) + SSSet.cupClass (s ≫ p) =
      ∑ i : Fin 7, w (SSSet.face (streetNerve.obj E) i s) :=
    (hw s).trans (SSSet.δ_zmod_two 5 w s)
  have h₂ : SSSet.cupClass (s ≫ p) =
      (EM.val (p.toFun ((front s).toFun (top 3)))).1 *
        (EM.val (p.toFun ((back s).toFun (top 3)))).2 :=
    congrArg₂ (· * ·)
      (congrArg (fun f : Fin 4 ↪o Fin 7 =>
        (EM.val (p.toFun ((orientalMap f ≫ s).toFun (top 3)))).1) f₁)
      (congrArg (fun f : Fin 4 ↪o Fin 7 =>
        (EM.val (p.toFun ((orientalMap f ≫ s).toFun (top 3)))).2) f₂)
  have h₃ : ∑ i : Fin 7, w (SSSet.face (streetNerve.obj E) i s) =
      ∑ i : Fin 7, w (faceAt i s) :=
    Finset.sum_congr rfl fun i _ => congrArg w
      (congrArg (fun f : Fin 6 ↪o Fin 7 => orientalMap f ≫ s) (f₃ i))
  exact (swap _ _ _ h₁).trans (congrArg₂ (· + ·) h₂ h₃)

/-- **A strict cup product can be recognized on a cover of the nerve.** Let `K` be a semi-simplicial
set over the nerve of `E` that is trivially fibred over the nerve of `EM (ℤ/2 × ℤ/2) 3`. If the
class of `q` and the cup product of the two classes of `p` are cohomologous on `K`, then `p` and `q`
form a strict cup product. -/
theorem strictCup_of_cover (hp : NUCat.TrivFib p) {K : SSSet} {a : K ⟶ streetNerve.obj E}
    (ha : SSSet.TrivFib (a ≫ streetNerve.map p)) {v : K.obj (op ⟨5⟩) → ZMod 2}
    (hv : ∀ z : K.obj (op ⟨6⟩),
      SSSet.fundamental (ZMod 2) 6 ((streetNerve.map q).app (op ⟨6⟩) (a.app (op ⟨6⟩) z)) +
        SSSet.cupClass ((streetNerve.map p).app (op ⟨6⟩) (a.app (op ⟨6⟩) z)) =
          SSSet.δ 5 v z) : Nonempty StrictCup := by
  -- the two cocycles on the nerve of `E`
  have hq : SSSet.δ (X := streetNerve.obj E) 6 (fun s =>
      SSSet.fundamental (ZMod 2) 6 ((streetNerve.map q).app (op ⟨6⟩) s)) = 0 :=
    SSSet.δ_pullback (streetNerve.map q) (SSSet.δ_fundamental (ZMod 2) 6)
  have hcup : SSSet.δ (X := streetNerve.obj E) 6 (fun s =>
      SSSet.cupClass ((streetNerve.map p).app (op ⟨6⟩) s)) = 0 :=
    SSSet.δ_pullback (streetNerve.map p) SSSet.δ_cupClass
  have hc : SSSet.δ (X := streetNerve.obj E) 6 (fun s =>
      SSSet.fundamental (ZMod 2) 6 ((streetNerve.map q).app (op ⟨6⟩) s) +
        SSSet.cupClass ((streetNerve.map p).app (op ⟨6⟩) s)) = 0 :=
    SSSet.δ_add_eq_zero hq hcup
  obtain ⟨w, hw⟩ := (SSSet.trivFib_nerve hp).exists_eq_δ_of_cover
    (SSSet.kan_nerve (EM_fibrant (ZMod 2 × ZMod 2) 3)) ha (N := 5) hc hv
  exact strictCup_of_cohomologous hp hw

end

end Simpson
