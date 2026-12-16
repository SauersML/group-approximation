import GroupApproximation.PerfectOrGuessing.Guess
import GroupApproximation.PerfectOrGuessing.Main
import GroupApproximation.Sofic.HyperlinearProd
import GroupApproximation.Sofic.WreathHyperlinear.StrongModel
import GroupApproximation.TwoTapes.Lamps.Usual
import GroupApproximation.TwoTapes.Main

/-!
# Perfect or guessing

`quality G` is the smallest `c ≥ 0` such that matrices imitate `G` with error `c` for products and for traces.  For
every group it is at most `√3 - 1`, by guessing (file `Guess`).

* `isHyperlinear_iff_imitated`: `G` is hyperlinear if and only if it is imitated with errors `(0, 0)`;
* `quality_eq_zero_iff`: the quality of `G` is `0` if and only if `G` is hyperlinear;
* `iSup_quality_of_isHyperlinear`, `iSup_quality_of_not_isHyperlinear`: the supremum of the qualities of the powers of
  `G` is `0` if `G` is hyperlinear, and `√3 - 1` if not;
* `quality_eq_zero_or`: if `G` contains a copy of `G × G`, then its quality is `0` or `√3 - 1`;
* `quality_brinTwoV`: the quality of Brin's group `2V` is `√3 - 1`.
-/

namespace GroupApproximation.PerfectOrGuessing

open Matrix TwoTapes

noncomputable section

variable {G : Type*} [Group G]

/-! ### Hyperlinear means imitated without errors -/

theorem trace_submatrix {m n : Type*} [Fintype m] [Fintype n] (A : Matrix n n ℂ) (e : m ≃ n) :
    (A.submatrix e e).trace = A.trace := e.sum_comp fun i => A i i

theorem imitated_of_isHyperlinear (h : IsHyperlinear G) : Imitated G 0 0 := by
  intro S ε _ hε
  obtain ⟨Y, w, hY, hwu, hw1, hm, hs⟩ := WreathHyp.exists_strongModel h S (lt_min hε (pow_pos hε 2))
  obtain ⟨e, he⟩ : ∃ e : Fin (Fintype.card Y) ≃ Y, e = (Fintype.equivFin Y).symm := ⟨_, rfl⟩
  have hv : ∀ g, ((Text.toFin ⟨w g, hwu g⟩ : unitaryGroup (Fin (Fintype.card Y)) ℂ) :
      Matrix (Fin (Fintype.card Y)) (Fin (Fintype.card Y)) ℂ) = (w g).submatrix e e := fun g => by
    rw [he]
    rfl
  refine ⟨Fintype.card Y, fun g => Text.toFin ⟨w g, hwu g⟩, hY, ?_, fun y hy z hz _ => ?_, fun y hy z hz hyz => ?_⟩
  · refine Subtype.ext ((hv 1).trans ?_)
    rw [hw1, Matrix.submatrix_one_equiv]
    rfl
  · have h3 : (w y).submatrix e e * (w z).submatrix e e - (w (y * z)).submatrix e e
        = (w y * w z - w (y * z)).submatrix e e := by
      rw [Matrix.submatrix_mul_equiv]
      rfl
    have h4 : √(hsDistSq Y (w (y * z)) (w y * w z)) ≤ min ε (ε ^ 2) := hm y hy z hz
    rw [← Text.fsq_sub_div, fsq_sub_comm] at h4
    rw [hv, hv, hv, h3, nrm_eq, Text.fsq_submatrix, zero_add]
    exact h4.trans (min_le_left _ _)
  · have h5 := (hs z hz y hy hyz.symm).trans (min_le_right _ _)
    have h6 : ntr (((w y).submatrix e e)ᴴ * (w z).submatrix e e) = normTrace Y (w z * (w y)ᴴ) := by
      rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ntr, normTrace, trace_submatrix, trace_mul_comm]
    rw [Complex.normSq_eq_norm_sq] at h5
    rw [hv, hv, h6, zero_add]
    exact le_of_sq_le_sq h5 hε.le

theorem isHyperlinear_of_imitated_zero (h : Imitated G 0 0) : IsHyperlinear G := by
  classical
  refine isHyperlinear_of_isHyperlinearWeak one_pos fun F ε hε => ?_
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ r ≤ ε :=
    ⟨min (1 / 2) ε, lt_min (by norm_num) hε, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset G, S = insert 1 (F ∪ (F ×ˢ F).image fun p => p.1 * p.2) := ⟨_, rfl⟩
  have h1 : (1 : G) ∈ S := by
    rw [hS]
    exact Finset.mem_insert_self _ _
  have hF : ∀ g ∈ F, g ∈ S := fun g hg => by
    rw [hS]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
  have hFF : ∀ g ∈ F, ∀ k ∈ F, g * k ∈ S := fun g hg k hk => by
    rw [hS]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(g, k), Finset.mem_product.2 ⟨hg, hk⟩, rfl⟩))
  obtain ⟨d, u, hd, -, hm, hs⟩ := h S r h1 hr0
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have e : ∀ A B : Matrix (Fin d) (Fin d) ℂ, hsDistSq ⟨Fin d, inferInstance, inferInstance⟩ A B = fsq (A - B) / d := by
    intro A B
    refine (Text.fsq_sub_div ⟨Fin d, inferInstance, inferInstance⟩ A B).symm.trans ?_
    exact congrArg (fun n : ℕ => fsq (A - B) / (n : ℝ)) (Fintype.card_fin d)
  refine ⟨{
    carrier := ⟨Fin d, inferInstance, inferInstance⟩
    nonempty := by
      show 0 < Fintype.card (Fin d)
      rw [Fintype.card_fin]
      exact hd
    map := fun g => (u g).1
    isUnitary := fun g => (u g).2
    multiplicative := fun g hg k hk => (e _ _).trans_le ?_
    separated := fun g hg k hk hgk => le_of_le_of_eq ?_ (e _ _).symm }⟩
  · have h2 := hm g (hF g hg) k (hF k hk) (hFF g hg k hk)
    rw [nrm_eq, zero_add] at h2
    have h3 := (Real.sqrt_le_iff.1 h2).2
    have h4 : r ^ 2 ≤ r := by
      rw [sq]
      exact mul_le_of_le_one_left hr0.le (by linarith)
    rw [fsq_sub_comm]
    linarith
  · have h2 := ip_le_of_ntr_le hd (hs g (hF g hg) k (hF k hk) hgk)
    have h3 : (0 + r) * d ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right (by linarith) hd'.le
    rw [le_div_iff₀ hd', fsq_sub, fsq_of_unitary (mem_unitaryGroup_iff'.1 (u g).2),
      fsq_of_unitary (mem_unitaryGroup_iff'.1 (u k).2)]
    linarith

/-- A group is hyperlinear if and only if it is imitated without errors. -/
theorem isHyperlinear_iff_imitated : IsHyperlinear G ↔ Imitated G 0 0 :=
  ⟨imitated_of_isHyperlinear, isHyperlinear_of_imitated_zero⟩

theorem quality_eq_zero_of_isHyperlinear (h : IsHyperlinear G) : quality G = 0 :=
  le_antisymm (quality_le le_rfl (imitated_of_isHyperlinear h)) quality_nonneg

/-- The quality is `0` exactly for the hyperlinear groups. -/
theorem quality_eq_zero_iff : quality G = 0 ↔ IsHyperlinear G := by
  refine ⟨fun h => ?_, quality_eq_zero_of_isHyperlinear⟩
  have h1 := imitated_quality G
  rw [h] at h1
  exact isHyperlinear_iff_imitated.2 h1

/-! ### Powers -/

/-- The first coordinate and the others. -/
def splitHom (G : Type*) [Group G] (n : ℕ) : (Fin (n + 1) → G) →* G × (Fin n → G) :=
  (Pi.evalMonoidHom (fun _ => G) 0).prod (MonoidHom.pi fun i => Pi.evalMonoidHom (fun _ => G) i.succ)

theorem splitHom_injective (n : ℕ) : Function.Injective (splitHom G n) := by
  intro f g h
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact congrArg Prod.fst h
  · exact congrFun (congrArg Prod.snd h) j

theorem isHyperlinear_powers (h : IsHyperlinear G) (n : ℕ) : IsHyperlinear (Fin n → G) := by
  induction n with
  | zero => exact isHyperlinear_of_subsingleton
  | succ n ih => exact isHyperlinear_of_injective (splitHom G n) (splitHom_injective n) (isHyperlinear_prod h ih)

/-- A group that contains a copy of its square contains copies of all its powers. -/
theorem exists_powers_embedding {φ : G × G →* G} (hφ : Function.Injective φ) (n : ℕ) :
    ∃ ψ : (Fin n → G) →* G, Function.Injective ψ := by
  induction n with
  | zero => exact ⟨1, Function.injective_of_subsingleton _⟩
  | succ n ih =>
    obtain ⟨ψ, hψ⟩ := ih
    refine ⟨φ.comp ((MonoidHom.prodMap (MonoidHom.id G) ψ).comp (splitHom G n)), fun f g h => ?_⟩
    have h1 := hφ h
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    have h4 : (splitHom G n f).1 = (splitHom G n g).1 := h2
    have h5 : ψ (splitHom G n f).2 = ψ (splitHom G n g).2 := h3
    exact splitHom_injective n (Prod.ext h4 (hψ h5))

theorem below_guess {c : ℝ} (h0 : 0 ≤ c) (h : c < √3 - 1) : c + c ^ 2 / 2 < 1 := by
  have h1 : c ^ 2 < (√3 - 1) ^ 2 := pow_lt_pow_left₀ h h0 two_ne_zero
  linarith [guess_eq]

theorem isHyperlinear_of_quality_powers_le {c : ℝ} (hc : c < √3 - 1)
    (h : ∀ n : ℕ, 0 < n → quality (Fin n → G) ≤ c) : IsHyperlinear G :=
  isHyperlinear_of_imitated_powers (below_guess (quality_nonneg.trans (h 1 one_pos)) hc) fun n hn =>
    (imitated_quality (Fin n → G)).mono (h n hn) (h n hn)

/-- **Powers of a hyperlinear group.** -/
theorem iSup_quality_of_isHyperlinear (h : IsHyperlinear G) : (⨆ n : ℕ, quality (Fin n → G)) = 0 := by
  have h1 : (fun n : ℕ => quality (Fin n → G)) = fun _ => 0 :=
    funext fun n => quality_eq_zero_of_isHyperlinear (isHyperlinear_powers h n)
  rw [h1, ciSup_const]

/-- **Powers of a group that is not hyperlinear.** -/
theorem iSup_quality_of_not_isHyperlinear (h : ¬ IsHyperlinear G) : (⨆ n : ℕ, quality (Fin n → G)) = √3 - 1 := by
  have hb : BddAbove (Set.range fun n : ℕ => quality (Fin n → G)) := by
    refine ⟨√3 - 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact quality_le_guess (Fin n → G)
  exact le_antisymm (ciSup_le fun n => quality_le_guess (Fin n → G)) (not_lt.1 fun hlt =>
    h (isHyperlinear_of_quality_powers_le hlt fun n _ => le_ciSup hb n))

/-! ### Groups that contain their square -/

theorem quality_of_not_isHyperlinear {φ : G × G →* G} (hφ : Function.Injective φ) (h : ¬ IsHyperlinear G) :
    quality G = √3 - 1 := by
  refine le_antisymm (quality_le_guess G) (not_lt.1 fun hlt => h ?_)
  refine isHyperlinear_of_imitated_powers (below_guess quality_nonneg hlt) fun n _ => ?_
  obtain ⟨ψ, hψ⟩ := exists_powers_embedding hφ n
  exact (imitated_quality G).of_injective ψ hψ

/-- **Perfect or guessing.**  If `G` contains a copy of `G × G`, then the quality of `G` is `0` or `√3 - 1`. -/
theorem quality_eq_zero_or {φ : G × G →* G} (hφ : Function.Injective φ) : quality G = 0 ∨ quality G = √3 - 1 := by
  by_cases h : IsHyperlinear G
  · exact Or.inl (quality_eq_zero_of_isHyperlinear h)
  · exact Or.inr (quality_of_not_isHyperlinear hφ h)

/-! ### Brin's group -/

theorem fanTwoV_injective (m : ℕ) : Function.Injective (fanTwoV m) := by
  intro f g h
  funext i
  refine Subtype.ext (Equiv.ext ?_)
  rintro ⟨u, v⟩
  have hp : (List.ofFn i).length = m := List.length_ofFn
  have h1 := fanTwoV_apply f hp u v
  have h2 := fanTwoV_apply g hp u v
  rw [h] at h1
  have h3 := h1.symm.trans h2
  rw [addrOf_ofFn] at h3
  obtain ⟨h4, h5⟩ := Prod.mk.inj h3
  exact Prod.ext (BooneHigman.prepend_injective _ h4) h5

/-- Two elements of `2V`, one in each half of the square. -/
def squareHom : brinTwoV × brinTwoV →* brinTwoV :=
  (fanTwoV 1).comp (MonoidHom.pi fun i : Addr 1 =>
    if i 0 then MonoidHom.snd brinTwoV brinTwoV else MonoidHom.fst brinTwoV brinTwoV)

theorem squareHom_injective : Function.Injective squareHom := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 := fanTwoV_injective 1 h
  have h2 : a = a' := congrFun h1 fun _ => false
  have h3 : b = b' := congrFun h1 fun _ => true
  rw [h2, h3]

/-- **Brin's group `2V` is imitated by matrices no better than by guessing.** -/
theorem quality_brinTwoV : quality brinTwoV = √3 - 1 :=
  quality_of_not_isHyperlinear squareHom_injective brinTwoV_not_isHyperlinear

end

end GroupApproximation.PerfectOrGuessing
