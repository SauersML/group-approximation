import GroupApproximation.KassabovPak.Statement

/-!
# Word length, the mean over all walks, the speed

General facts about the definitions in `Statement.lean`:

* the mean over all walks of `n + 1` steps is a mean over walks of `n` steps
  (`walkMean_succ`), so bounds for one step give bounds for all times (`walkMean_le_pow`,
  `walkMean_add_steps`);
* the limit that defines the speed exists for every finite symmetric generating set
  (`tendsto_speed`), and the speed never goes up in a quotient (`speed_proj_le`);
* nothing changes if every generator is listed the same number of times
  (`meanLength_comp`), and a list without repetition is as good as a set.
-/

open Filter Topology

namespace KassabovPak

variable {G H ι κ μ : Type*} [Group G] [Group H]

/-! ### Word length -/

theorem wordLength_prod_le (s : ι → G) (l : List ι) :
    wordLength s (l.map s).prod ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, rfl⟩

theorem exists_word (s : ι → G) {g : G} (l : List ι) (h : (l.map s).prod = g) :
    ∃ l' : List ι, l'.length = wordLength s g ∧ (l'.map s).prod = g :=
  Nat.sInf_mem (s := {n | ∃ l : List ι, l.length = n ∧ (l.map s).prod = g})
    ⟨l.length, l, rfl, h⟩

theorem prod_map_hom (f : G →* H) (s : ι → G) (l : List ι) :
    (l.map fun i => f (s i)).prod = f (l.map s).prod := by
  have h := map_list_prod f (l.map s)
  rw [List.map_map] at h
  exact h.symm

/-- A homomorphism does not make words longer. -/
theorem wordLength_map_le (f : G →* H) (s : ι → G) (l : List ι) :
    wordLength (fun i => f (s i)) (f (l.map s).prod) ≤ wordLength s (l.map s).prod := by
  obtain ⟨l', h1, h2⟩ := exists_word s l rfl
  have h3 : (l'.map fun i => f (s i)).prod = f (l.map s).prod := by
    rw [prod_map_hom, h2]
  rw [← h1, ← h3]
  exact wordLength_prod_le _ l'

/-- The word length depends only on the set of generators. -/
theorem wordLength_comp (p : κ → ι) (hp : Function.Surjective p) (s : ι → G) (g : G) :
    wordLength (fun j => s (p j)) g = wordLength s g := by
  obtain ⟨q, hq⟩ := hp.hasRightInverse
  have h : {n | ∃ l : List κ, l.length = n ∧ (l.map fun j => s (p j)).prod = g} =
      {n | ∃ l : List ι, l.length = n ∧ (l.map s).prod = g} := by
    ext n
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨l, h1, h2⟩
      refine ⟨l.map p, by rw [List.length_map, h1], ?_⟩
      rw [List.map_map]
      exact h2
    · rintro ⟨l, h1, h2⟩
      refine ⟨l.map q, by rw [List.length_map, h1], ?_⟩
      have h3 : (fun j => s (p j)) ∘ q = s := funext fun i => congrArg s (hq i)
      rw [List.map_map, h3, h2]
  exact congrArg sInf h

/-- Every element is a product of generators. -/
theorem IsSymmGen.exists_list {s : ι → G} (hs : IsSymmGen s) (g : G) :
    ∃ l : List ι, (l.map s).prod = g := by
  obtain ⟨τ, hτ⟩ := hs.symm
  have hinv : ∀ l : List ι, (((l.map τ).reverse).map s).prod = (l.map s).prod⁻¹ := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, hτ]
      rw [ih]
  let K : Subgroup G :=
    { carrier := {g | ∃ l : List ι, (l.map s).prod = g}
      mul_mem' := by
        rintro _ _ ⟨l, rfl⟩ ⟨l', rfl⟩
        exact ⟨l ++ l', by rw [List.map_append, List.prod_append]⟩
      one_mem' := ⟨[], rfl⟩
      inv_mem' := by
        rintro _ ⟨l, rfl⟩
        exact ⟨(l.map τ).reverse, hinv l⟩ }
  have hK : Subgroup.closure (Set.range s) ≤ K := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨[i], by simp⟩
  have hg : g ∈ Subgroup.closure (Set.range s) := by
    rw [hs.gen]
    exact Subgroup.mem_top g
  exact hK hg

theorem wordLength_mul_le {s : ι → G} (hs : IsSymmGen s) (g h : G) :
    wordLength s (g * h) ≤ wordLength s g + wordLength s h := by
  obtain ⟨l, hl⟩ := hs.exists_list g
  obtain ⟨m, hm⟩ := hs.exists_list h
  obtain ⟨l', h1, h2⟩ := exists_word s l hl
  obtain ⟨m', h3, h4⟩ := exists_word s m hm
  have h5 : ((l' ++ m').map s).prod = g * h := by
    rw [List.map_append, List.prod_append, h2, h4]
  rw [← h1, ← h3, ← List.length_append, ← h5]
  exact wordLength_prod_le s _

/-! ### Images and other lists of generators -/

theorem IsSymmGen.map {s : ι → G} (hs : IsSymmGen s) (f : G →* H)
    (hf : Function.Surjective f) : IsSymmGen fun i => f (s i) where
  symm := by
    obtain ⟨τ, hτ⟩ := hs.symm
    exact ⟨τ, fun i => by rw [hτ, map_inv]⟩
  gen := by
    have h : Set.range (fun i => f (s i)) = f '' Set.range s := Set.range_comp f s
    rw [h, ← MonoidHom.map_closure, hs.gen]
    exact Subgroup.map_top_of_surjective f hf

theorem IsSymmGen.quotient {s : ι → G} (hs : IsSymmGen s) (N : Subgroup G) [N.Normal] :
    IsSymmGen (proj N s) :=
  hs.map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

theorem IsSymmGen.equiv {s : ι → G} (hs : IsSymmGen s) (e : κ ≃ ι) :
    IsSymmGen fun j => s (e j) where
  symm := by
    obtain ⟨τ, hτ⟩ := hs.symm
    refine ⟨(e.trans τ).trans e.symm, fun j => ?_⟩
    have h : e (((e.trans τ).trans e.symm) j) = τ (e j) := e.apply_symm_apply _
    rw [h, hτ]
  gen := by
    have h : Set.range (fun j => s (e j)) = Set.range s := e.surjective.range_comp s
    rw [h, hs.gen]

omit [Group G] in
/-- A list without repetition is, up to its order, the list of the elements of a set. -/
theorem exists_equiv_image [Fintype ι] [DecidableEq G] {s : ι → G}
    (hs : Function.Injective s) :
    ∃ e : ι ≃ (Finset.univ.image s : Finset G),
      ∀ i, listOf (Finset.univ.image s) (e i) = s i := by
  refine ⟨Equiv.ofBijective
    (fun i => ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩) ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro i j h
    exact hs (congrArg Subtype.val h)
  · rintro ⟨g, hg⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hg
    exact ⟨i, Subtype.ext hi⟩

theorem IsSymmGen.listOf_image [Fintype ι] [DecidableEq G] {s : ι → G} (hs : IsSymmGen s)
    (hinj : Function.Injective s) : IsSymmGen (listOf (Finset.univ.image s)) := by
  obtain ⟨e, he⟩ := exists_equiv_image hinj
  have h : (fun x => s (e.symm x)) = listOf (Finset.univ.image s) := by
    funext x
    rw [← he (e.symm x), e.apply_symm_apply]
  rw [← h]
  exact hs.equiv e.symm

theorem projSet_image [Fintype ι] [Fintype κ] [DecidableEq G] (N : Subgroup G) [N.Normal]
    [DecidableEq (G ⧸ N)] (s : ι → G) (t : κ → G ⧸ N) (p : ι → κ)
    (hp : Function.Surjective p) (h : ∀ i, proj N s i = t (p i)) :
    projSet N (Finset.univ.image s) = Finset.univ.image t := by
  ext y
  simp only [projSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    exact ⟨p i, (h i).symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := hp j
    exact ⟨s i, ⟨i, rfl⟩, h i⟩

/-! ### Sums in which every term is counted equally often -/

theorem sum_comp_fst {M : Type*} [AddCommMonoid M] [Fintype ι] [Fintype κ] [Fintype μ]
    (e : κ ≃ ι × μ) (F : ι → M) : ∑ j, F (e j).1 = Fintype.card μ • ∑ i, F i := by
  calc ∑ j, F (e j).1 = ∑ p : ι × μ, F p.1 := e.sum_comp fun p => F p.1
    _ = ∑ i, ∑ _m : μ, F i := Fintype.sum_prod_type _
    _ = Fintype.card μ • ∑ i, F i := by
      simp only [Finset.sum_const, Finset.card_univ, Finset.sum_nsmul]

theorem card_eq_mul [Fintype ι] [Fintype κ] [Fintype μ] (e : κ ≃ ι × μ) :
    Fintype.card κ = Fintype.card ι * Fintype.card μ :=
  (Fintype.card_congr e).trans (Fintype.card_prod ι μ)

/-! ### The mean over all walks -/

/-- The mean of `F (x_n)` over all walks of `n` steps. -/
noncomputable def walkMean [Fintype ι] (s : ι → G) (n : ℕ) (F : G → ℝ) : ℝ :=
  (∑ w : Fin n → ι, F (position s w)) / (Fintype.card ι : ℝ) ^ n

/-- The mean of `F` after one more step, which is put in front. -/
noncomputable def stepMean [Fintype ι] (s : ι → G) (F : G → ℝ) (g : G) : ℝ :=
  (∑ i, F (s i * g)) / (Fintype.card ι : ℝ)

theorem meanLength_eq [Fintype ι] (s : ι → G) (n : ℕ) :
    meanLength s n = walkMean s n fun g => (wordLength s g : ℝ) := rfl

/-- A sequence of `n + 1` steps is a first step and a sequence of `n` steps. -/
def headTail (ι : Type*) (n : ℕ) : ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) :=
  Fin.consEquiv fun _ => ι

theorem position_headTail (s : ι → G) (n : ℕ) (i : ι) (w : Fin n → ι) :
    position s (headTail ι n (i, w)) = s i * position s w := by
  have h : List.ofFn (headTail ι n (i, w)) = i :: List.ofFn w := List.ofFn_cons i w
  unfold position
  rw [h, List.map_cons, List.prod_cons]

theorem walkMean_zero [Fintype ι] (s : ι → G) (F : G → ℝ) : walkMean s 0 F = F 1 := by
  simp [walkMean, position]

theorem walkMean_succ [Fintype ι] (s : ι → G) (n : ℕ) (F : G → ℝ) :
    walkMean s (n + 1) F = walkMean s n (stepMean s F) := by
  have h : ∑ w : Fin (n + 1) → ι, F (position s w) =
      ∑ w : Fin n → ι, ∑ i, F (s i * position s w) := by
    calc ∑ w : Fin (n + 1) → ι, F (position s w)
        = ∑ p : ι × (Fin n → ι), F (position s (headTail ι n p)) :=
          ((headTail ι n).sum_comp fun w => F (position s w)).symm
      _ = ∑ w : Fin n → ι, ∑ i, F (position s (headTail ι n (i, w))) :=
          Fintype.sum_prod_type_right _
      _ = ∑ w : Fin n → ι, ∑ i, F (s i * position s w) := by
          simp only [position_headTail]
  show (∑ w : Fin (n + 1) → ι, F (position s w)) / (Fintype.card ι : ℝ) ^ (n + 1) =
    (∑ w : Fin n → ι, (∑ i, F (s i * position s w)) / (Fintype.card ι : ℝ)) /
      (Fintype.card ι : ℝ) ^ n
  rw [h, ← Finset.sum_div, div_div, pow_succ']

theorem walkMean_mono [Fintype ι] (s : ι → G) (n : ℕ) {F F' : G → ℝ}
    (h : ∀ g, F g ≤ F' g) : walkMean s n F ≤ walkMean s n F' :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _)
    (pow_nonneg (Nat.cast_nonneg _) n)

theorem walkMean_add [Fintype ι] (s : ι → G) (n : ℕ) (F F' : G → ℝ) :
    walkMean s n (fun g => F g + F' g) = walkMean s n F + walkMean s n F' := by
  simp only [walkMean, Finset.sum_add_distrib, add_div]

theorem walkMean_const_mul [Fintype ι] (s : ι → G) (n : ℕ) (c : ℝ) (F : G → ℝ) :
    walkMean s n (fun g => c * F g) = c * walkMean s n F := by
  simp only [walkMean, ← Finset.mul_sum, mul_div_assoc]

theorem walkMean_const [Fintype ι] [Nonempty ι] (s : ι → G) (n : ℕ) (c : ℝ) :
    walkMean s n (fun _ => c) = c := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h : stepMean s (fun _ => c) = fun _ => c := by
    funext g
    show (∑ _i : ι, c) / (Fintype.card ι : ℝ) = c
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]
  induction n with
  | zero => exact walkMean_zero s _
  | succ n ih => rw [walkMean_succ, h, ih]

/-- If one step multiplies the mean of `F` by at most `c`, then `n` steps multiply it by at
most `c ^ n`. -/
theorem walkMean_le_pow [Fintype ι] (s : ι → G) {c : ℝ} (hc : 0 ≤ c) {F : G → ℝ}
    (h : ∀ g, stepMean s F g ≤ c * F g) (n : ℕ) : walkMean s n F ≤ c ^ n * F 1 := by
  induction n with
  | zero => rw [walkMean_zero, pow_zero, one_mul]
  | succ n ih =>
    calc walkMean s (n + 1) F = walkMean s n (stepMean s F) := walkMean_succ s n F
      _ ≤ walkMean s n (fun g => c * F g) := walkMean_mono s n h
      _ = c * walkMean s n F := walkMean_const_mul s n c F
      _ ≤ c * (c ^ n * F 1) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (n + 1) * F 1 := by ring

/-- If one step adds `c` to the mean of `F`, then `n` steps add `n c`. -/
theorem walkMean_add_steps [Fintype ι] [Nonempty ι] (s : ι → G) {c : ℝ} {F : G → ℝ}
    (h : ∀ g, stepMean s F g = F g + c) (n : ℕ) : walkMean s n F = F 1 + n * c := by
  have h' : stepMean s F = fun g => F g + c := funext h
  induction n with
  | zero => rw [walkMean_zero, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    rw [walkMean_succ, h', walkMean_add, ih, walkMean_const]
    push_cast
    ring

/-- A walk of `m + n` steps is a walk of `m` steps, followed by a walk of `n` steps. -/
theorem walkMean_append [Fintype ι] (s : ι → G) (m n : ℕ) (F : G → ℝ) :
    walkMean s (m + n) F = walkMean s n fun h => walkMean s m fun g => F (g * h) := by
  induction m generalizing F with
  | zero => simp only [Nat.zero_add, walkMean_zero, one_mul]
  | succ m ih =>
    have e : m + 1 + n = m + n + 1 := by omega
    rw [e, walkMean_succ, ih]
    refine congrArg (walkMean s n) (funext fun h => ?_)
    show walkMean s m (fun g => stepMean s F (g * h)) =
      walkMean s (m + 1) fun g => F (g * h)
    rw [walkMean_succ]
    refine congrArg (walkMean s m) (funext fun g => ?_)
    show stepMean s F (g * h) = stepMean s (fun g => F (g * h)) g
    simp only [stepMean, mul_assoc]

theorem walkMean_map [Fintype ι] (f : G →* H) (s : ι → G) (n : ℕ) (F : H → ℝ) :
    walkMean (fun i => f (s i)) n F = walkMean s n fun g => F (f g) := by
  have h : ∀ w : Fin n → ι, position (fun i => f (s i)) w = f (position s w) :=
    fun w => prod_map_hom f s (List.ofFn w)
  unfold walkMean
  simp only [h]

theorem walkMean_comp [Fintype ι] [Fintype κ] [Fintype μ] [Nonempty μ] (e : κ ≃ ι × μ)
    (s : ι → G) (n : ℕ) (F : G → ℝ) :
    walkMean (fun j => s (e j).1) n F = walkMean s n F := by
  have hne : (Fintype.card μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h : ∀ F : G → ℝ, stepMean (fun j => s (e j).1) F = stepMean s F := by
    intro F
    funext g
    have h1 : ∑ j, F (s (e j).1 * g) = Fintype.card μ • ∑ i, F (s i * g) :=
      sum_comp_fst e fun i => F (s i * g)
    show (∑ j, F (s (e j).1 * g)) / (Fintype.card κ : ℝ) =
      (∑ i, F (s i * g)) / (Fintype.card ι : ℝ)
    rw [h1, card_eq_mul e, nsmul_eq_mul, Nat.cast_mul, mul_comm (Fintype.card ι : ℝ),
      mul_div_mul_left _ _ hne]
  induction n generalizing F with
  | zero => rw [walkMean_zero, walkMean_zero]
  | succ n ih => rw [walkMean_succ, walkMean_succ, h, ih]

/-! ### The mean length -/

theorem meanLength_nonneg [Fintype ι] (s : ι → G) (n : ℕ) : 0 ≤ meanLength s n :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (pow_nonneg (Nat.cast_nonneg _) n)

/-- The mean length does not go up under a homomorphism. -/
theorem meanLength_map_le [Fintype ι] (f : G →* H) (s : ι → G) (n : ℕ) :
    meanLength (fun i => f (s i)) n ≤ meanLength s n := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_)
    (pow_nonneg (Nat.cast_nonneg _) n)
  have h : position (fun i => f (s i)) w = f (position s w) :=
    prod_map_hom f s (List.ofFn w)
  show (wordLength (fun i => f (s i)) (position (fun i => f (s i)) w) : ℝ) ≤
    (wordLength s (position s w) : ℝ)
  rw [h]
  exact Nat.cast_le.mpr (wordLength_map_le f s (List.ofFn w))

/-- The mean length does not change if every generator is listed the same number of times. -/
theorem meanLength_comp [Fintype ι] [Fintype κ] [Fintype μ] [Nonempty μ] (e : κ ≃ ι × μ)
    (s : ι → G) (n : ℕ) : meanLength (fun j => s (e j).1) n = meanLength s n := by
  have hp : Function.Surjective fun j => (e j).1 := by
    intro i
    obtain ⟨m⟩ := ‹Nonempty μ›
    exact ⟨e.symm (i, m), congrArg Prod.fst (e.apply_symm_apply (i, m))⟩
  have h : (fun g => (wordLength (fun j => s (e j).1) g : ℝ)) =
      fun g => (wordLength s g : ℝ) :=
    funext fun g => congrArg (Nat.cast : ℕ → ℝ) (wordLength_comp (fun j => (e j).1) hp s g)
  rw [meanLength_eq, meanLength_eq, h, walkMean_comp e s]

theorem meanLength_equiv [Fintype ι] [Fintype κ] (e : κ ≃ ι) (s : ι → G) (n : ℕ) :
    meanLength (fun j => s (e j)) n = meanLength s n :=
  meanLength_comp (μ := PUnit.{1}) (e.trans (Equiv.prodPUnit ι).symm) s n

/-! ### The speed exists -/

theorem subadditive_meanLength [Fintype ι] [Nonempty ι] {s : ι → G} (hs : IsSymmGen s) :
    Subadditive (meanLength s) := by
  intro m n
  rw [meanLength_eq, walkMean_append]
  have h1 : ∀ h : G, walkMean s m (fun g => (wordLength s (g * h) : ℝ)) ≤
      meanLength s m + wordLength s h := by
    intro h
    calc walkMean s m (fun g => (wordLength s (g * h) : ℝ))
        ≤ walkMean s m (fun g => (wordLength s g : ℝ) + wordLength s h) :=
          walkMean_mono s m fun g => by exact_mod_cast wordLength_mul_le hs g h
      _ = meanLength s m + wordLength s h := by
          rw [walkMean_add, walkMean_const, meanLength_eq]
  calc walkMean s n (fun h => walkMean s m fun g => (wordLength s (g * h) : ℝ))
      ≤ walkMean s n (fun h => meanLength s m + (wordLength s h : ℝ)) :=
        walkMean_mono s n h1
    _ = meanLength s m + meanLength s n := by
        rw [walkMean_add, walkMean_const, ← meanLength_eq]

/-- The limit in the definition of the speed exists, for every finite symmetric generating
set. -/
theorem tendsto_speed [Fintype ι] [Nonempty ι] {s : ι → G} (hs : IsSymmGen s) :
    Tendsto (fun n : ℕ => meanLength s n / n) atTop (𝓝 (speed s)) := by
  have hb : BddBelow (Set.range fun n : ℕ => meanLength s n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (meanLength_nonneg s n) (Nat.cast_nonneg n)
  have h := (subadditive_meanLength hs).tendsto_lim hb
  have e : speed s = (subadditive_meanLength hs).lim := h.limUnder_eq
  rw [e]
  exact h

/-- The speed never goes up in a quotient, so the inequality `σ(G, S) < σ(G/N, S′)` that is
printed in Conjecture 6.5 never holds. -/
theorem speed_proj_le [Fintype ι] [Nonempty ι] {s : ι → G} (hs : IsSymmGen s)
    (N : Subgroup G) [N.Normal] : speed (proj N s) ≤ speed s :=
  le_of_tendsto_of_tendsto' (tendsto_speed (hs.quotient N)) (tendsto_speed hs) fun n =>
    div_le_div_of_nonneg_right (meanLength_map_le (QuotientGroup.mk' N) s n)
      (Nat.cast_nonneg n)

/-- If the mean length is `n / 2` up to a bounded error, then the speed is `1 / 2`. -/
theorem tendsto_half {a : ℕ → ℝ} {C : ℝ} (h1 : ∀ n : ℕ, (n : ℝ) / 2 ≤ a n)
    (h2 : ∀ n : ℕ, a n ≤ (n : ℝ) / 2 + C) :
    Tendsto (fun n : ℕ => a n / n) atTop (𝓝 (1 / 2)) := by
  have h3 : Tendsto (fun n : ℕ => (1 : ℝ) / 2 + C / n) atTop (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun _ : ℕ => (1 : ℝ) / 2) atTop (𝓝 (1 / 2)) := tendsto_const_nhds
    have h := h0.add (tendsto_const_div_atTop_nhds_zero_nat C)
    rwa [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn']
    have := h1 n
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    have := h2 n
    linarith

end KassabovPak
