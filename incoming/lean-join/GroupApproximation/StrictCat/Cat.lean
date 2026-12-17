/-
Strict infinity-categories without identities: functors, spheres and fillings, trivial fibrations,
pullbacks, free cells, finite polygraphs, fibrant objects. No library is used.

The sources.
* [H1] S. Henry, arXiv:1711.00744, Definition 1.1.1 (after R. Street) and A.5.
* [H2] S. Henry, arXiv:1807.02627, 6.1.1 to 6.1.8.
-/

set_option autoImplicit false

namespace Simpson

universe u v

/-! ## Categories, one-sorted -/

/-- [H1], Definition 1.1.1, axiom by axiom. `src k`, `tgt k` are `pi_k^-`, `pi_k^+`, and
`comp n x y h` is `x #_n y`, which exists exactly if `pi_n^+ x = pi_n^- y`. -/
structure InfCat (X : Type u) where
  src : Nat → X → X
  tgt : Nat → X → X
  /-- axiom 1 -/
  comp : (n : Nat) → (x y : X) → tgt n x = src n y → X
  /-- axiom 2 -/
  exists_dim : ∀ x, ∃ n, src n x = x ∧ tgt n x = x
  /-- axiom 3, `n < m` -/
  src_src_lt : ∀ {n m} x, n < m → src n (src m x) = src n x
  src_tgt_lt : ∀ {n m} x, n < m → src n (tgt m x) = src n x
  tgt_src_lt : ∀ {n m} x, n < m → tgt n (src m x) = tgt n x
  tgt_tgt_lt : ∀ {n m} x, n < m → tgt n (tgt m x) = tgt n x
  /-- axiom 3, `n ≥ m` -/
  src_src_ge : ∀ {n m} x, m ≤ n → src n (src m x) = src m x
  src_tgt_ge : ∀ {n m} x, m ≤ n → src n (tgt m x) = tgt m x
  tgt_src_ge : ∀ {n m} x, m ≤ n → tgt n (src m x) = src m x
  tgt_tgt_ge : ∀ {n m} x, m ≤ n → tgt n (tgt m x) = tgt m x
  /-- axiom 4 -/
  src_comp_self : ∀ n x (h : tgt n (src n x) = src n x), comp n (src n x) x h = x
  comp_tgt_self : ∀ n x (h : tgt n x = src n (tgt n x)), comp n x (tgt n x) h = x
  /-- axiom 5 -/
  src_comp : ∀ n x y h, src n (comp n x y h) = src n x
  tgt_comp : ∀ n x y h, tgt n (comp n x y h) = tgt n y
  src_comp_gt : ∀ {n k} x y h, n < k → ∃ h', src k (comp n x y h) = comp n (src k x) (src k y) h'
  tgt_comp_gt : ∀ {n k} x y h, n < k → ∃ h', tgt k (comp n x y h) = comp n (tgt k x) (tgt k y) h'
  /-- axiom 6: if one side is defined, so is the other, and they are equal -/
  assoc : ∀ n x y z h₁ h₂, ∃ h₃ h₄, comp n x (comp n y z h₁) h₂ = comp n (comp n x y h₃) z h₄
  assoc' : ∀ n x y z h₃ h₄, ∃ h₁ h₂, comp n (comp n x y h₃) z h₄ = comp n x (comp n y z h₁) h₂
  /-- axiom 7: if the left side is defined, so is the right, and they are equal -/
  interchange : ∀ {k n} x y z w h₁ h₂ h₃, k < n → ∃ h₄ h₅ h₆,
    comp k (comp n x y h₁) (comp n z w h₂) h₃ = comp n (comp k x z h₄) (comp k y w h₅) h₆

namespace InfCat

variable {X : Type u} {Y : Type v} (C : InfCat X) (D : InfCat Y)

/-- `x` has dimension exactly `n` ([H1], 1.1.2). -/
def HasDim (n : Nat) (x : X) : Prop := C.src n x = x ∧ ∀ m, m < n → C.src m x ≠ x

/-- [H1], A.5: the two additional axioms of a category without identities. -/
structure NonUnital : Prop where
  src_dim : ∀ n m x, C.HasDim m x → n < m → C.HasDim n (C.src n x)
  tgt_dim : ∀ n m x, C.HasDim m x → n < m → C.HasDim n (C.tgt n x)
  comp_dim : ∀ k n m x y h, C.HasDim n x → C.HasDim m y → C.HasDim (max n m) (C.comp k x y h)

variable {C}

theorem exists_hasDim (x : X) : ∃ n, C.HasDim n x := by
  obtain ⟨n, hn, -⟩ := C.exists_dim x
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ C.src m x = x
    · obtain ⟨m, hm, e⟩ := h; exact ih m hm e
    · exact ⟨n, hn, fun m hm e => h ⟨m, hm, e⟩⟩

theorem HasDim.unique {n m : Nat} {x : X} (h : C.HasDim n x) (h' : C.HasDim m x) : n = m := by
  rcases Nat.lt_trichotomy n m with l | l | l
  · exact absurd h.1 (h'.2 n l)
  · exact l
  · exact absurd h'.1 (h.2 m l)

theorem HasDim.src_ge {n k : Nat} {x : X} (h : C.HasDim n x) (hk : n ≤ k) : C.src k x = x := by
  have := C.src_src_ge x hk; rwa [h.1] at this

theorem HasDim.tgt_ge {n k : Nat} {x : X} (h : C.HasDim n x) (hk : n ≤ k) : C.tgt k x = x := by
  have := C.tgt_src_ge x hk; rwa [h.1] at this

variable (C)

/-- The arrows with a property that is closed under all operations. -/
def restrict (S : X → Prop) (hs : ∀ n x, S x → S (C.src n x)) (ht : ∀ n x, S x → S (C.tgt n x))
    (hc : ∀ n x y h, S x → S y → S (C.comp n x y h)) : InfCat {x // S x} where
  src n x := ⟨C.src n x.1, hs n _ x.2⟩
  tgt n x := ⟨C.tgt n x.1, ht n _ x.2⟩
  comp n x y h := ⟨C.comp n x.1 y.1 (congrArg Subtype.val h), hc n _ _ _ x.2 y.2⟩
  exists_dim x := let ⟨n, a, b⟩ := C.exists_dim x.1; ⟨n, Subtype.ext a, Subtype.ext b⟩
  src_src_lt x h := Subtype.ext (C.src_src_lt x.1 h)
  src_tgt_lt x h := Subtype.ext (C.src_tgt_lt x.1 h)
  tgt_src_lt x h := Subtype.ext (C.tgt_src_lt x.1 h)
  tgt_tgt_lt x h := Subtype.ext (C.tgt_tgt_lt x.1 h)
  src_src_ge x h := Subtype.ext (C.src_src_ge x.1 h)
  src_tgt_ge x h := Subtype.ext (C.src_tgt_ge x.1 h)
  tgt_src_ge x h := Subtype.ext (C.tgt_src_ge x.1 h)
  tgt_tgt_ge x h := Subtype.ext (C.tgt_tgt_ge x.1 h)
  src_comp_self n x _ := Subtype.ext (C.src_comp_self n x.1 _)
  comp_tgt_self n x _ := Subtype.ext (C.comp_tgt_self n x.1 _)
  src_comp n x y _ := Subtype.ext (C.src_comp n x.1 y.1 _)
  tgt_comp n x y _ := Subtype.ext (C.tgt_comp n x.1 y.1 _)
  src_comp_gt x y h hk :=
    let ⟨a, e⟩ := C.src_comp_gt x.1 y.1 (congrArg Subtype.val h) hk
    ⟨Subtype.ext a, Subtype.ext e⟩
  tgt_comp_gt x y h hk :=
    let ⟨a, e⟩ := C.tgt_comp_gt x.1 y.1 (congrArg Subtype.val h) hk
    ⟨Subtype.ext a, Subtype.ext e⟩
  assoc n x y z h₁ h₂ :=
    let ⟨a, b, e⟩ := C.assoc n x.1 y.1 z.1 (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
    ⟨Subtype.ext a, Subtype.ext b, Subtype.ext e⟩
  assoc' n x y z h₁ h₂ :=
    let ⟨a, b, e⟩ := C.assoc' n x.1 y.1 z.1 (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
    ⟨Subtype.ext a, Subtype.ext b, Subtype.ext e⟩
  interchange x y z w h₁ h₂ h₃ hk :=
    let ⟨a, b, c, e⟩ := C.interchange x.1 y.1 z.1 w.1 (congrArg Subtype.val h₁)
      (congrArg Subtype.val h₂) (congrArg Subtype.val h₃) hk
    ⟨Subtype.ext a, Subtype.ext b, Subtype.ext c, Subtype.ext e⟩

theorem restrict_hasDim {S : X → Prop} {hs ht hc} {n : Nat} {x : {x // S x}} :
    (C.restrict S hs ht hc).HasDim n x ↔ C.HasDim n x.1 :=
  ⟨fun h => ⟨congrArg Subtype.val h.1, fun m hm e => h.2 m hm (Subtype.ext e)⟩,
   fun h => ⟨Subtype.ext h.1, fun m hm e => h.2 m hm (congrArg Subtype.val e)⟩⟩

theorem NonUnital.restrict {C : InfCat X} (h : C.NonUnital) {S : X → Prop} {hs ht hc} :
    (C.restrict S hs ht hc).NonUnital where
  src_dim n m x hx hn := C.restrict_hasDim.2 (h.src_dim n m x.1 (C.restrict_hasDim.1 hx) hn)
  tgt_dim n m x hx hn := C.restrict_hasDim.2 (h.tgt_dim n m x.1 (C.restrict_hasDim.1 hx) hn)
  comp_dim k n m x y _ hx hy := C.restrict_hasDim.2
    (h.comp_dim k n m x.1 y.1 _ (C.restrict_hasDim.1 hx) (C.restrict_hasDim.1 hy))

/-- Pairs of arrows, with all operations in both places. (Not without identities in general.) -/
def prod : InfCat (X × Y) where
  src n x := (C.src n x.1, D.src n x.2)
  tgt n x := (C.tgt n x.1, D.tgt n x.2)
  comp n x y h := (C.comp n x.1 y.1 (congrArg Prod.fst h), D.comp n x.2 y.2 (congrArg Prod.snd h))
  exists_dim x := by
    obtain ⟨n, a, -⟩ := C.exists_dim x.1
    obtain ⟨m, b, -⟩ := D.exists_dim x.2
    have a₁ := C.src_src_ge x.1 (Nat.le_max_left n m)
    have a₂ := C.tgt_src_ge x.1 (Nat.le_max_left n m)
    have b₁ := D.src_src_ge x.2 (Nat.le_max_right n m)
    have b₂ := D.tgt_src_ge x.2 (Nat.le_max_right n m)
    rw [a] at a₁ a₂; rw [b] at b₁ b₂
    exact ⟨max n m, Prod.ext a₁ b₁, Prod.ext a₂ b₂⟩
  src_src_lt x h := Prod.ext (C.src_src_lt x.1 h) (D.src_src_lt x.2 h)
  src_tgt_lt x h := Prod.ext (C.src_tgt_lt x.1 h) (D.src_tgt_lt x.2 h)
  tgt_src_lt x h := Prod.ext (C.tgt_src_lt x.1 h) (D.tgt_src_lt x.2 h)
  tgt_tgt_lt x h := Prod.ext (C.tgt_tgt_lt x.1 h) (D.tgt_tgt_lt x.2 h)
  src_src_ge x h := Prod.ext (C.src_src_ge x.1 h) (D.src_src_ge x.2 h)
  src_tgt_ge x h := Prod.ext (C.src_tgt_ge x.1 h) (D.src_tgt_ge x.2 h)
  tgt_src_ge x h := Prod.ext (C.tgt_src_ge x.1 h) (D.tgt_src_ge x.2 h)
  tgt_tgt_ge x h := Prod.ext (C.tgt_tgt_ge x.1 h) (D.tgt_tgt_ge x.2 h)
  src_comp_self n x _ := Prod.ext (C.src_comp_self n x.1 _) (D.src_comp_self n x.2 _)
  comp_tgt_self n x _ := Prod.ext (C.comp_tgt_self n x.1 _) (D.comp_tgt_self n x.2 _)
  src_comp n x y _ := Prod.ext (C.src_comp n x.1 y.1 _) (D.src_comp n x.2 y.2 _)
  tgt_comp n x y _ := Prod.ext (C.tgt_comp n x.1 y.1 _) (D.tgt_comp n x.2 y.2 _)
  src_comp_gt x y h hk :=
    let ⟨a, e⟩ := C.src_comp_gt x.1 y.1 (congrArg Prod.fst h) hk
    let ⟨b, f⟩ := D.src_comp_gt x.2 y.2 (congrArg Prod.snd h) hk
    ⟨Prod.ext a b, Prod.ext e f⟩
  tgt_comp_gt x y h hk :=
    let ⟨a, e⟩ := C.tgt_comp_gt x.1 y.1 (congrArg Prod.fst h) hk
    let ⟨b, f⟩ := D.tgt_comp_gt x.2 y.2 (congrArg Prod.snd h) hk
    ⟨Prod.ext a b, Prod.ext e f⟩
  assoc n x y z h₁ h₂ :=
    let ⟨a, b, e⟩ := C.assoc n x.1 y.1 z.1 (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)
    let ⟨a', b', e'⟩ := D.assoc n x.2 y.2 z.2 (congrArg Prod.snd h₁) (congrArg Prod.snd h₂)
    ⟨Prod.ext a a', Prod.ext b b', Prod.ext e e'⟩
  assoc' n x y z h₁ h₂ :=
    let ⟨a, b, e⟩ := C.assoc' n x.1 y.1 z.1 (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)
    let ⟨a', b', e'⟩ := D.assoc' n x.2 y.2 z.2 (congrArg Prod.snd h₁) (congrArg Prod.snd h₂)
    ⟨Prod.ext a a', Prod.ext b b', Prod.ext e e'⟩
  interchange x y z w h₁ h₂ h₃ hk :=
    let ⟨a, b, c, e⟩ := C.interchange x.1 y.1 z.1 w.1 (congrArg Prod.fst h₁)
      (congrArg Prod.fst h₂) (congrArg Prod.fst h₃) hk
    let ⟨a', b', c', e'⟩ := D.interchange x.2 y.2 z.2 w.2 (congrArg Prod.snd h₁)
      (congrArg Prod.snd h₂) (congrArg Prod.snd h₃) hk
    ⟨Prod.ext a a', Prod.ext b b', Prod.ext c c', Prod.ext e e'⟩

variable {C D}

/-- A pair of arrows of the same dimension has that dimension. -/
theorem prod_hasDim {n : Nat} {x : X × Y} (h : C.HasDim n x.1) (h' : D.HasDim n x.2) :
    (C.prod D).HasDim n x :=
  ⟨Prod.ext h.1 h'.1, fun m hm e => h.2 m hm (congrArg Prod.fst e)⟩

end InfCat

/-! ## Categories without identities, and their functors -/

/-- A strict infinity-category without identities ([H1], A.5). -/
structure NUCat where
  carrier : Type u
  str : InfCat carrier
  nonUnital : str.NonUnital

namespace NUCat

/-- Strict functors. They keep the dimension of every arrow, [H1], A.5: "A morphism of non-unital
infinity-categories is a dimension preserving morphism of infinity-categories." -/
@[ext] structure Hom (C D : NUCat.{u}) where
  toFun : C.carrier → D.carrier
  map_src : ∀ n x, toFun (C.str.src n x) = D.str.src n (toFun x)
  map_tgt : ∀ n x, toFun (C.str.tgt n x) = D.str.tgt n (toFun x)
  map_comp : ∀ n x y h, ∃ h', toFun (C.str.comp n x y h) = D.str.comp n (toFun x) (toFun y) h'
  map_dim : ∀ n x, C.str.HasDim n x → D.str.HasDim n (toFun x)

variable {A B C D E : NUCat.{u}}

namespace Hom

/-- The identity functor. -/
def id (C : NUCat.{u}) : Hom C C :=
  ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ h => ⟨h, rfl⟩, fun _ _ h => h⟩

/-- First `f`, then `g`. -/
def comp (f : Hom C D) (g : Hom D E) : Hom C E where
  toFun x := g.toFun (f.toFun x)
  map_src n x := by rw [f.map_src, g.map_src]
  map_tgt n x := by rw [f.map_tgt, g.map_tgt]
  map_comp n x y h := by
    obtain ⟨a, e⟩ := f.map_comp n x y h
    obtain ⟨b, e'⟩ := g.map_comp n _ _ a
    exact ⟨b, by rw [e, e']⟩
  map_dim n x h := g.map_dim n _ (f.map_dim n x h)

theorem comp_toFun (f : Hom C D) (g : Hom D E) (x : C.carrier) :
    (f.comp g).toFun x = g.toFun (f.toFun x) := rfl

theorem id_comp (f : Hom C D) : (id C).comp f = f := rfl
theorem comp_id (f : Hom C D) : f.comp (id D) = f := rfl
theorem comp_assoc (f : Hom A B) (g : Hom B C) (h : Hom C D) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

/-- A functor also reflects the dimension. -/
theorem hasDim_iff (f : Hom C D) {n : Nat} {x : C.carrier} :
    D.str.HasDim n (f.toFun x) ↔ C.str.HasDim n x := by
  refine ⟨fun h => ?_, f.map_dim n x⟩
  obtain ⟨m, hm⟩ := C.str.exists_hasDim x
  rwa [h.unique (f.map_dim m x hm)]

end Hom

/-! ## Spheres and fillings: `∂D_n → D_n` -/

/-- Parallel arrows of dimension `n`: all their ends agree. -/
def Parallel (C : NUCat.{u}) (n : Nat) (s t : C.carrier) : Prop :=
  C.str.HasDim n s ∧ C.str.HasDim n t ∧
    ∀ m, m < n → C.str.src m s = C.str.src m t ∧ C.str.tgt m s = C.str.tgt m t

/-- The functors `∂D_n → C`: nothing for `n = 0`, two parallel arrows of dimension `m` for
`n = m + 1`. -/
def Sphere (C : NUCat.{u}) : Nat → Type u
  | 0 => PUnit
  | m + 1 => {p : C.carrier × C.carrier // C.Parallel m p.1 p.2}

/-- `x` is an arrow of dimension `n` with the ends `σ`: a functor `D_n → C` that extends `σ`. -/
def Fills (C : NUCat.{u}) : (n : Nat) → C.Sphere n → C.carrier → Prop
  | 0, _, x => C.str.HasDim 0 x
  | m + 1, σ, x => C.str.HasDim (m + 1) x ∧ C.str.src m x = σ.1.1 ∧ C.str.tgt m x = σ.1.2

theorem Parallel.map (f : Hom C D) {n : Nat} {s t : C.carrier} (h : C.Parallel n s t) :
    D.Parallel n (f.toFun s) (f.toFun t) :=
  ⟨f.map_dim n s h.1, f.map_dim n t h.2.1, fun m hm => by
    rw [← f.map_src, ← f.map_src, ← f.map_tgt, ← f.map_tgt, (h.2.2 m hm).1, (h.2.2 m hm).2]
    exact ⟨rfl, rfl⟩⟩

/-- The image of a sphere. -/
def Sphere.map (f : Hom C D) : {n : Nat} → C.Sphere n → D.Sphere n
  | 0, _ => PUnit.unit
  | _ + 1, σ => ⟨(f.toFun σ.1.1, f.toFun σ.1.2), σ.2.map f⟩

theorem Sphere.map_comp (f : Hom C D) (g : Hom D E) {n : Nat} (σ : C.Sphere n) :
    σ.map (f.comp g) = (σ.map f).map g := by
  cases n <;> rfl

theorem Fills.hasDim {n : Nat} {σ : C.Sphere n} {x : C.carrier} (h : C.Fills n σ x) :
    C.str.HasDim n x := by
  cases n with
  | zero => exact h
  | succ m => exact h.1

theorem Fills.map (f : Hom C D) {n : Nat} {σ : C.Sphere n} {x : C.carrier} (h : C.Fills n σ x) :
    D.Fills n (σ.map f) (f.toFun x) := by
  cases n with
  | zero => exact f.map_dim 0 x h
  | succ m =>
    exact ⟨f.map_dim _ x h.1, by rw [← f.map_src, h.2.1]; rfl, by rw [← f.map_tgt, h.2.2]; rfl⟩

/-- An arrow has exactly one pair of ends. -/
theorem exists_fills {n : Nat} {x : C.carrier} (h : C.str.HasDim n x) : ∃ σ, C.Fills n σ x := by
  cases n with
  | zero => exact ⟨PUnit.unit, h⟩
  | succ m =>
    have hm := Nat.lt_succ_self m
    refine ⟨⟨(C.str.src m x, C.str.tgt m x), C.nonUnital.src_dim m _ x h hm,
      C.nonUnital.tgt_dim m _ x h hm, fun k hk => ?_⟩, h, rfl, rfl⟩
    exact ⟨(C.str.src_src_lt x hk).trans (C.str.src_tgt_lt x hk).symm,
      (C.str.tgt_src_lt x hk).trans (C.str.tgt_tgt_lt x hk).symm⟩

theorem Fills.unique {n : Nat} {σ τ : C.Sphere n} {x : C.carrier} (h : C.Fills n σ x)
    (h' : C.Fills n τ x) : σ = τ := by
  cases n with
  | zero => rfl
  | succ m =>
    exact Subtype.ext (Prod.ext (h.2.1.symm.trans h'.2.1) (h.2.2.symm.trans h'.2.2))

/-- Two arrows are parallel if and only if they fill the same sphere. -/
theorem parallel_iff {n : Nat} {s t : C.carrier} :
    C.Parallel n s t ↔ ∃ σ, C.Fills n σ s ∧ C.Fills n σ t := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_fills h.1
    refine ⟨σ, hσ, ?_⟩
    cases n with
    | zero => exact h.2.1
    | succ m =>
      have e := h.2.2 m (Nat.lt_succ_self m)
      exact ⟨h.2.1, e.1.symm.trans hσ.2.1, e.2.symm.trans hσ.2.2⟩
  · rintro ⟨σ, h, h'⟩
    refine ⟨h.hasDim, h'.hasDim, fun k hk => ?_⟩
    cases n with
    | zero => exact absurd hk (Nat.not_lt_zero k)
    | succ m =>
      have a := h.2.1.trans h'.2.1.symm
      have b := h.2.2.trans h'.2.2.symm
      rcases Nat.lt_or_ge k m with l | l
      · constructor
        · rw [← C.str.src_src_lt s l, a, C.str.src_src_lt t l]
        · rw [← C.str.tgt_src_lt s l, a, C.str.tgt_src_lt t l]
      · obtain rfl : k = m := Nat.le_antisymm (Nat.le_of_lt_succ hk) l
        exact ⟨a, b⟩

/-! ## Trivial fibrations -/

/-- The right lifting property against `∂D_n → D_n` for all `n` ([H2], text after 6.1.8): an arrow of `D`
whose ends are the image of a sphere of `C` comes from an arrow of `C` with these ends. -/
def TrivFib (p : Hom C D) : Prop :=
  ∀ (n : Nat) (σ : C.Sphere n) (d : D.carrier), D.Fills n (σ.map p) d →
    ∃ c, C.Fills n σ c ∧ p.toFun c = d

theorem TrivFib.id (C : NUCat.{u}) : TrivFib (Hom.id C) := fun n σ d h =>
  ⟨d, by cases n <;> exact h, rfl⟩

theorem TrivFib.comp {p : Hom C D} {q : Hom D E} (hp : TrivFib p) (hq : TrivFib q) :
    TrivFib (p.comp q) := fun n σ d h => by
  rw [Sphere.map_comp] at h
  obtain ⟨c, hc, rfl⟩ := hq n _ d h
  obtain ⟨b, hb, rfl⟩ := hp n σ c hc
  exact ⟨b, hb, rfl⟩

/-- Spheres lift through a trivial fibration. -/
theorem TrivFib.exists_sphere {p : Hom C D} (hp : TrivFib p) :
    ∀ (n : Nat) (σ : D.Sphere n), ∃ τ : C.Sphere n, τ.map p = σ
  | 0, _ => ⟨PUnit.unit, rfl⟩
  | m + 1, σ => by
    obtain ⟨ρ, hs, ht⟩ := parallel_iff.1 σ.2
    obtain ⟨ρ', rfl⟩ := TrivFib.exists_sphere hp m ρ
    obtain ⟨s, hs', es⟩ := hp m ρ' _ hs
    obtain ⟨t, ht', et⟩ := hp m ρ' _ ht
    exact ⟨⟨(s, t), parallel_iff.2 ⟨ρ', hs', ht'⟩⟩, Subtype.ext (Prod.ext es et)⟩

/-- A trivial fibration is onto, in every dimension. -/
theorem TrivFib.surjective {p : Hom C D} (hp : TrivFib p) (d : D.carrier) :
    ∃ c, p.toFun c = d := by
  obtain ⟨n, hn⟩ := D.str.exists_hasDim d
  obtain ⟨σ, hσ⟩ := exists_fills hn
  obtain ⟨τ, rfl⟩ := hp.exists_sphere n σ
  obtain ⟨c, -, e⟩ := hp n τ d hσ
  exact ⟨c, e⟩

/-! ## Pullbacks -/

section Pullback

variable (f : Hom C B) (p : Hom E B)

/-- Both arrows of a pair with the same image have the same dimension. -/
theorem pb_dim {x : C.carrier × E.carrier} (h : f.toFun x.1 = p.toFun x.2) {n : Nat} :
    C.str.HasDim n x.1 ↔ E.str.HasDim n x.2 := by
  rw [← f.hasDim_iff, h, p.hasDim_iff]

/-- The pullback: pairs of arrows with the same image. -/
def pbStr : InfCat {x : C.carrier × E.carrier // f.toFun x.1 = p.toFun x.2} :=
  (C.str.prod E.str).restrict (fun x => f.toFun x.1 = p.toFun x.2)
    (fun n x h => by show f.toFun (C.str.src n x.1) = p.toFun (E.str.src n x.2)
                     rw [f.map_src, p.map_src, h])
    (fun n x h => by show f.toFun (C.str.tgt n x.1) = p.toFun (E.str.tgt n x.2)
                     rw [f.map_tgt, p.map_tgt, h])
    (fun n x y h hx hy => by
      obtain ⟨a, e⟩ := f.map_comp n x.1 y.1 (congrArg Prod.fst h)
      obtain ⟨b, e'⟩ := p.map_comp n x.2 y.2 (congrArg Prod.snd h)
      show f.toFun (C.str.comp n x.1 y.1 _) = p.toFun (E.str.comp n x.2 y.2 _)
      rw [e, e']
      congr 1)

theorem pbStr_hasDim {n : Nat} {x : {x : C.carrier × E.carrier // f.toFun x.1 = p.toFun x.2}} :
    (pbStr f p).HasDim n x ↔ C.str.HasDim n x.1.1 := by
  have h (m : Nat) (hm : C.str.HasDim m x.1.1) : (pbStr f p).HasDim m x :=
    (InfCat.restrict_hasDim _).2 (InfCat.prod_hasDim hm ((pb_dim f p x.2).1 hm))
  refine ⟨fun hn => ?_, h n⟩
  obtain ⟨m, hm⟩ := C.str.exists_hasDim x.1.1
  rwa [hn.unique (h m hm)]

/-- The pullback of `f : C → B` and `p : E → B`. -/
def pb : NUCat.{u} where
  carrier := {x : C.carrier × E.carrier // f.toFun x.1 = p.toFun x.2}
  str := pbStr f p
  nonUnital :=
    { src_dim := fun n m x hx hn => (pbStr_hasDim f p).2
        (C.nonUnital.src_dim n m x.1.1 ((pbStr_hasDim f p).1 hx) hn)
      tgt_dim := fun n m x hx hn => (pbStr_hasDim f p).2
        (C.nonUnital.tgt_dim n m x.1.1 ((pbStr_hasDim f p).1 hx) hn)
      comp_dim := fun k n m x y _ hx hy => (pbStr_hasDim f p).2
        (C.nonUnital.comp_dim k n m x.1.1 y.1.1 _ ((pbStr_hasDim f p).1 hx)
          ((pbStr_hasDim f p).1 hy)) }

/-- The two projections. -/
def pbFst : Hom (pb f p) C :=
  ⟨fun x => x.1.1, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨_, rfl⟩,
   fun _ _ h => (pbStr_hasDim f p).1 h⟩

def pbSnd : Hom (pb f p) E :=
  ⟨fun x => x.1.2, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨_, rfl⟩,
   fun _ x h => (pb_dim f p x.2).1 ((pbStr_hasDim f p).1 h)⟩

theorem pb_square : (pbFst f p).comp f = (pbSnd f p).comp p := Hom.ext (funext fun x => x.2)

variable {f p}

/-- The universal property: existence. -/
def pbLift (a : Hom A C) (b : Hom A E) (h : a.comp f = b.comp p) : Hom A (pb f p) where
  toFun x := ⟨(a.toFun x, b.toFun x), congrFun (congrArg Hom.toFun h) x⟩
  map_src n x := Subtype.ext (Prod.ext (a.map_src n x) (b.map_src n x))
  map_tgt n x := Subtype.ext (Prod.ext (a.map_tgt n x) (b.map_tgt n x))
  map_comp n x y h := by
    obtain ⟨h₁, e₁⟩ := a.map_comp n x y h
    obtain ⟨h₂, e₂⟩ := b.map_comp n x y h
    exact ⟨Subtype.ext (Prod.ext h₁ h₂), Subtype.ext (Prod.ext e₁ e₂)⟩
  map_dim n x hx := (pbStr_hasDim f p).2 (a.map_dim n x hx)

theorem pbLift_fst (a : Hom A C) (b : Hom A E) (h : a.comp f = b.comp p) :
    (pbLift a b h).comp (pbFst f p) = a := rfl

theorem pbLift_snd (a : Hom A C) (b : Hom A E) (h : a.comp f = b.comp p) :
    (pbLift a b h).comp (pbSnd f p) = b := rfl

/-- The universal property: uniqueness. -/
theorem pb_hom_ext {a b : Hom A (pb f p)} (h₁ : a.comp (pbFst f p) = b.comp (pbFst f p))
    (h₂ : a.comp (pbSnd f p) = b.comp (pbSnd f p)) : a = b :=
  Hom.ext (funext fun x => Subtype.ext
    (Prod.ext (congrFun (congrArg Hom.toFun h₁) x) (congrFun (congrArg Hom.toFun h₂) x)))

/-- A pair fills a sphere if both its members do. -/
theorem pb_fills {n : Nat} {σ : (pb f p).Sphere n} {x : (pb f p).carrier}
    (h₁ : C.Fills n (σ.map (pbFst f p)) x.1.1) (h₂ : E.Fills n (σ.map (pbSnd f p)) x.1.2) :
    (pb f p).Fills n σ x := by
  cases n with
  | zero => exact (pbStr_hasDim f p).2 h₁
  | succ m =>
    exact ⟨(pbStr_hasDim f p).2 h₁.1, Subtype.ext (Prod.ext h₁.2.1 h₂.2.1),
      Subtype.ext (Prod.ext h₁.2.2 h₂.2.2)⟩

/-- **Trivial fibrations are stable under pullback.** -/
theorem TrivFib.pullback (hp : TrivFib p) : TrivFib (pbFst f p) := fun n σ d h => by
  have h' := h.map f
  rw [← Sphere.map_comp, pb_square, Sphere.map_comp] at h'
  obtain ⟨e, he, e'⟩ := hp n _ _ h'
  exact ⟨⟨(d, e), e'.symm⟩, pb_fills h he, rfl⟩

end Pullback

/-! ## Free cells -/

/-- `V` is `U` with one cell `x` of dimension `n` with the ends `σ` freely added: the pushout
along `∂D_n → D_n`. -/
structure Attach {U V : NUCat.{u}} (i : Hom U V) (n : Nat) (σ : U.Sphere n) (x : V.carrier) :
    Prop where
  fills : V.Fills n (σ.map i) x
  free : ∀ (D : NUCat.{u}) (f : Hom U D) (d : D.carrier), D.Fills n (σ.map f) d →
    ∃ g : Hom V D, (i.comp g = f ∧ g.toFun x = d) ∧
      ∀ g' : Hom V D, (i.comp g' = f ∧ g'.toFun x = d) → g' = g

/-- **Free cells lift through trivial fibrations.** -/
theorem Attach.lift {U V : NUCat.{u}} {i : Hom U V} {n : Nat} {σ : U.Sphere n} {x : V.carrier}
    (hi : Attach i n σ x) {p : Hom E B} (hp : TrivFib p) (f : Hom U E) (g : Hom V B)
    (h : i.comp g = f.comp p) : ∃ k : Hom V E, i.comp k = f ∧ k.comp p = g := by
  have hx := hi.fills.map g
  rw [← Sphere.map_comp, h] at hx
  have hx' := hx
  rw [Sphere.map_comp] at hx'
  obtain ⟨e, he, e'⟩ := hp n _ _ hx'
  obtain ⟨k, ⟨hk, hkx⟩, -⟩ := hi.free E f e he
  obtain ⟨l, -, hl⟩ := hi.free B (f.comp p) (g.toFun x) hx
  refine ⟨k, hk, ?_⟩
  rw [hl (k.comp p) ⟨by rw [← Hom.comp_assoc, hk], by rw [Hom.comp_toFun, hkx, e']⟩, hl g ⟨h, rfl⟩]

/-- `Attach` for a cell of dimension 0. -/
theorem Attach.zero {U V : NUCat.{u}} {i : Hom U V} {x : V.carrier} (hx : V.str.HasDim 0 x)
    (free : ∀ (D : NUCat.{u}) (f : Hom U D) (d : D.carrier), D.str.HasDim 0 d →
      ∃ g : Hom V D, (i.comp g = f ∧ g.toFun x = d) ∧
        ∀ g' : Hom V D, (i.comp g' = f ∧ g'.toFun x = d) → g' = g) :
    Attach i 0 PUnit.unit x := ⟨hx, free⟩

/-- `Attach` for a cell of dimension `m + 1`, with source `s` and target `t`. -/
theorem Attach.succ {U V : NUCat.{u}} {i : Hom U V} {m : Nat} {s t : U.carrier}
    (h : U.Parallel m s t) {x : V.carrier} (hx : V.str.HasDim (m + 1) x)
    (hs : V.str.src m x = i.toFun s) (ht : V.str.tgt m x = i.toFun t)
    (free : ∀ (D : NUCat.{u}) (f : Hom U D) (d : D.carrier), D.str.HasDim (m + 1) d →
      D.str.src m d = f.toFun s → D.str.tgt m d = f.toFun t →
      ∃ g : Hom V D, (i.comp g = f ∧ g.toFun x = d) ∧
        ∀ g' : Hom V D, (i.comp g' = f ∧ g'.toFun x = d) → g' = g) :
    Attach i (m + 1) ⟨(s, t), h⟩ x :=
  ⟨⟨hx, hs, ht⟩, fun D f d hd => free D f d hd.1 hd.2.1 hd.2.2⟩

/-- Finite polygraphs without identities in the ends of their cells: what arises from the empty
category by freely adding cells, one after the other. -/
inductive FinPoly : NUCat.{u} → Prop
  | empty (U : NUCat.{u}) : (U.carrier → False) → FinPoly U
  | cell {U V : NUCat.{u}} (i : Hom U V) (n : Nat) (σ : U.Sphere n) (x : V.carrier) :
      FinPoly U → Attach i n σ x → FinPoly V

/-- **Finite polygraphs lift through trivial fibrations.** -/
theorem FinPoly.lift {U : NUCat.{u}} (hU : FinPoly U) {p : Hom E B} (hp : TrivFib p)
    (g : Hom U B) : ∃ k : Hom U E, k.comp p = g := by
  induction hU with
  | empty U no =>
    exact ⟨⟨fun x => (no x).elim, fun _ x => (no x).elim, fun _ x => (no x).elim,
      fun _ x => (no x).elim, fun _ x => (no x).elim⟩, Hom.ext (funext fun x => (no x).elim)⟩
  | cell i n σ x _ hi ih =>
    obtain ⟨k, hk⟩ := ih (i.comp g)
    obtain ⟨l, -, hl⟩ := hi.lift hp k g hk.symm
    exact ⟨l, hl⟩

/-! ## Fibrant objects -/

/-- `w` is built from `x` by composing with arrows that come from `U`: `x` occurs in it once. -/
inductive Once {U V : NUCat.{u}} (i : Hom U V) (x : V.carrier) : V.carrier → Prop
  | self : Once i x x
  | left (k : Nat) (w : V.carrier) (a : U.carrier) (h : V.str.tgt k w = V.str.src k (i.toFun a)) :
      Once i x w → Once i x (V.str.comp k w (i.toFun a) h)
  | right (k : Nat) (w : V.carrier) (a : U.carrier) (h : V.str.tgt k (i.toFun a) = V.str.src k w) :
      Once i x w → Once i x (V.str.comp k (i.toFun a) w h)

/-- The generating anodyne maps of [H2], 6.1.1, and their pushouts along functors to finite
polygraphs, by [H2], Lemma 6.1.3: a cell `x` of dimension `n` and a cell `t` of dimension `n + 1`
are added to a finite polygraph, and `x` occurs exactly once in one of the two ends of `t` and not
in the other. The generating maps start from finite polygraphs, because plexes are finite; and a
lifting property passes to pushouts. So nothing is lost by asking for finite ones only. -/
structure Anodyne {U V W : NUCat.{u}} (i : Hom U V) (j : Hom V W) (n : Nat)
    (x : V.carrier) (t : W.carrier) : Prop where
  poly : FinPoly U
  first : ∃ σ, Attach i n σ x
  second : ∃ τ, Attach j (n + 1) τ t
  once : (∃ w a, Once i x w ∧ j.toFun w = W.str.src n t ∧
            j.toFun (i.toFun a) = W.str.tgt n t) ∨
         (∃ w a, Once i x w ∧ j.toFun w = W.str.tgt n t ∧
            j.toFun (i.toFun a) = W.str.src n t)

/-- [H2], 6.1.7 and 6.1.8: a category with weak units and weak inverses, a "Simpson groupoid". -/
def Fibrant (C : NUCat.{u}) : Prop :=
  ∀ (U V W : NUCat.{u}) (i : Hom U V) (j : Hom V W) (n : Nat) (x : V.carrier) (t : W.carrier),
    Anodyne i j n x t → ∀ f : Hom U C, ∃ g : Hom W C, i.comp (j.comp g) = f

/-- **What lies over a fibrant object by a trivial fibration is fibrant.** -/
theorem TrivFib.fibrant {p : Hom E B} (hp : TrivFib p) (hB : Fibrant B) : Fibrant E := by
  intro U V W i j n x t h f
  obtain ⟨g, hg⟩ := hB U V W i j n x t h (f.comp p)
  obtain ⟨σ, hσ⟩ := h.first
  obtain ⟨τ, hτ⟩ := h.second
  obtain ⟨k, hk, hk'⟩ := hσ.lift hp f (j.comp g) hg
  obtain ⟨l, hl, -⟩ := hτ.lift hp k g hk'.symm
  exact ⟨l, by rw [hl, hk]⟩

/-- The pullback of a fibrant object along a trivial fibration is fibrant. -/
theorem fibrant_pb {f : Hom C B} {p : Hom E B} (hp : TrivFib p) (hC : Fibrant C) :
    Fibrant (pb f p) := hp.pullback.fibrant hC

/-! ## Checks that the definitions say something

The terminal category is fibrant; a single point is not, because it has no weak unit. -/

/-- One arrow in each dimension: the arrow `n` has dimension `n`. The terminal category. -/
def one : NUCat.{0} where
  carrier := Nat
  str :=
    { src := fun k n => min k n
      tgt := fun k n => min k n
      comp := fun _ m n _ => max m n
      exists_dim := fun n => ⟨n, by omega, by omega⟩
      src_src_lt := by intros; omega
      src_tgt_lt := by intros; omega
      tgt_src_lt := by intros; omega
      tgt_tgt_lt := by intros; omega
      src_src_ge := by intros; omega
      src_tgt_ge := by intros; omega
      tgt_src_ge := by intros; omega
      tgt_tgt_ge := by intros; omega
      src_comp_self := by intros; omega
      comp_tgt_self := by intros; omega
      src_comp := by intros; omega
      tgt_comp := by intros; omega
      src_comp_gt := by intros; exact ⟨by omega, by omega⟩
      tgt_comp_gt := by intros; exact ⟨by omega, by omega⟩
      assoc := by intros; exact ⟨by omega, by omega, by omega⟩
      assoc' := by intros; exact ⟨by omega, by omega, by omega⟩
      interchange := by intros; exact ⟨by omega, by omega, by omega, by omega⟩ }
  nonUnital :=
    { src_dim := fun n m x h hn => ⟨show min n (min n x) = min n x by omega, fun k hk e => by
        have e : min k (min n x) = min n x := e
        have h₁ : min m x = x := h.1
        have h₂ := h.2 k (by omega)
        exact h₂ (show min k x = x by omega)⟩
      tgt_dim := fun n m x h hn => ⟨show min n (min n x) = min n x by omega, fun k hk e => by
        have e : min k (min n x) = min n x := e
        have h₁ : min m x = x := h.1
        have h₂ := h.2 k (by omega)
        exact h₂ (show min k x = x by omega)⟩
      comp_dim := fun k n m x y h hx hy => ⟨by
          have h₁ : min n x = x := hx.1
          have h₂ : min m y = y := hy.1
          show min (max n m) (max x y) = max x y
          omega, fun l hl e => by
          have e : min l (max x y) = max x y := e
          rcases Nat.lt_or_ge l n with a | a
          · exact hx.2 l a (show min l x = x by omega)
          · exact hy.2 l (by omega) (show min l y = y by omega)⟩ }

theorem one_hasDim {n x : Nat} : one.str.HasDim n x ↔ x = n := by
  constructor
  · rintro ⟨h, h'⟩
    have h : min n x = x := h
    by_cases e : x < n
    · exact absurd (show min x x = x by omega) (h' x e)
    · omega
  · rintro rfl
    exact ⟨show min x x = x by omega, fun m hm (h : min m x = x) => by omega⟩

/-- Every category has exactly one functor to it: the dimension. -/
theorem exists_hom_one (C : NUCat.{0}) : ∃ f : Hom C one, ∀ g : Hom C one, g = f := by
  have h (x : C.carrier) := C.str.exists_hasDim x
  let d (x : C.carrier) : Nat := (h x).choose
  have hd (x) : C.str.HasDim (d x) x := (h x).choose_spec
  have key {n x} (hx : C.str.HasDim n x) : d x = n := (hd x).unique hx
  have ends (e : Nat → C.carrier → C.carrier) (n x)
      (h₁ : n < d x → C.str.HasDim n (e n x)) (h₂ : d x ≤ n → e n x = x) :
      d (e n x) = min n (d x) := by
    rcases Nat.lt_or_ge n (d x) with l | l
    · rw [key (h₁ l)]; omega
    · rw [h₂ l]; omega
  have hs (n x) : d (C.str.src n x) = min n (d x) :=
    ends _ n x (C.nonUnital.src_dim n _ x (hd x)) (hd x).src_ge
  have ht (n x) : d (C.str.tgt n x) = min n (d x) :=
    ends _ n x (C.nonUnital.tgt_dim n _ x (hd x)) (hd x).tgt_ge
  refine ⟨⟨d, hs, ht, fun n x y e => ⟨?_, key (C.nonUnital.comp_dim n _ _ x y e (hd x) (hd y))⟩,
    fun n x hx => one_hasDim.2 (key hx)⟩, fun g => Hom.ext (funext fun x => ?_)⟩
  · show min n (d x) = min n (d y)
    rw [← ht, ← hs, e]
  · exact one_hasDim.1 (g.map_dim _ x (hd x))

/-- It is fibrant. -/
theorem one_fibrant : Fibrant one := fun U V W i j _ _ _ _ f => by
  obtain ⟨g, -⟩ := exists_hom_one W
  obtain ⟨u, hu⟩ := exists_hom_one U
  exact ⟨g, (hu _).trans (hu f).symm⟩

/-- Arrows of dimension 0 only. -/
def discrete (X : Type) : NUCat.{0} where
  carrier := X
  str :=
    { src := fun _ x => x
      tgt := fun _ x => x
      comp := fun _ x _ _ => x
      exists_dim := fun _ => ⟨0, rfl, rfl⟩
      src_src_lt := fun _ _ => rfl
      src_tgt_lt := fun _ _ => rfl
      tgt_src_lt := fun _ _ => rfl
      tgt_tgt_lt := fun _ _ => rfl
      src_src_ge := fun _ _ => rfl
      src_tgt_ge := fun _ _ => rfl
      tgt_src_ge := fun _ _ => rfl
      tgt_tgt_ge := fun _ _ => rfl
      src_comp_self := fun _ _ _ => rfl
      comp_tgt_self := fun _ _ _ => rfl
      src_comp := fun _ _ _ _ => rfl
      tgt_comp := fun _ _ _ h => h
      src_comp_gt := fun _ _ h _ => ⟨h, rfl⟩
      tgt_comp_gt := fun _ _ h _ => ⟨h, rfl⟩
      assoc := fun _ _ _ _ h₁ h₂ => ⟨h₂, h₂.trans h₁, rfl⟩
      assoc' := fun _ _ _ _ h₁ h₂ => ⟨h₁.symm.trans h₂, h₁, rfl⟩
      interchange := fun _ _ _ _ h₁ h₂ h₃ _ => ⟨h₃, h₁.symm.trans (h₃.trans h₂), h₁, rfl⟩ }
  nonUnital :=
    { src_dim := fun _ m _ h hn => (h.2 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hn) rfl).elim
      tgt_dim := fun _ m _ h hn => (h.2 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hn) rfl).elim
      comp_dim := fun _ n m _ _ _ hx hy => by
        have h {l : Nat} {x : X} (hl : ∀ k, k < l → x ≠ x) : l = 0 :=
          Nat.eq_zero_of_not_pos fun h => hl 0 h rfl
        rw [h hx.2, h hy.2]
        exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩ }

theorem discrete_hasDim {X : Type} {n : Nat} {x : X} : (discrete X).str.HasDim n x ↔ n = 0 :=
  ⟨fun h => Nat.eq_zero_of_not_pos fun hn => h.2 0 hn rfl,
    fun h => h ▸ ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩⟩

theorem comp_of_eq {D : NUCat.{u}} {d : D.carrier} (hd : D.str.HasDim 0 d) (n : Nat)
    {e : D.carrier} (he : e = d) (h : D.str.tgt n d = D.str.src n e) : D.str.comp n d e h = d := by
  obtain rfl : e = D.str.tgt n d := he.trans (hd.tgt_ge (Nat.zero_le n)).symm
  exact D.str.comp_tgt_self n d h

/-- Functors from a discrete category are families of arrows of dimension 0. -/
def ofPoints {X : Type} {D : NUCat.{0}} (d : X → D.carrier) (hd : ∀ x, D.str.HasDim 0 (d x)) :
    Hom (discrete X) D where
  toFun := d
  map_src n x := ((hd x).src_ge (Nat.zero_le n)).symm
  map_tgt n x := ((hd x).tgt_ge (Nat.zero_le n)).symm
  map_comp n x y h := by
    obtain rfl : x = y := h
    have e := ((hd x).tgt_ge (Nat.zero_le n)).trans ((hd x).src_ge (Nat.zero_le n)).symm
    exact ⟨e, (comp_of_eq (hd x) n rfl e).symm⟩
  map_dim n x h := by obtain rfl := discrete_hasDim.1 h; exact hd x

/-- The empty category, one point, two points. -/
abbrev empty : NUCat.{0} := discrete Empty
abbrev point : NUCat.{0} := discrete Unit
abbrev two : NUCat.{0} := discrete Bool

/-- A point is the empty category with one cell added. -/
theorem point_finPoly : FinPoly point :=
  .cell (ofPoints (X := Empty) (fun x => x.elim) fun x => x.elim) 0 PUnit.unit ()
    (.empty empty fun x => x.elim) (.zero (discrete_hasDim.2 rfl) fun _ _ d hd =>
      ⟨ofPoints (fun _ => d) fun _ => hd, ⟨Hom.ext (funext fun x => x.elim), rfl⟩,
        fun _ hg => Hom.ext (funext fun _ => hg.2)⟩)

/-- The first of the two points. -/
def first : Hom point two := ofPoints (fun _ => false) fun _ => discrete_hasDim.2 rfl

theorem first_attach : Attach first 0 PUnit.unit true :=
  .zero (discrete_hasDim.2 rfl) fun _ f d hd =>
    ⟨ofPoints (fun b => match b with | false => f.toFun () | true => d) fun b => match b with
        | false => f.map_dim 0 () (discrete_hasDim.2 rfl)
        | true => hd,
      ⟨rfl, rfl⟩, fun _ hg => Hom.ext (funext fun b => match b with
        | false => congrFun (congrArg Hom.toFun hg.1) ()
        | true => hg.2)⟩

/-- The ends of the arrow `none : some false → some true`. -/
def arrowEnd (e : Bool) (n : Nat) : Option Bool → Option Bool
  | some b => some b
  | none => match n with
    | 0 => some e
    | _ + 1 => none

/-- Composition: the ends do nothing. -/
def arrowComp : Option Bool → Option Bool → Option Bool
  | none, _ => none
  | some _, y => y

/-- What can be composed: an arrow with itself in a dimension above 0, a point with itself, and the
arrow with its two ends in dimension 0. -/
theorem arrow_match {n : Nat} {x y : Option Bool} (h : arrowEnd true n x = arrowEnd false n y) :
    x = y ∨ n = 0 ∧ (x = none ∧ y = some true ∨ x = some false ∧ y = none) := by
  cases x <;> cases y <;> cases n <;> simp_all [arrowEnd]

theorem arrowComp_self (x : Option Bool) : arrowComp x x = x := by cases x <;> rfl

theorem arrowComp_assoc (x y z : Option Bool) :
    arrowComp x (arrowComp y z) = arrowComp (arrowComp x y) z := by cases x <;> rfl

theorem arrowComp_src {n : Nat} {x y : Option Bool}
    (h : arrowEnd true n x = arrowEnd false n y) :
    arrowEnd false n (arrowComp x y) = arrowEnd false n x := by
  rcases arrow_match h with rfl | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [arrowComp_self]
  · rfl
  · rfl

theorem arrowComp_tgt {n : Nat} {x y : Option Bool}
    (h : arrowEnd true n x = arrowEnd false n y) :
    arrowEnd true n (arrowComp x y) = arrowEnd true n y := by
  rcases arrow_match h with rfl | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [arrowComp_self]
  · rfl
  · rfl

/-- Above dimension 0 the ends of `x` are `x`. -/
theorem arrowEnd_pos (e : Bool) {n : Nat} (hn : 0 < n) (x : Option Bool) : arrowEnd e n x = x := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n => cases x <;> rfl

/-- The points have dimension 0, the arrow has dimension 1. -/
def arrowDim : Option Bool → Nat
  | none => 1
  | some _ => 0

theorem arrow_dim {n : Nat} {x : Option Bool} :
    (arrowEnd false n x = x ∧ ∀ m, m < n → arrowEnd false m x ≠ x) ↔ n = arrowDim x := by
  constructor
  · rintro ⟨h, h'⟩
    cases x with
    | some b => exact Nat.eq_zero_of_not_pos fun hn => h' 0 hn rfl
    | none =>
      match n with
      | 0 => cases h
      | 1 => rfl
      | n + 2 => exact absurd rfl (h' 1 (by omega))
  · rintro rfl
    cases x with
    | some b => exact ⟨rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    | none =>
      refine ⟨rfl, fun m hm h => ?_⟩
      obtain rfl : m = 0 := Nat.lt_one_iff.1 hm
      cases h

theorem arrowEnd_dim (e : Bool) {n : Nat} {x : Option Bool} (h : n < arrowDim x) :
    n = arrowDim (arrowEnd e n x) := by
  cases x with
  | some b => exact absurd h (Nat.not_lt_zero n)
  | none => obtain rfl : n = 0 := Nat.lt_one_iff.1 h; rfl

theorem arrowComp_dim (x y : Option Bool) :
    max (arrowDim x) (arrowDim y) = arrowDim (arrowComp x y) := by
  cases x <;> cases y <;> rfl

/-- Two points and one arrow between them. -/
def arrow : NUCat.{0} where
  carrier := Option Bool
  str :=
    { src := arrowEnd false
      tgt := arrowEnd true
      comp := fun _ x y _ => arrowComp x y
      exists_dim := fun x => ⟨1, by cases x <;> rfl, by cases x <;> rfl⟩
      src_src_lt := fun {n m} x h => by cases x <;> cases n <;> cases m <;> first | rfl | omega
      src_tgt_lt := fun {n m} x h => by cases x <;> cases n <;> cases m <;> first | rfl | omega
      tgt_src_lt := fun {n m} x h => by cases x <;> cases n <;> cases m <;> first | rfl | omega
      tgt_tgt_lt := fun {n m} x h => by cases x <;> cases n <;> cases m <;> first | rfl | omega
      src_src_ge := fun {n m} x h => by cases x <;> cases n <;> cases m <;> first | rfl | omega
      src_tgt_ge := fun {n m} x h => by cases x <;> cases n <;> cases m <;> first | rfl | omega
      tgt_src_ge := fun {n m} x h => by cases x <;> cases n <;> cases m <;> first | rfl | omega
      tgt_tgt_ge := fun {n m} x h => by cases x <;> cases n <;> cases m <;> first | rfl | omega
      src_comp_self := fun n x h => by cases x <;> cases n <;> rfl
      comp_tgt_self := fun n x h => by cases x <;> cases n <;> rfl
      src_comp := fun _ _ _ h => arrowComp_src h
      tgt_comp := fun _ _ _ h => arrowComp_tgt h
      src_comp_gt := fun {_ k} x y h hk => by
        have e := arrowEnd_pos false (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)
        exact ⟨by rw [e, e]; exact h, by rw [e, e, e]⟩
      tgt_comp_gt := fun {_ k} x y h hk => by
        have e := arrowEnd_pos true (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)
        exact ⟨by rw [e, e]; exact h, by rw [e, e, e]⟩
      assoc := fun _ x y z h₁ h₂ =>
        have h₃ := h₂.trans (arrowComp_src h₁)
        ⟨h₃, (arrowComp_tgt h₃).trans h₁, arrowComp_assoc x y z⟩
      assoc' := fun _ x y z h₁ h₂ =>
        have h₃ := (arrowComp_tgt h₁).symm.trans h₂
        ⟨h₃, h₁.trans (arrowComp_src h₃).symm, (arrowComp_assoc x y z).symm⟩
      interchange := fun x y z w h₁ h₂ h₃ hk => by
        have h0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
        have hn := Nat.ne_of_gt h0
        obtain rfl := (arrow_match h₁).resolve_right fun h => hn h.1
        obtain rfl := (arrow_match h₂).resolve_right fun h => hn h.1
        rw [arrowComp_self, arrowComp_self] at h₃
        exact ⟨h₃, h₃, (arrowEnd_pos true h0 _).trans (arrowEnd_pos false h0 _).symm, by
          rw [arrowComp_self, arrowComp_self, arrowComp_self]⟩ }
  nonUnital :=
    { src_dim := fun _ _ _ h hn => arrow_dim.2 (arrowEnd_dim false (arrow_dim.1 h ▸ hn))
      tgt_dim := fun _ _ _ h hn => arrow_dim.2 (arrowEnd_dim true (arrow_dim.1 h ▸ hn))
      comp_dim := fun _ _ _ x y _ hx hy => arrow_dim.2 (by
        rw [arrow_dim.1 hx, arrow_dim.1 hy]; exact arrowComp_dim x y) }

theorem arrow_hasDim {n : Nat} {x : Option Bool} : arrow.str.HasDim n x ↔ n = arrowDim x :=
  arrow_dim

/-- The two ends of the arrow. -/
def ends : Hom two arrow := ofPoints some fun _ => arrow_hasDim.2 rfl

theorem two_parallel : two.Parallel 0 false true :=
  ⟨discrete_hasDim.2 rfl, discrete_hasDim.2 rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩

theorem ends_attach : Attach ends 1 ⟨(false, true), two_parallel⟩ none := by
  refine .succ two_parallel (arrow_hasDim.2 rfl) rfl rfl fun D f d hd hs ht => ?_
  have h0 (b) : D.str.HasDim 0 (f.toFun b) := f.map_dim 0 b (discrete_hasDim.2 rfl)
  let g : Option Bool → D.carrier
    | none => d
    | some b => f.toFun b
  have gs (n) (x : Option Bool) : g (arrowEnd false n x) = D.str.src n (g x) := by
    cases x with
    | some b => exact ((h0 b).src_ge (Nat.zero_le n)).symm
    | none => cases n with
      | zero => exact hs.symm
      | succ n => exact (hd.src_ge (Nat.succ_le_succ (Nat.zero_le n))).symm
  have gt (n) (x : Option Bool) : g (arrowEnd true n x) = D.str.tgt n (g x) := by
    cases x with
    | some b => exact ((h0 b).tgt_ge (Nat.zero_le n)).symm
    | none => cases n with
      | zero => exact ht.symm
      | succ n => exact (hd.tgt_ge (Nat.succ_le_succ (Nat.zero_le n))).symm
  have right (n) (e e' : D.carrier) (he : e' = D.str.tgt n e) (h) : D.str.comp n e e' h = e := by
    subst he; exact D.str.comp_tgt_self n e h
  have left (n) (e e' : D.carrier) (he : e = D.str.src n e') (h) : D.str.comp n e e' h = e' := by
    subst he; exact D.str.src_comp_self n e' h
  refine ⟨⟨g, gs, gt, fun n x y h => ?_, fun n x h => ?_⟩, ⟨rfl, rfl⟩,
    fun g' hg => Hom.ext (funext fun x => match x with
      | none => hg.2
      | some b => congrFun (congrArg Hom.toFun hg.1) b)⟩
  · have e : D.str.tgt n (g x) = D.str.src n (g y) :=
      (gt n x).symm.trans ((congrArg g h).trans (gs n y))
    refine ⟨e, ?_⟩
    rcases arrow_match h with rfl | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine (congrArg g (arrowComp_self x)).trans (right n _ _ ?_ e).symm
      cases x with
      | some b => exact ((h0 b).tgt_ge (Nat.zero_le n)).symm
      | none => cases n with
        | zero => cases h
        | succ n => exact (hd.tgt_ge (Nat.succ_le_succ (Nat.zero_le n))).symm
    · exact (right 0 d _ ht.symm e).symm
    · exact (left 0 _ d hs.symm e).symm
  · obtain rfl := arrow_hasDim.1 h
    cases x with
    | some b => exact h0 b
    | none => exact hd

/-- **There are generating anodyne maps**: a point becomes the source of a new arrow. -/
theorem anodyne_arrow : Anodyne first ends 0 true none where
  poly := point_finPoly
  first := ⟨_, first_attach⟩
  second := ⟨_, ends_attach⟩
  once := .inr ⟨true, (), .self, rfl, rfl⟩

/-- **A point without a weak unit is not fibrant.** -/
theorem point_not_fibrant : ¬ Fibrant point := fun h => by
  obtain ⟨g, -⟩ := h _ _ _ _ _ _ _ _ anodyne_arrow (Hom.id point)
  exact absurd (discrete_hasDim.1 (g.map_dim 1 none (arrow_hasDim.2 rfl))) (by omega)

end NUCat

end Simpson

#print axioms Simpson.NUCat.fibrant_pb
#print axioms Simpson.NUCat.TrivFib.surjective
#print axioms Simpson.NUCat.FinPoly.lift
#print axioms Simpson.NUCat.one_fibrant
#print axioms Simpson.NUCat.point_not_fibrant
