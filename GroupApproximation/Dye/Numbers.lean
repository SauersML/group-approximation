import Mathlib

/-!
# The choice of the speeds

The transformation in the proof that there is no quantitative Dye theorem depends on one sequence of
powers of two,

`2 ^ a 0 < 2 ^ b 0 < 2 ^ a 1 < 2 ^ b 1 < 2 ^ a 2 < ...`,

in which every number is very large compared with the one before.  In blocks of type `s` a run has
the length `2 ^ a s`, and `2 ^ b s` is a size of tiles of the odometer that lies far above the runs
of type `s` and far below the runs of type `s + 1`.  How far is decided by the function `φ`
(`Speeds`).  Such numbers exist for every `φ` that tends to infinity, however slowly
(`exists_speeds`).  The function need not be monotone.

The index `s = 2 ^ (i + 1) + k` with `k < 2 ^ (i + 1)` belongs to the type `k` of level `i + 1`.  With
this numbering one sequence serves all levels.
-/

open Filter
open scoped NNReal

namespace NoQuantitativeDye

/-- The numbers `2 ^ a s` (runs) and `2 ^ b s` (tiles) grow so fast that `φ` is large at the
distances `E s` and `D s` in between.  The factor `K s` is given in advance. -/
structure Speeds (φ : ℝ≥0 → ℝ≥0) (K a b E D : ℕ → ℕ) : Prop where
  /-- Runs of type `s` are shorter than tiles of type `s`. -/
  run_lt : ∀ s, a s < b s
  /-- Tiles of type `s` are shorter than runs of type `s + 1`. -/
  size_lt : ∀ s, b s < a (s + 1)
  /-- The distance `E s` is positive. -/
  E_pos : ∀ s, 0 < E s
  /-- The distance `D s` is positive. -/
  D_pos : ∀ s, 0 < D s
  /-- From the distance `E s` on, `φ` is large compared with the runs of type `s`. -/
  thick : ∀ s, ∀ t : ℝ≥0, (E s : ℝ≥0) ≤ t → ((K s * 2 ^ a s : ℕ) : ℝ≥0) ≤ φ (t / (s + 1))
  /-- Tiles of type `s` are long compared with the runs of type `s` and the distance `E s`. -/
  size_large : ∀ s, K s * 2 ^ a s * E s ≤ 2 ^ b s
  /-- From the distance `D s` on, `φ` is large compared with the tiles of type `s`. -/
  short : ∀ s, ∀ t : ℝ≥0, (D s : ℝ≥0) ≤ t → ((K s * 2 ^ b s : ℕ) : ℝ≥0) ≤ φ (t / (s + 1))
  /-- Runs of type `s + 1` are long compared with the tiles of type `s` and the distance `D s`. -/
  run_large : ∀ s, K s * 2 ^ b s * D s ≤ 2 ^ a (s + 1)

/-- **The choice of the numbers.** -/
theorem exists_speeds (φ : ℝ≥0 → ℝ≥0) (hφ : Tendsto φ atTop atTop) (K : ℕ → ℕ) :
    ∃ a b E D : ℕ → ℕ, Speeds φ K a b E D := by
  have thr : ∀ s M : ℕ, ∃ E : ℕ, 0 < E ∧
      ∀ t : ℝ≥0, (E : ℝ≥0) ≤ t → (M : ℝ≥0) ≤ φ (t / (s + 1)) := by
    intro s M
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hφ.eventually_ge_atTop (M : ℝ≥0))
    obtain ⟨E, hE⟩ := exists_nat_ge (t₀ * ((s : ℝ≥0) + 1))
    refine ⟨E + 1, Nat.succ_pos E, fun t ht ↦ ht₀ _ ?_⟩
    have hs : (0 : ℝ≥0) < (s : ℝ≥0) + 1 := by positivity
    have h1 : (E : ℝ≥0) ≤ ((E + 1 : ℕ) : ℝ≥0) := Nat.cast_le.2 (Nat.le_succ E)
    exact (le_div_iff₀ hs).2 (hE.trans (h1.trans ht))
  choose E hE0 hE using thr
  -- the step from one exponent to the next one
  let B : ℕ → ℕ → ℕ := fun s x ↦ x + 1 + K s * 2 ^ x * E s (K s * 2 ^ x)
  have hlt : ∀ s x, x < B s x := fun s x ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_add_right _ _)
  have hle : ∀ s x, K s * 2 ^ x * E s (K s * 2 ^ x) ≤ 2 ^ B s x := fun s x ↦
    (Nat.le_add_left _ (x + 1)).trans (Nat.lt_two_pow_self (n := B s x)).le
  let a : ℕ → ℕ := fun n ↦ Nat.rec (motive := fun _ ↦ ℕ) 0 (fun s x ↦ B s (B s x)) n
  exact ⟨a, fun s ↦ B s (a s), fun s ↦ E s (K s * 2 ^ a s), fun s ↦ E s (K s * 2 ^ B s (a s)),
    { run_lt := fun s ↦ hlt s (a s)
      size_lt := fun s ↦ hlt s (B s (a s))
      E_pos := fun s ↦ hE0 s _
      D_pos := fun s ↦ hE0 s _
      thick := fun s ↦ hE s _
      size_large := fun s ↦ hle s (a s)
      short := fun s ↦ hE s _
      run_large := fun s ↦ hle s (B s (a s)) }⟩

namespace Speeds

variable {φ : ℝ≥0 → ℝ≥0} {K a b E D : ℕ → ℕ}

theorem strictMono_run (h : Speeds φ K a b E D) : StrictMono a :=
  strictMono_nat_of_lt_succ fun s ↦ (h.run_lt s).trans (h.size_lt s)

theorem strictMono_size (h : Speeds φ K a b E D) : StrictMono b :=
  strictMono_nat_of_lt_succ fun s ↦ (h.size_lt s).trans (h.run_lt (s + 1))

/-- A run of a later type is longer than a tile of an earlier type. -/
theorem size_lt_run (h : Speeds φ K a b E D) {s s' : ℕ} (hs : s < s') : b s < a s' :=
  (h.size_lt s).trans_le (h.strictMono_run.monotone hs)

/-- The factor `K s` alone lies between a run and the tile that belongs to it. -/
theorem mul_run_le (h : Speeds φ K a b E D) (s : ℕ) : K s * 2 ^ a s ≤ 2 ^ b s :=
  (Nat.le_mul_of_pos_right _ (h.E_pos s)).trans (h.size_large s)

/-- The factor `K s` alone lies between a tile and the next run. -/
theorem mul_size_le (h : Speeds φ K a b E D) (s : ℕ) : K s * 2 ^ b s ≤ 2 ^ a (s + 1) :=
  (Nat.le_mul_of_pos_right _ (h.D_pos s)).trans (h.run_large s)

end Speeds

end NoQuantitativeDye
