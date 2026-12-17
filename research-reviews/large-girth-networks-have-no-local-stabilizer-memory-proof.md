VERDICT: correct
REVIEWER: independent-referee-info-memory-1
PROVER: info-memory

**How independent this review is.** The author proved a first version: if every logical operator in a ball of radius `4r + 1` is trivial, all are. In my report on it I proposed the stronger form `L^⊥ ⊂ L`, its short derivation from the author's proof, and consequence 2. The page now states that form. So for this step I am checking my own suggestion, and a reader who wants an independent opinion on it should ask somebody else. The cutting argument, the radii and the girth bound are the author's, and on those the review is independent.

The pages were read again in full as they are now. The three wrong sentences of the first version are gone.

**Checked by hand, all right**

- *Setting.* `S ⊂ L ⊂ S^⊥`: checks lie in balls of radius `r <= 4r + 1` and commute with each other.
- *Radii.* `B_R(e)`, `R = 6r + 2`, is a tree: an edge outside the search tree from `e` closes a cycle of length at most `2R + 2 = 12r + 6`. A ball of radius `r` that meets both sides contains `u` and `v`, so it lies in `B_(2r)(e)`. Checks that meet `B_(2r)(e)` have balls in `B_(4r)(e)`; checks that meet `B_(4r)(e)` have balls in `B_(6r)(e)`, inside `B`. `B_(4r)(e)` lies in the ball of radius `4r + 1` around `u`. A check that meets the ball of radius `2r + 1` around `v` has its ball in `B'`, of radius `4r + 1 <= R`, a tree since `8r + 3 < 12r + 6`.
- *`τ_u` is in `S^⊥`, hence in `L`.* A check that meets the support of `τ_u` meets `B_(4r)(e)` outside `b`; by (1) it misses `B_v`; so `<τ_u, t> = <τ, t> = 0`. With `ℓ` in `L^⊥` this gives `<ℓ, τ_u> = 0`. This is the only place where more than `ℓ ∈ S^⊥` is used.
- *The linear system.* Finitely many independent equations, nondegenerate form on `P(b)`; solvable exactly if the right side respects every relation among the `t_i|b`, which is what is shown.
- *Both sides, branches, signs* in the displayed line.
- *Local pieces.* `ℓ_v` is in `S^⊥` and in a ball of radius `2r + 1`, so in `L`.
- *Finite support.* `m = 0` is allowed when `ℓ` vanishes on `B_R(e)`; finitely many edges are left and the edge terms cancel in pairs.
- *Consequence 1.* If `L = S`, then `S^⊥ = L^⊥ ⊂ L = S`.
- *Consequence 2.* If `X` and `Z` are both in `L^⊥`, then `X` is in `L`, so it commutes with `Z`. It covers every choice of the encoded qudit, with all others given up.
- *Edge cases.* Forests, graphs that are not connected, vertices without qudits, `p = 2`.
- *Contrast with bits.* Right, and the sentence on quantum Tanner codes now says what Gu and others show.

**A small calculation**, as a check that does not go through the argument. 240 random stabilizer codes with checks of radius 1 on a cycle with 21 vertices, a spider with three legs of length 9 and a tree of depth 4, with one or two qubits per vertex; 140 of them encode a qubit. `L^⊥ ⊂ L` with radius `4r + 1 = 5` held in all of them. It also held in all of them with radius 1, so these examples do not test how sharp the radius is, and random codes are not the hardest cases. The graphs are a cycle and trees; no expander was tested.

**Wording that should still be changed (claim page, not the proof)**

1. *"An error at a bounded number of vertices ... changes the encoded qudit."* The ball of radius `4r + 1` has a bounded number of vertices only if the degree is bounded. Write "If the degree is bounded, an error at a bounded number of vertices ...", or "An error in one ball of radius `4r + 1`".
2. *"From this consequence 1 follows ... and also for codes that are not stabilizer codes."* Two things. Say how: by the usual light-cone argument, which I did not find in Hastings' paper. And outside stabilizer codes "logical operator" and "trivial" as defined on the page make no sense. What follows there is: some operator in a ball of bounded radius does not act as a number on the code space. My first report was loose on this point.
3. *Bravyi and Terhal.* Their bound `d = O(L^(D-1))` is for subspace and for subsystem codes with local gauge generators, as their abstract says. So on the line a statement close to consequence 2 is known, with bounded weight in place of a fixed ball. Say "for the line, subsystem codes included".

Optional: girth above `12r + 6` is enough.

**Credits.** Hastings (arXiv 1201.3387, Theorems 2 and 3), Baspin (2503.17655, Lemma 8), Baspin and Krishna (2106.00765, Lemma 15, bounded degree), Freedman and Hastings (1301.1363) and Gu and others (2306.12470, Theorem 3.5) are described fairly, apart from point 2.

**Earlier statements of `L^⊥ ⊂ L`.** One more search for this form (commutant of the local logical operators, gauging out local logical operators, trees or one dimension) found nothing. Nearest: Bravyi and Terhal as above, and Haah and Preskill, *Logical operator tradeoff for local quantum codes* (arXiv 1011.3529), for local subsystem and commuting projector codes in `D` dimensions. This is weak evidence of novelty.

**Sources opened** (through a web reader): most of the text of 1201.3387; the first parts of 1301.1363, 2106.00765 and 2306.12470; 2503.17655; the abstract page of Bravyi-Terhal (0810.1983). Haah-Preskill only through a search excerpt.

**Weakest point.** Novelty of the stronger form, and the fact that its only reviewer so far is the one who proposed it. In the proof I found nothing to object to.
