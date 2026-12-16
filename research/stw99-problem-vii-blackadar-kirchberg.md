---
rg: 2
id: stw99-problem-vii-blackadar-kirchberg
kind: claim
title: Every separable nuclear stably finite C*-algebra is quasidiagonal (STW Problem VII, Blackadar--Kirchberg)
root: true
refuted_by: [blackadar-kirchberg-counterexample-exists]
distinct_from:
  kun-thom-wreath-stably-finite: that establishes stable finiteness of one group algebra; this asks whether stable finiteness forces quasidiagonality across all separable nuclear algebras.
  non-hyperlinear-group: that asks for a group whose von Neumann algebra escapes R^ω; this is the nuclear quasidiagonality question, whose non-nuclear analogue is already refuted by MIP*=RE.
artifacts:
  - GroupApproximation/Manuscript/NinetyNineProblems/StablyFinite.lean
  - research/artifacts/nuclear-99-problems-ingestion-2026-08-27.md
---

**Status here, 2026-12-16: open.** For simple algebras with the UCT the answer is yes: Tikuisis, White and Winter, [arXiv 1509.08318](https://arxiv.org/abs/1509.08318), Corollary B. For unital simple algebras without the UCT, the answer yes is Theorem 1.3 of Huaxin Lin, [*C\*-algebras of Essentially Tracially Rank One*](https://arxiv.org/abs/2610.14711), arXiv 2610.14711, 10 October 2026. We could not follow one step of the proof in version 1 (Theorem 10.9, the use of Lemma 10.3), so we do not count this theorem as established here; it may well be true.

**Problem VII of Schafhauser--Tikuisis--White, *Nuclear C\*-algebras: 99 problems*, arXiv:2506.10902 (v2, addenda through April 2026)** (Blackadar--Kirchberg, Math. Ann. 307 (1997),
Question 7.3.1).  Is every separable nuclear stably finite C\*-algebra
quasidiagonal?

(Question number corrected 2026-09-12 from 7.3.2.  Gabe arXiv:1804.08095v2,
Moutzouris arXiv:2112.03224v3 and Brown--Dadarlat arXiv:math/0008182 all cite
"[BK97], Question 7.3.1"; the 1997 paper itself was not reread.)

Context recorded by STW: the non-nuclear version is false.  MIP\*=RE
(Ji--Natarajan--Vidick--Wright--Yuen) gives a separably acting II₁ factor `M`
not embeddable in `R^ω`; a strongly dense separable C\*-subalgebra of `M` with
unique trace is stably finite but not `Q^ω`-embeddable, hence not MF and not
quasidiagonal.  So the problem is genuinely about nuclearity.

Special cases: Problem IX(1) (faithful trace) and, for group algebras, the
Rosenberg conjecture, now Tikuisis--White--Winter's Theorem C.  Faithful
traces force stable finiteness, so this problem implies IX(1)
(`stw99-vii-implies-ix1`).

A new positive permanence class is recorded in
`stw07-surjective-pullbacks-preserve-nuclear-qd-finiteness`.  A pullback of
two separable nuclear quasidiagonal algebras is again separable, nuclear, and
quasidiagonal whenever one structure map is surjective, and is therefore
stably finite.  The coordinate embedding into the direct sum carries
quasidiagonality, while the surjection supplies the extension used for
nuclearity.  Iterating gives finite recursive pullbacks, and the leaves may
mix traceless solved pieces with faithful-trace UCT pieces.  This is not
general extension permanence: the second coordinate is essential to norm
detection.

There is also a quotient-separation theorem with no finite ideal-lattice
hypothesis.  `stw07-primitive-mf-traces-force-quasidiagonality` proves that
faithful MF traces on all primitive quotients pull back to a jointly faithful
family on `A`; finite direct sums of their matrix coordinates then make `A`
MF.  Hence a separable unital nuclear algebra is quasidiagonal whenever all
of its primitive quotients carry faithful traces and satisfy the UCT.  This
fibrewise trace hypothesis is stronger than stable finiteness of `A`; no
false quotient permanence for stable finiteness or faithful traces is used.

## Attempts

* *Earlier wording of this page (16 December 2026), replaced on the same day:* "For unital simple algebras the answer is yes, without the UCT (`simple-nuclear-algebras-with-trace-are-quasidiagonal`), by Huaxin Lin, [*C\*-algebras of Essentially Tracially Rank One*](https://arxiv.org/abs/2610.14711), arXiv 2610.14711, 10 October 2026, Theorem 1.3. The same holds for simple algebras `A` such that `A ⊗ K` contains a nonzero projection. Open: algebras that are not simple, and simple algebras without projections in `A ⊗ K`."
The problem is OPEN; no route establishes it.  The attack lines so far are the
positive permanence classes above and the following.

**Extension case and the K_0-Hahn--Banach property (2026-09-11).**  The
special case `blackadar-kirchberg-for-uct-quotient-extensions` (route
`bk-uct-extensions-from-problem-vii`) is equivalent, through
`brown-dadarlat-qd-extensions-and-k0-hahn-banach`, to the universal
K_0-Hahn--Banach property.  That property now splits into three parts:
- killing classes that change sign on quasidiagonal traces is established
  (`stw07-sign-changing-qd-trace-values-kill-class`);
- a singular class is never strictly one-signed on all traces
  (`stw07-singular-classes-change-sign-or-sit-on-boundary`);
- classes that vanish on a trace with a UCT kernel quotient seeing them
  rationally are killed (`stw07-quotient-trace-zero-nontorsion-class-is-killed`).

But `stw07-trace-invisible-classes-carry-hahn-banach` shows that stabilized
unitization makes every class trace-invisible, so the property is exactly a
question about trace-invisible classes.

On the negative side, the negation root
`blackadar-kirchberg-counterexample-exists` has the explicit mechanism
`stw07-qd-trace-positive-class-kills-qd-extension`.  Any algebra feeding it
must carry a nonquasidiagonal trace and a non-UCT nuclear quotient
(`stw07-trace-obstruction-forces-nonqd-trace-and-non-uct`).

**Spectral reductions (2026-09-12, lane ex-blackadar-kirchberg; lane proofs, not
externally reviewed).**
- Quotients never detect a counterexample.
  `stw07-separating-qd-quotients-force-quasidiagonality`: a separating family of
  quasidiagonal quotients forces quasidiagonality.  So every algebra has a
  largest quasidiagonal quotient, and C(X)-algebras with quasidiagonal fibres are
  quasidiagonal.
- Compact-free ideals are invisible.  `bk-no-compact-open-ideals-are-qd-invisible`:
  an extension of a nuclear quasidiagonal algebra by an exact ideal whose
  primitive spectrum has no compact open subset is quasidiagonal, with no UCT
  hypothesis.  This extends Brown--Dadarlat Proposition 4.2 via Gabe's
  embedding into the cone over `O_2`.  Consequently Problem VII is equivalent to
  its case `A = J_1 + J_2` with both ideals compact-free: it is a gluing problem.
- `stw07-qd-radical-criterion-compact-open`: a nuclear algebra is
  quasidiagonal iff its quasidiagonal radical is compact-free.
  `bk-counterexample-trichotomy-via-qd-radical` sorts counterexamples into
  QD-perfect, descending, and glued along a nonzero Ext class.  The glued ones
  refute the UCT-quotient extension case or produce a non-UCT algebra.
- `bk-primitive-quotients-qd-or-traceless-force-qd`: if every primitive quotient
  is quasidiagonal or traceless, the algebra is quasidiagonal.  So the problem
  holds for `T_1` primitive spectra with UCT primitive quotients, e.g.
  continuous fields with simple UCT fibres including Kirchberg fibres.  Its
  `T_1` case is equivalent to the simple case (`bk-t1-primitive-spectrum-case`).

**Exhaustion and index-twist obstruction (2026-09-17, lane sw-045; lane proof,
not externally reviewed).**  `bk-unkilled-classes-diverge-past-index-shifts`:
suppose a singular class is not killed.  Then along every nested QD exhaustion
of every essential representation its rank values are eventually monotone and
tend to infinity, and they are `o(k_n)` when the class is trace-invisible.  A
Cuntz-pair (KK(A,C)) twist shifts them only by a constant integer.  An
unkilled class is uniformly positive on a finite window, so almost-invariant
subspaces converging strongly to `1` also have divergent values, nested or not.
So exhaustion constructions, index twists and trace realisation cannot kill it.
Killing subspaces must escape every exhaustion stage at a uniform angle and
cancel at a scale strictly between `1` and `k_n`.

**Groups of unitaries (2026-12-16; not reviewed, not continued).** `unitary-groups-in-stably-finite-nuclear-algebras` says why groups without matrix models do not directly give a counterexample.

Lean statement: `NinetyNineProblems.ProblemVIIStatement`
(`GroupApproximation/Manuscript/NinetyNineProblems/StablyFinite.lean`).
