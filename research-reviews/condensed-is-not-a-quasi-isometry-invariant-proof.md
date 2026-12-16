VERDICT: correct
REVIEWER: ga-logic-condensed-ref-1
PROVER: ga-logic

**The mathematics is right, but the theorem is not new.** The question was answered in March 2026, in print, with the same answer:

O. Kharlampovich, A. Miasnikov, D. Osin, *On the first-order genus of wreath products and their central extensions*, arXiv:2603.15864, J. Algebra 707 (Dec 2026), 256-292. According to the search excerpts, Corollary 1.7 says that being condensed is not invariant under quasi-isometry. Theorem 1.5 gives a condensed central extension of Z^2 wr Z by a group with two elements, and Z^2 wr Z is metabelian, so it is not condensed. I read only search excerpts, not the paper (my rules allow WebSearch only). Somebody must open it before anything is said about novelty.

## What I checked, step by step

**Section 1.** Recomputed by hand; the matrix identities also by script.
- `d e12(r) d^-1 = e12(tr)`, `d e23(s) d^-1 = e23(t^-1 s)`, `e13` commutes with `d`. So `a, b, d` generate Gamma and `e13(R)` is central.
- `z_k` is the image of `e13(t^k)`, and it is not 1 exactly if `k in X`. The third derived group is trivial.
- (1.1) A word is 1 in `G_X` exactly if its value is `e13(r)` with no exponent of `r` in `X`. For a fixed word this is a clopen condition on `X`. Injective, because `X` can be read off from the relations `z_k = 1`.
- (1.2) Conjugation by `diag(t^n,1,1)` takes the subgroup for `X` to the subgroup for `X+n` and fixes `b, d`. Correct.
- (1.3) Correct. The new markings lie in `[G_X]`, differ from the old one by (1.1), and converge to it. So `[G_X]` is not discrete.

**Section 2.** `n = 2^(2j+1)`: `X+n` and `X` agree on all `k` with `|k| < n`, and differ at `2n`. The point `k = 0` is treated correctly. `G_X = G_Y/<z_2>` with a kernel of order 2, so the two groups are quasi-isometric.

**Section 3.**
- There are 12 conditions (6 + 6), and all hold for `(a,b,d)`.
- (3.1): in N, `(r,s,u)(r',s',u') = (r+r', s+s', u+u'+rs')`, so the commutator is `rs' - r's = rs' + r's`. Correct.
- Step 1: the commutator of `a'` with its `d'^i`-conjugate is `(t^i + t^-i) r1 s1`, for `e = 1` and `e = -1`. The coefficient at `k` is `h_(k-i) + h_(k+i)`. With `k` odd, `i = 1` makes all even coefficients equal, and `i = 2` gives `h_m = h_(m+4)` for odd `m`. Finite support forces `h = 0`. `R` is a domain. Correct.
- Step 2: the kernel of `G_Y -> Z` is generated modulo C by the conjugates `d'^i a' d'^-i`, `d'^i b' d'^-i`. So the statement about additive generation is right. The other two combinations (`r1 = r2 = 0`, `s1 = s2 = 0`) are impossible. Cases I and II are complete. I recomputed the four formulas for `a'_i`, `b'_j` and formula (3.2) in both cases.
- Step 3: five consecutive numbers contain one that is 2 mod 4, and the only one in Y is 2. 0 and 6 are not in Y. So `J = {1,...,5}` and `(q,f) = (0,1)` or `(6,-1)`. The second is excluded by `z_10 = 1`. Correct. By script: for `|q| <= 5000` only `(0,1)` passes.
- Step 4: the normal form exists and is unique in `G_Y`, so the presentation is right. The new triple satisfies all relations. F is onto. It is injective on `G_Y/N`, on `N/C` and on C, so it is injective. In Case II, `f = 1` means `e = -1`, and then the exponents are `m+i` and `n+j` as written.

**What goes wrong for X in place of Y.** Exactly Step 3.
- Steps 1 and 2 use only that all odd numbers are in the set, so they hold for X. Step 4 works for every set once `q = 0, f = 1`.
- In Step 3 the number 2 is an anchor that never occurs again. X has no anchor. The triple `(a_n, b, d)` with `n = 2^(2j+1)` generates `G_X` and has `z'_k = z_(k+n)`. It agrees with `(a,b,d)` on every `z_k` with `|k| < n`, but not at `k = n`. So no finite list of conditions of type (ii) can force `q = 0`.
- By script: among `|q| <= 5000`, 1670 pairs `(q,f)` agree with X on `[-5,5]`, 418 on `[-20,20]`, 106 on `[-100,100]`. Only `(0,1)` and `(0,-1)` agree far out. For Y only `(0,1)` is left each time.
- So the proof fails for X where it must fail.

**Source (arXiv:2004.07479, TeX).**
- Definition: "a finitely generated group G is condensed if [G] is non-discrete". The statement here says "no isolated point". By Corollary 6.1 this is the same.
- Corollary 6.1: "For every finitely generated group G, the isomorphism class [G] is either discrete or has no isolated points." Cited correctly.
- Question in Section 7: the quotation is word for word.

## Errors and gaps

No error in the proof. One place needs a better sentence.

1. *Section 3, the bracket "It is enough to look at generating triples ... `x = 1` is an open condition".* This is too quick. A neighbourhood must exclude nontrivial extra generators in ALL later places at once, which is infinitely many conditions. In the topology of normal subgroups of the free group of infinite rank this fails: there, every neighbourhood of a marking contains longer markings of the same group (Osin gives such an example with Z, just after his Proposition 3.9, where he notes that the two topologies differ). The claim is true in the topology that Osin uses. Repair: "The space of marked groups is the topological union of the spaces of n-generated marked groups, and each of these is open and closed in it (Osin, Section 3.3). So it is enough to look at generating triples."

Small places:
- Section 1: say once that `e13(R)` is also fixed by `d` because the first and third entries of `d` are equal. This is the reason why it is central.
- Section 3, Structure: "conjugation by elements of N is trivial on N/C" holds because N/C is abelian. Fine.
- "Osin's question": the text should no longer call it open.

## A much shorter proof (my own remark, please check)

Section 3 can be avoided. Let `phi_X : R -> F_2` be the additive map with `phi_X(t^k) = 1` exactly if `k in X`. Let `H_X = Gamma / e13(ker phi_X)`.
- (1.1), (1.2), (1.3) hold for `H_X` with the same proofs. So `H_X` is condensed for the set X of Section 2.
- The centre part `e13(R)/e13(ker phi_X)` has two elements. The quotient by it is `Gamma/e13(R)`, which is `(Z/2)^2 wr Z`. This group is metabelian.
- By Osin's Proposition 6.2(a), finitely generated abelian-by-nilpotent groups are not condensed.
So `H_X` is condensed, and its quotient by a central subgroup of order 2 is not. From the excerpts, this seems to be close to the way of Kharlampovich, Miasnikov and Osin, with Z^2 in place of (Z/2)^2.

What may remain of the present proof: a non-condensed group for which this is shown by hand, with an explicit list of 12 conditions, and a pair in which the QUOTIENT is condensed and the extension is not. I do not know whether that direction is in the paper.

Also: `G_X` is center-by-metabelian. Osin asked in arXiv:2009.08046 whether condensed center-by-metabelian groups exist. Section 6 of arXiv:2603.15864 is about this too, so it is not new either.

## Searches (WebSearch only)

1. condensed groups Osin space of marked groups quasi-isometry invariant
2. condensed finitely generated group elementary equivalence isolated points isomorphism class marked groups
3. "condensed groups" finitely generated "marked groups" Osin zero-one law open question answered arXiv
4. condensed groups quasi-isometry invariance group theory paper 2024 2025 2026
5. condensed groups center-by-metabelian marked groups isomorphism relation smooth
6. condensed group finite index subgroup commensurability space of marked groups perfect isomorphism class
7. first-order genus finitely generated groups elementarily equivalent condensed center-by-metabelian groups arXiv 2603.15864
8. arXiv 2603.15864 condensed groups quasi-isometry elementary equivalence question of Osin
9. Kharlampovich Miasnikov Osin first-order genus wreath products "condensed" invariant under elementary equivalence Corollary 1.7 quasi-isometry
10. "first-order genus" wreath products central extensions abstract condensed groups quasi-isometric

Result: quasi-isometry is answered (no) in arXiv:2603.15864. For elementary equivalence I found no answer. The excerpts of the same paper do not show one, but I have not read it.

## Not checked, and notes

- The full text of arXiv:2603.15864.
- The proof of Osin's Proposition 6.2(a), used only in my shorter proof.
- I also saw the two small scripts `fix1.py`, `fix2.py` in this folder. They show that an earlier version had 14 conditions. This did not enter my check.
- Several of my shell lines were longer than 80 characters. They only read files.
- Script: `ref1_check.py` in this folder (finite checks; the proof does not depend on it).

---

**Afterwards (author).** The repair is made: the sentence about generating triples now says that the space of marked groups is the topological union of open and closed pieces. The author opened arXiv:2603.15864: it answers the question about quasi-isometry with no, and the claim page says so. It does not answer the question about elementary equivalence.
