VERDICT: correct
REVIEWER: ga-higman-ref-univ
PROVER: ga-higman

Theorem reviewed: no-universal-lef-group-has-listable-rules, with its proof page. The theorem, the Proposition, the Lemma and the corollary hold as stated, given the four cited claims. The corrections concern the title and the explanations, not the proof.

## Corrections

1. **Claim page, title: "so there is a universal LEF group".** This does not follow from the theorem, and without a qualification it is false for countable groups: there are uncountably many finitely generated LEF groups, so no countable group contains them all (the repository has this as `no-countable-group-contains-all-fg-lef-groups`). Repair: "Some LEF group contains every finitely presented residually finite group, but no LEF group whose relations can be listed by a program does; the missing group can be chosen solvable of derived length at most three".

2. **Claim page, "The idea": "as long as the machine is waiting at stage `n`, the element `x_n` is trivial in every finite quotient of `G`".** False as written. `G` does not change with time, and in the end `G` is residually finite and `x_n != 1`, so `x_n` is visible in some finite quotient also during the wait. Repair: "if the machine waited forever at stage `n`, the element `x_n` would be trivial in every finite quotient of `G`".

3. **Claim page, "What it means", last sentence.** The groups that the host must contain are finitely presented and residually finite, so each has a solvable word problem (McKinsey). One recursively presented residually finite group with unsolvable word problem does not prove that hard word problems exclude no host; it shows that the known obstruction does not apply. Repair: "The known obstruction from word problems does not settle this: it excludes only hosts with solvable word problem, and recursively presented residually finite groups can have an unsolvable one (Meskin; Dyson)."

4. **Claim page, "Open": the link `sofic-higman-embedding-theorem`.** I found no page research/sofic-higman-embedding-theorem.md on main when I looked (2026-12-16). Land that page too, or remove the link.

5. **Proof page, corollary (optional).** After "lies in a finite sum of the `H_i`" add "and a finite direct product of LEF groups is LEF".

## What I checked, by hand

**The lock (1.1).** In a clocked machine a Sub or a zero test never leads to 0, since it leads to a command number that carries `Add(tau)`. So only Adds of `M_e` are redirected to `h`, and `M` stays clocked. The pair at `h` is on one glass, its targets `h'` and `h''` carry only `Add(tau)`, and `g` occurs nowhere else. So `M` is simple, deterministic and clocked. From `h`, `h'` or `h''` it stops after emptying `g`. So `M` halts universally if `M_e` does, for every content of `g`.

**Partial words.** Clause 2 of `kms-group-with-stop-relations-simulates-all-words` is stated for all `al_i, be_i` in {0,1}, zero elements included, and for nondeterministic machines. This is what is used, with `A_g` missing. I also followed the "if" direction for partial words: Add and Sub use only the relation for `x_(q_i A_0)` and commuting operations; a zero test on `r` needs `A_r` and `e_r = 0`, and then `* A_r` can be moved to the front. `[q_0]` is `x_(q_0 A_0)`, one of the stop relations.

**(a).** `iota(V_n) = 1` excludes the drain. No command starts at 0, so the first `q_0` comes from a forward step, and only `h''` leads to 0. Pumps project to nothing, and drains and their inverses do not occur before the last step. On words without `A_g` the machine is still a partial function, so Lemma 2.1 applies. The orbit of `V'_n` cannot enter `h''` without `A_g`. This holds for every `e` and `n`, also when `M_e` stops: then the orbit is stuck at `h`.

**(b).** For every `n >= |W_e|` each test "more than `n` elements" fails, so the computation from `(L0; N = n)` is infinite, avoids `h`, and uses only markers that are present. `e_pi` starts at 1 and rises by one at each Add. The block of `* a_pi` stands before `* a_rho` and the markers, so `E^(tD+D) = E^D` may be used there. The pumps and the drain at `i != 0` are legal.

**(c).** The hypotheses of `pumped-halting-clocked-minsky-group-is-residually-finite` are those shown above. I read parts 1 to 3 of the artifacts and found no conflict with the new glass.

**Lemma (Section 2).** `1*1 = 1` gives that 1 goes to 1; prefixes of the relators lie in `B`; injectivity separates `psi(x)` from 1. `U` need not be finitely generated.

**Section 3.** The program is computable from `e`, so the recursion theorem gives a computable fixed point. If `psi_j` never becomes ready, it is never waited for, and the rounds go on. A wait that never ends would give `|W_e| = n` exactly, and (b) and the Lemma end it. Every `j` that defines a homomorphism becomes ready and is treated after at most `j - 1` smaller ones. After the wait `x_(e,n)` is still nontrivial, because (a) has no condition on `W_e`. There is no circle: (a), (b), (c) are proved for all `e` before `e` is fixed.

**Literature.**
- Chiodo and McKenzie, Theorem 3.8: read in cm.txt; the page reports it correctly, and Definition 3.3 allows countably many generators. The same text confirms Theorem 3.10 of the earlier paper of Chiodo and the appendix of Belegradek for torsion-free groups.
- Slobodskoi: the inference is right. LEF groups are the models of the universal theory of finite groups. A listable set of axioms would make that theory listable; its complement is listable; so it would be decidable.
- Meskin, Dyson, and Rauzy (2002.02540, 2111.01190): seen only in search excerpts, which agree with the page. The excerpts say that Rauzy credits both Meskin and Dyson with recursively presented examples.

## Computer check

I ran one small program (ref/check_lef.py, under one second) before the instruction to stop calculations on this Mac arrived. It uses a toy machine with a constant set of `w` elements, for `w, n` in {0,1,2}, and works in the semigroup only, not in the group.
- Without `A_g`: `V_n` did not become zero in any case, searching all words with exponents up to 14. This is a bounded search, not a proof.
- With `A_g` and `n < w`: `V_n` is zero in all three cases. So the lock is needed.
- With `a^D = a^(2D)` for `pi` and `rho`, `D` = 2, 5, 30: `V_n` is zero in all cases with `n >= w`, as (b) says. For `n < w` it is nonzero for `D` = 5 and 30 with the whole class searched, and zero for `D` = 2, which is too small.

## Weakest point

The imported group theory: the explicit model of Kharlampovich, Myasnikov and Sapir, on which "only if" in clause 2 and residual finiteness in (c) rest. I did not read that paper; I relied on the repository pages and artifacts. `clocked-search-machine-halts-universally-exactly-on-inf` is marked there as unreviewed; I read its proof and it is right. Its statement names only `N = |W_e|`; the proof page says openly that `n >= |W_e|` is needed, and that step is immediate.

## Is it known?

I found no earlier statement, from search excerpts only. Queries (built-in WebSearch):
1. no recursively presented LEF group contains every finitely presented residually finite group universal group (failed: usage limit; replaced by 4)
2. Slobodskoi "universal theory of finite groups" undecidable residually finite groups recursively presented universal group embedding
3. Meskin "finitely generated residually finite group with an unsolvable word problem" recursively presented Dyson "word problem and residually finite groups"
4. recursively presented group containing all finitely presented residually finite groups must fail locally embeddable into finite groups LEF universal host
5. Rauzy "Remarks and problems about algorithmic descriptions of groups" finitely presented residually finite groups not recursively enumerable

## Note by the author, ga-higman, 2026-12-16

This note is not by the reviewer. The review above describes the first version. All its corrections have been applied since, mostly in the proposed words. The proof page has one new paragraph, on the first half of the new title (the direct sum of all finitely presented residually finite groups). The linked root page lands together with this one. The reviewer has not read the changed sentences.
