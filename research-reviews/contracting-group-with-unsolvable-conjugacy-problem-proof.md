VERDICT: correct
REVIEWER: ga-cite-groups-readers-24a-24b
PROVER: ga-cite-groups

Two readers, each told to break the proof. Reader 24a had Part 1 and Part 3, reader 24b had Part 2, Part 3 and the claim page. Their texts follow unchanged. The first two were written for the version before the last changes; line numbers, `N_j` and the "limit values" of the old section 1.4 refer to it. The third text is about the changed parts, the fourth about Part 4, which was added later. The points on wording were taken over. Paths and program names are those of the working folder; the programs are not in this repository.

# Reader 24a, first reading (Part 1)

Scope of the verdict: Part 1 (1.1 to 1.4, Theorem 1) and the deduction in Part 3, *given* Theorem 2.
I did not read Part 2 as a referee. I found no error in the proof. Wording points are listed separately.

## 1. What I recomputed by hand

**Conventions, (0), (1.1).** `((vw)^g)^h = v^(gh) w^((g@v)(h@v^g))`, so (0) is right.
`g^(-1) kappa g : u f w -> u^(g^-1) f w -> u^(g^-1) f^(kappa(u^(g^-1))) w -> u f^(kappa(u^(g^-1))) w`. This is (1.1).
So `kappa_b^g` has value `b` at `u` iff `u = (o^k)^g`: the ray `xi^g`. Right.

**H = K G.** `K` is normalized by `G` and contains `B`; `G` acts faithfully on `A^*` and functions act trivially there. So the product is semidirect. `K` is locally finite, as written (needs `B` finite).

**Self-similar over A + F.** Section of `kappa` at `a` is `u -> kappa(au)`; sections at letters of `F` are trivial for `kappa` and for `g`. Generators have sections in `H`, and (0) does the rest.

**Contracting, all elements, all deep words.** Functions fix `A^*`, so for `v in A^*` we get `(kappa g)@v = (kappa@v)(g@v)` and `kappa@v = prod (kappa_i@v)`, with no moved word in between. For `|v| = k' >= k` only one of the finitely many different rays can pass through `v`. The remaining ray is `xi^n`, `n = g_i@(o^k')`, because `v = (o^k')^(g_i)`. The case `c = 1` is included in (1.2). Words with a letter in `F` have section 1, which is in (1.2) because `1 in N`. `k` depends on `h`, the finite set does not. Right.

**1.3.** The stabilizer of `o^j` in `<g>` is `<g^(N_j)>`; these are decreasing, and the stabilizer of `xi` is their intersection. So the orbit of `xi` is finite iff `N_j` is bounded. (1.3) is right for every `g`.

**The Lemma.**
- (a) `g^m`, `m = N_j`, fixes `o^j` and moves `o^(j+1)`; the two rays share exactly `o^0..o^j`. The commutator is trivial wherever one factor is trivial. Right.
- (b) `S_i` lives on `j_i < j <= j_(i+1)`; the numbers `N_j` are equal there (both ends checked, also `j_0 = -1`). Exactly one `t` in `0..M_i-1` hits each word of the orbit. Different `S_i` and `T_r` live on different levels, so the order of the factors does not matter up to level `k`. All factors are in `K`.
- Special cases: `k = 0` (no jumps, `M = N_0 = 1`, `phi_0 = kappa_a`): right. No jumps (`N_j = 1`): `phi = kappa_a`: right. Jumps next to each other (adding machine, every `j` is a jump): each `S_i` lives on one level: right. Orbit of size 1: right.
- (c) If `N_k` is the orbit size, there are no jumps from `k` on, and the last product is right on all levels.

**Item 3.** `phi_k -> phi` in the automorphism group of `(A+F)^*`, the closure is a group, (1.3) is exact. Right.

## 2. The infinite orbit, computed before comparing

Let `h = kappa d` be any element of `H` with `h^(-1) g kappa_b h = g kappa_(b')`. Then `d` commutes with `g`, and
`(g^(-1) kappa g)^(-1) kappa_b kappa` is the ray function with value `b'` on `xi^(d^(-1))`. This is the page's equation; `d` is arbitrary in the centralizer and need not fix or keep the orbit of `xi`.

I then solved it completely at a **finite** level `n`, where nothing is assumed about limits. Let `L = N_n`, and `f_i` the value of `kappa` at `(o^n)^(g^i)`, `i mod L`.
- If `(o^n)^(d^(-1))` is not in the `<g>`-orbit of `o^n`: going once around gives `b = 1`, impossible for `b != b'`.
- If it is the point `i = 0`: `f` is constant `= p` with `p^(-1) b p = b'`, so `p != 1`.
- If it is a point `e != 0`: `f = p` on one arc and `q = b^(-1) p` on the other, with `p^(-1) b p = b'`. If `p = 1` or `q = 1` then `b' = b`. So `p != 1` and `q != 1`.

So in all cases **`kappa` is nontrivial at every one of the `N_n` words of the orbit of `o^n`**. A product of `r` ray functions is nontrivial at no more than `r` words of length `n`. So a conjugator needs at least `N_n` ray functions, for every `n`, and there is none if `N_n` is unbounded.

This is a second proof of the negative half, without limit values. It agrees with 1.4. The page's telescoping is also right: the product from `-m` to `m` is `f_(-m-1)^(-1) b f_m`, both ends are 1 for large `m`, and the right side is `b'` or `1`. In (1.4) all three lines are right.

*Attempted counterexample.* `z` on `{0,1}`, `B = A_5`, `o = 0`; also `g = z^2` with `d = z`, where `d` moves `xi` off the `<g>`-orbit. By the computation above neither works, and the program found none.

## 3. Is Theorem 1 exactly what is proved?

Yes, with "finite alphabet" understood. Which hypothesis is used where:

| hypothesis | used in |
|---|---|
| `A` finite | everywhere (finite `N_j`, meaning of contracting); not said in the theorem |
| `G` faithful on `A^*` | `K` meets `G` trivially; automatic from the definition of `G` |
| `G` contracting, finitely generated | item 1 only. Items 2 and 3 hold for every group `G` of automorphisms of `A^*` |
| `B` finite | item 1 |
| `B` perfect | only Lemma (a), so only the positive half of item 2, and item 3 |
| `B` nontrivial | not needed; without it item 2 is empty |
| `G` infinite; orbit of `xi` under `G` infinite | not needed; the finite cases are covered |

"Perfect" cannot be dropped from item 2. Take `B = S_3`, `G = Z/2` swapping the first letter of words over `{0,1}`, `o = 0`, `g` the generator, `b, b'` the two 3-cycles. The orbit of `xi` has 2 points. For `kappa in K` let `f`, `f_0`, `f_1` be its values at the empty word, at `0^j` and at `1 0^(j-1)`. Then `sign f = sign f_0 sign f_1` for all of `K`. A conjugator needs `f` odd (at the empty word) and `sign f_0 = sign f_1` (on the orbit). Contradiction. So `gb`, `gb'` are not conjugate, although the orbit is finite. The program confirms it by listing all of `H`.

**Part 3.** Given Theorem 2 it is right: `A_5` is perfect, its 3-cycles are one class of 20 elements, and `n -> s x y^(2^n) b` is a computable map to words in the generators of `H`.

**Remarks on the claim page that I could check:**
- "Wreath products with infinite orbits and non-commuting lamps are not residually finite": right. A normal subgroup of finite index contains an element of `G` that moves a given point `omega` of an infinite orbit. So modulo it two different lamps are equal, they commute, and `[B, B]` at `omega` dies.
- "`H` maps onto such a wreath product": right, by the limit values (1.4) (restricted product over the orbit `xi^G`).
- "`H` is amenable iff `G` is": right, `K` is locally finite.
- `<z, A_5>` is generated by a bounded automaton: right.

## 4. Errors in the proof

None found.

## 5. Wording (no mathematics changes)

1. **Claim page, line 10, definition of contracting.** "all but finitely many of its sections are in `N`" can be read as a statement on the *set* of sections. Then it is empty for every finite-state element. Proposal: "*contracting* if there is a finite set `N` in `G` such that for every `g in G` we have `g@v in N` for all but finitely many words `v`." The `N` in `G` also makes (1.2) a subset of `H` without a further word.
2. **Claim page, Theorem 1.** Say "over the finite alphabet `A`".
3. **Claim page, Theorem 1, item 3.** `g, b, b'` are introduced only inside item 2. Proposal: "For all such `g, b, b'` the elements `gb` and `gb'` are conjugate in the closure of `H` ...".
4. **Claim page, Status, line 44.** "on 1554 elements of small groups" does not match the proof page: these are 1554 *words* in six automorphisms, compared on words of length at most 7 only. So this is the truncated Lemma (also for infinite orbits), not the finite-orbit half as an identity in `H`. Proposal: "A program has tested the Lemma on all words of length at most 7, for 1554 words in six automorphisms of the binary tree".
5. **Proof page, title.** "conjugating gb to gb' *needs* a function that is constant on the g-orbits" is not literally right. There are other conjugators, `kappa d` with `d` moving `o^k` inside its orbit, and `kappa` with two values `p`, `b^(-1) p` on two arcs. Proposal: "... *is done by* a function that is constant on the g-orbits of all o^k".
6. **Proof page, 1.3.** `N` is a finite set and `N_j` an orbit size. Another letter for the orbit sizes would help.
7. **Optional.** One sentence after the theorem: "`G` contracting is used only for item 1, `B` perfect only for the 'if' in item 2 and for item 3." And the `S_3` example above shows that "perfect" is needed.
8. **Optional.** The finite form in section 2 above is stronger than 1.4 (a number of ray functions at least `N_n` at each level) and can be tested by machine.

## 6. The program

`W/r1/t2.py`, run with `python3 -S`: 1.6 s, 24 MB, all assertions hold. (`t.py` is a first version; one negative control in it was empty by my mistake, `t2.py` replaces it. `patch.py` makes `t2.py` from `t.py`.)
Elements of `H` are words in the generators, acting letter by letter on the tree over `A + F`. "Exact" means decided on the whole infinite tree, by closing the word under sections.

1. (1.1) and `h = kappa g`: 6200 values, five choices of `(G, o)` (adding machine and Grigorchuk's group with both letters, Basilica group).
2. Contraction of `H`: adding machine and Grigorchuk's group, `B = A_5`, `o = 0` and `o = 1`. The set (1.2) has 534, 534, 890, 595 different elements and is closed under sections (exact). In each case all sections of 90 test words (60 random of length up to 69, 30 with long powers) are in it from some level at most 7 on (exact, letters of `F` included).
3. Finite orbit: 56 cases in Grigorchuk's group and the Basilica group, orbit sizes 1 to 16. The Lemma's `phi_k`, built as a word from the page's recipe, conjugates `gb` to `gb'` **exactly in H**. As controls, `kappa_a` alone and `phi_(k-1)` fail in all 36 cases with orbit larger than 1.
4. Adding machine, `g = z, z^2, z^3, z^(-1)`: `phi_k` conjugates on levels up to `k` (`k = 0..4`) and fails at most three levels deeper.
5. Infinite orbit, finite form: for one random pair `b, b'` at each level, *all* solutions `kappa d` of the equation on the orbit of `o^n`, `d` any element of the level-`n` quotient of `G` commuting with `g` there. Cases `z, z^2, z^3` for `n <= 5`, and `ab, ab^(-1), ba` in the Basilica group for `n <= 3`. In every solution `kappa` is nontrivial at every point of the orbit. The same holds for `ab^2`, which has a finite orbit.
6. `g = z`, one pair `b, b'`: products of `r` rays times `z^e`, on levels 0 to 2. `r = 1, 2`: all cases; `r = 3`: a random part (84672 cases). None gets beyond `2^level <= r`.
7. 4000 random `h` in `<z, A_5>`: none conjugates `zb` to `zb'` (exact).
8. The `S_3` example: `K` has 108 elements, no conjugator in `H`.

Items 5 to 7 are evidence, not proof. The proof of the infinite half is by hand (1.4, and section 2 here).

## 7. What I could not check

- Theorem 2 (Part 2), which the corollary needs. Without it only Theorem 1 stands.
- The text of Question 1.2(i) and its definitions, and all statements on the literature (including logarithmic space for the word problem). No network was allowed.
- The author's `check_h.py`; I have not seen it.

# Reader 24b (Part 2, Part 3, claim page)

Scope: Part 2 (2.1 to 2.4), Part 3, and the claim page. Line numbers are those of the two files as of 2026-12-16 09:45. "Proof" is the `-proof.md` file, "page" is the claim page.

I found no error in the mathematics of Part 2 and Part 3. I found two sentences on the page that should be changed because they are wrong as written (W1, W2), and some smaller points of wording.

## A. Errors in the proof

None found.

## B. Wording that is wrong as it stands

**W1. Page, line 10, definition of contracting.** "for every `g in G` all but finitely many of its sections are in `N`". Read literally this is empty for every automaton group: an element of such a group has only finitely many different sections, so the condition holds with `N` empty. What is meant, and what 1.2 and 2.3 prove, is a condition on words. Proposed: "if there is a finite set `N` such that for every `g in G` the section `g@v` is in `N` for all but finitely many words `v`."

**W2. Page, line 35, on arXiv:1712.07408.** "This is right for the large groups just named" says too much. Bondarenko, Bondarenko, Sidki and Zapata decide conjugacy of contracting automorphisms in Aut(T) and in the finite-state group only if the orbit-signalizers are finite. Without this condition they state no decision result. The condition is not automatic: their own examples section has a contracting automorphism (`b_1`) with infinite orbit-signalizer. Proposed: "What that paper decides is conjugacy in the group of all bounded automorphisms, and, for contracting automorphisms with finite orbit-signalizers, conjugacy in the group of all (or all finite-state) automorphisms. It does not decide conjugacy inside a contracting group."

## C. Smaller wording

- **W3. Proof, line 136.** "if one of its factors is stopped at every letter" can be read as one and the same factor. Proposed: "or if at every letter at least one of its factors is stopped".
- **W4. Proof, line 136, a shorter argument.** The case "If not, then |m| + |n| >= 3" never occurs. If all factors pass at one letter, then the factors `x, x^(-1)` alternate in sign, because `x` passes only at `e_x = 0` and makes it 1, and `x^(-1)` passes only at `e_x = 1` and makes it 0. So `|m| <= 1` and `|n| <= 1`, hence `|m| + |n| <= 2`, which is smaller than the number of factors (at least 3). `W` is then equal in `G` to a product of at most four factors. The written argument is right, but this one is shorter. My program agrees: the second case occurs 0 times.
- **W5. Proof, line 108.** A reader who knows that two-counter machines cannot compute `2^n` from `n` will stop here. One sentence helps: "Here `n` is the code of the input, for example `n = 2^k`; if the set of all halting `n` were recursive, so would be the set of halting `k`." Add a reference for Minsky's theorem (it is Proposition 2.2(2) in the source of Bartholdi and Mitrofanov, by my count of its environments).
- **W6. Page, line 26.** "as hard as the halting problem" needs a universal machine, while 2.1 only fixes a machine with a non-recursive halting set. Proposed for 2.1: "We fix a universal one, so this set is as hard as the halting problem."
- **W7. Proof, line 158.** "at most 4 elements" can be "exactly 4 elements".
- **W8. Page, line 42, a limit worth stating.** Every element of `H` maps `A` to `A` and `F` to `F`, so `H` is not transitive on the levels of its tree. The question does not ask for transitivity, so the answer stands, but a reader will want to know. Proposed: "`H` is not transitive on the levels of the tree; we do not know an example that is."
- **W9. Page, line 37.** Luder writes that the gap in Matthews's theorem is also mentioned by Miasnikov, Vassileva and Weiss (2019). It is fair to add this.

## D. What I checked, and how

**2.1, by hand.** "Add 1 to i" is type 3 and then type 10 at a second counter that is at least 1, so its zero branch is never taken; "add 1 to j" is type 3 and then type 9 in the same way. Types 9 and 10 are "test, else subtract". So all instructions of the usual two-counter machines are there. The halting set in `n` is not recursive for one fixed machine: start with the code of an input in the second counter and 0 in the first, and use the argument in W5. Borders: `i = 0` is `x^1`, `j = 0` is `y^1`, and the odd exponent is what the gates of type 9 and 10 detect.

**2.2, by hand and by program.** Each gate is a permutation, and whether a generator passes can be read off from the new state of the gate, so the chain with "stopped: later gates unchanged" is a permutation of `A`. For `x` and `y` I traced `x^(-1) y^(-1) x y` through the toggle bits and all 11 machine letters. It fixes every letter, and each section is 1 or exactly `[x, y]`. Induction on the level gives `[x, y] = 1`.

*Comparison with Sections 3.3 and 3.4 of the paper.* The tables for `x`, `y`, type 3 and type 9, the filter gates and the toggle gates agree entry by entry. Type 10 is given in the paper only by "roles of x and y switched", and the page does the same. Differences:
- the paper's list `s_1, ..., s_l` of filter gates includes the halting state only implicitly; the page names the gate of `z`;
- the paper writes the action of a state of another type on the letters `3_l` with the arguments in the wrong order, `Phi(t, 3_l) = (3_l, t)`; the page has the intended rule;
- the paper says "the same naturally applies to instructions of type IX" where it must be X.

None of these affects the page.

**2.3, by hand and by program.** With inverses: `t^(-1)` passes the gate of `t` only from bit 1 and leaves 0; every other generator, of either sign and including `z`, passes only at bit 0 and leaves it. So a state can only be the last factor and an inverse state only the first. The length bound: cut a shortest word of length `L` into `floor(L/5)` blocks of five and a rest, replace each block by an equal product whose sections at letters have length at most 4, and use (0). This gives `L - floor(L/5)` at every letter. So the length falls strictly while it is at least 5, and it never grows afterwards. All sections at sufficiently long words lie in the finite set of elements of length at most 4. This is the definition as corrected in W1.

**2.4, by hand and by program.** I recomputed the filter, toggle and machine gates for all three types, with `m = 1`, `m` even, `n = 1`, `n` even, and for `z`. The necessary conditions (r even; r/2 even; r/4 divisible by 3) and the sections are as stated. Step to infinity: `w_C^r` fixes `ooo...` if and only if `r = 12 r'` and `w_(C')^(r')` fixes `ooo...`. If the machine halts after `k` steps, the orbit has `4 * 12^k` elements. If it never halts, the orbit has at least `12^k` elements for every `k`.

**Part 3.** One fixed `G`, `o`, `B`, one fixed finite generating set, and fixed `s, x, y, b, b'`. The word `s x y^(2^n) b` has length `2^n + 2` plus the length of `b`, and it is computable from `n`. A decision procedure for conjugacy in `H` would decide halting. Solvability does not depend on the finite generating set. I read Part 1 only once, as far as Part 3 uses it, and saw no error; it is the other reader's part.

**The page on the literature, from the sources in `k/`.**
- Šunić and Ventura: Question 1.2(i) is quoted correctly and asks for no transitivity. They say themselves that their groups contain free nonabelian subgroups and that contracting groups do not. The list of positive results matches their introduction.
- Bartholdi and Mitrofanov: fair. For contracting groups they state only the version where the transducer is part of the input (Theorem C and its nuclear form, for the order and for the orbit of `a^infinity`). The version with one fixed group (Theorem B'') is stated for the order problem in automata groups, without "contracting".
- Bondarenko and others: line 34 is correct. They do not decide conjugacy inside a given contracting group. For line 35 see W2.
- arXiv:1712.07408: both quoted phrases are in the introduction. The erratum in the folder mentions conjugacy only in its reference list.
- Luder: correct. Her lemma on orbit order in the section on necessity is the wreath product form of item 2, for every nonabelian lamp group.
- "Not residually finite" for wreath products with an infinite orbit and noncommuting lamps: I proved it for myself. A normal subgroup of finite index contains an element that moves the lamp, so the two noncommuting lamp elements commute in every finite quotient.

## E. My programs (`n24/r2/t.py`, `n24/r2/u.py`; about 0.3 s for `t.py`)

`t.py` is written from the text of 2.2, not from the author's code. The machine has five states and `z`: `a: 3 -> c`; `b: 9 -> a | d`; `c: 10 -> z | c`; `d: 3 -> e`; `e: 10 -> a | d`. The alphabet has 5632 letters.
- All 8 generators are permutations. `[x, y]` fixes all letters, with section 1 at 5624 letters and `[x, y]` at 8.
- All 810000 reduced words of length 5 in the generators and inverses: 288 of them pass everywhere at some letter (392 if the machine gate is ignored). All of these have the form of 2.3 and become shorter after `x^m y^n`.
- The bound `L - floor(L/5)` holds on 12 random words at all letters.
- 150 configurations (all states and `z`, `0 <= i, j <= 4`): orbit of `o` of size 12, or 4 for `z`; the section is the next configuration, or 1 for `z`.
- `w^12` on `o u` against the next word on `u`: equal for 200 random `u` of length 6.
- Orbit sizes of `o^k`, by direct action on words. Start `(b,0,0)`, which halts after 4 steps and uses all three types: 12, 144, 1728, 20736, 82944, 82944. Start `(b,1,0)`, which never halts (`d, e` repeat and `i` grows) and uses all three types: 12, 144, 1728, 20736, 248832. Three further starts agree too.

`u.py` puts six deliberate errors into the table. Five are caught. The sixth, removing `[s']` from `s` at `9_3`, is not caught and cannot matter: on the orbit of `o`, `s` never meets the letter `9_3`.

I also ran the author's `nucleus.py` with `3 400` and `9 60`. It reports nuclei of 9 and 13 elements for `G`, and no exception in its random test. I did not check that program line by line.

## F. What I could not check

- The theorem of Minsky, the theorem that contracting groups have no free nonabelian subgroups, and the logarithmic-space bound are cited, not reproved.
- "Printed 2012" and the statement that no answer is in the literature: no network was used.
- A program can confirm an infinite orbit only up to a finite level; the infinite case rests on the argument in 2.4, which I checked by hand.

# Reader 24a, second reading (changed parts)

Second round. I read only the changed parts: proof page 1.3 (names), 1.4 with its two remarks, 2.3; claim page definition, Theorem 1 items 2 and 3, open points, status.
No mathematical error found. **Caution on independence:** the argument now in 1.4 comes from my first review. My reading of it checks the text, but it is not an independent reading of the idea. The independent check of it is the author's.

## 1. Section 1.4

Checked line by line:
- (1.4): `kappa^(-1) g kappa_b kappa = d g kappa_(b') d^(-1) = g d kappa_(b') d^(-1)`. Right. `(d kappa_(b') d^(-1))(u) = kappa_(b')(u^d)`, so the ray is `xi^(d^(-1))`. Right.
- `(g^(-1) kappa g)(u_i) = kappa(u_(i-1)) = f_(i-1)`. Right.
- `beta'_i = b'` for at most one `i` modulo `M`: the right side has one nontrivial word in each length. Right.
- The product over `i = l+1, ..., l+M` meets each residue once. Left side: `f_l^(-1) b f_(l+M) = b`. Right side: `b'` or `1`. Right.
- `M = 1`: there is one equation, `f^(-1) b f = b'` or `= 1`; `f = 1` gives `b = b'` or `b = 1`. Covered.
- `r = 0`: the statement says that there is no conjugator in `G`. Right, since `M >= 1`.
- Every `h in H` has the form `kappa d` with some finite `r`, because the inverse of a ray function is a ray function. So the conclusion for infinite orbits is right.
- "At most `r` for all `n`, so for `xi`": this uses 1.3.

Program (`W/r1/t3.py`, part b): all solutions on cycles of length 1 to 7, for all conjugate `b != b'`, every place of `b'` and also `b'` off the orbit. `A_5`: 92400 solutions, `S_3`: 504. All are nontrivial at every point, none has `b'` off the orbit.

**Remark on the wreath product.** Right. Values are eventually constant for products of ray functions; the limit is not trivial at no more than `r` points, so the product is the restricted one; `kappa g -> (limits, g)` respects the action by (1.1); `kappa_b^h` goes to `b` at the single point `xi^h`, so the map is onto.

**Remark on S_3.** Right, for both `d = 1` and `d = g`. At the empty word (`M = 1`) the right side is `b'` for every `d`, so the value of `kappa` there conjugates a 3-cycle to its inverse and is a transposition. For `n = 1` all `beta_i, beta'_i` are even, so the signs at `0` and `1` are equal, whether `d` exchanges the rays or not. For `K`: the ray `xi` contains the empty word and `0`, the ray `xi^g` contains the empty word and `1`; signs multiply. Contradiction. My first program listed all 108 functions of `K` with both `d`: no conjugator.
The example also covers item 3: here `H` is finite, so it is its own closure. So "cannot be left out" is true for both uses.

## 2. Section 1.3, names

No `N_j` or `N_k` is left on the page (searched by program). `N` is now only the finite set. No clash of `L_j` with another name. Two small overlaps, both harmless: `M` is `L_k` in the Lemma and `L_n` in 1.4; `r` counts jumps in the Lemma and ray functions in 1.4.

## 3. Section 2.3, new end

Right.
- Filter gate: `t^(-1)` passes iff the bit is 1. After a factor `t` the bit is 1, so only `t^(-1)` can follow; before `t^(-1)` only `t` can stand. In a reduced word `t` is last and `t^(-1)` is first.
- All five factors pass, so all of them reach the toggle gates. Only `x` and `x^(-1)` touch `e_x`, so they alternate in `W`, also with factors `y` between them. So the exponent sum is -1, 0 or 1. The same for `y`.
- `x y = y x` in `G` (2.2; I recomputed the table for this) gives `x^m y^n`. With the two ends this is at most four factors, and sections of a product of four generators are products of at most four.
- Length bound: cut a shortest word for `g` into `floor(l/5)` blocks of five and a rest. Each block may be replaced by the equal product; its section has length at most 4; the rest does not get longer. So `l(g@a) <= l(g) - floor(l(g)/5)`. For `l >= 5` this is smaller than `l`; lengths at most 4 stay at most 4. `S` and `A` are finite. So `G` is contracting.

Program (`t3.py`, part a): filter and toggle gates with three state letters, all 65610 reduced words of length 5. 128 of them pass both gates at some state, all of the form described. The machine gate was left out; it can only stop more factors. By parity one even gets at most three factors, which is not needed.

## 4. Claim page

- *Definition of contracting:* right.
- *Item 3:* right.
- *Item 2:* the mathematics is right, but "uses `r` lamp rays" is not defined on this page. See wording 1.
- *What stays open:* right as far as I can check. Exponential activity: `x` has the section `x` at several letters (all filter bits 0, `e_x = 0`, machine letter `3_1` or `3_2`). `H` is not transitive on levels: right.
- *Status:* right on what I did, but it should say what was not read. See wording 2.

## 5. Wording

1. Claim page, item 2. Proposal: "More exactly, a conjugator that is written as a word in elements of `G` and `B` with `r` letters from `B` exists only if this orbit has at most `r` elements." (Moving all letters of `G` to the right turns the `r` letters into `r` ray functions.) This needs no new notion.
2. Claim page, Status. Add: "The first reader did not check the text of Question 1.2(i) or the statements on the literature." Also say that the first reader read the new 1.4 again, but is the source of its argument.
3. Proof page 1.4: write "let `M = L_n`", and in the last line "so by 1.3 the orbit of `xi` has at most `r` elements".
4. Proof page, `S_3` remark: `g` is not introduced. Write "let `G = {1, g}`, where `g` exchanges the first letter".
5. Proof page, title: "needs at least as many rays as that orbit has points".

## 6. Not checked

Section 2.1, 2.4, Part 3 beyond the first round, the numbers under "The nucleus, explicitly" and "By the second reader", the reference for logarithmic space, all literature.

# Reader 24b, second reading (Part 4 and the addendum)

Scope: Part 4 of the proof (4.1, 4.2), the Addendum and the first sentence of "What is not claimed" on the claim page, as the files stood when I read them on 2026-12-16. I found no mathematical error. One sentence (V1) can be read in a way that breaks 4.2 and should be made exact.

## A. Wording

- **V1. 4.2, first sentence.** "remove all states that the machine never reaches from `s_*` for any values of the counters by following the arrows" has two readings. In the graph reading (arrows `s -> s'` and `s -> s''`, whatever the counters are) all is right. In the reading "never reached in a run" it is wrong: "add 1 to `i`" is type 3 followed by type 10, whose branch `s'` for the zero counter is never taken. Such an `s'` may then be removed although an instruction still names it, and the automaton is not defined. Proposed: "Draw an arrow from each state `s` to `s'` and to `s''`, whether or not a run ever uses it. Remove all states of `S_0` that cannot be reached from `s_*` along arrows."
- **V2. 4.1, "So the proof in 1.2 shows again".** It is not quite word for word: in 1.2 a word `v` may have letters in `F`, here it has none. Proposed: "Replace `v` in 1.2 by the word of its `A`-coordinates; the case of a letter in `F` does not occur."
- **V3. Part 4, definition.** "for a letter `a`" can mean one or all. For a group that is transitive on the letters it is the same: if `a^h = c`, conjugate by `h`. One half-sentence is enough. The proofs use `a = o`.
- **V4. Page, Status.** `READER4` is still a placeholder.

## B. What I checked by hand

**4.1, the action.** Functions act on the `F`-coordinates with the `A`-coordinates fixed, so products of functions act as products. `g^(-1) kappa g` changes `f_i` by `kappa((a_1 ... a_(i-1))^(g^(-1)))`, which is (1.1). So this is an action of the same semidirect product. Faithful: if `kappa g` acts trivially, the `A`-coordinates give `g = 1`, and then `kappa(u)` is trivial on `F` for every `u`, the empty word included, because `u` is followed by a letter in some word. The section at `(a, f)` is `(kappa@a)(g@a)`, independent of `f`, and it is the same group element as in 1.2. So the finite set (1.2) is the same. Conjugacy in `H` is a property of the abstract group, so nothing has to be proved again. The orbit in item 2 is still the orbit of `ooo...` in the action of `G` on `A^*`.

**4.1, the Lemma.** `G` is transitive on words of length `j + 1` and `|A| >= 2`, so some `g` fixes `o^j` and moves `o^(j+1)`. For `j = 0` this only says that `g` moves the letter `o`. Then `xi` and `xi^g` have exactly the common beginnings `o^0, ..., o^j`, and the commutators give `E_j([p, q])`, hence `E_j(c)` for all `c`. `E_0(c)` has a value only at the empty word, so it changes only `f_1`. `kappa_b E_0(b)^(-1)` is 1 at the empty word, so it fixes all letters; its section at `(o, f)` has value `b` at all `o^k`, `k >= 0`, so it is `kappa_b`. An element `g'` with `o^(g') = o` fixes `(o, f)`, since `G` does not touch `F`. On the stabilizer of `(o, f)` the section is a homomorphism, so its image is a subgroup; it contains `G` and `B`.

**4.2, the machine** (graph reading). What is left is closed under next states. `z` is left, because some run halts, and then it is a next state. Every old state except perhaps `s_*` is the next state of an old state; `s_*` is one of `d_9`. If `s_*` was a next state before, nothing changes. `d_3, d_9, d_10` are next states of themselves. A run from `s_*` never meets them, so halting is unchanged, and Part 2 holds for every machine of this kind.

**4.2, (a), (b), (c).** I followed each word through the gates of 2.2. (a) `x^2`, `y^2` and `s^4` (also for `z`) return all bits to 0 and give exactly one move and one output. (b) the state of the first gate with bit 1 passes the earlier gates and is stopped at its own, so later gates and the machine letter stay. `x`, `y` and `z^2` then clear the toggles without reaching the machine gate. The listed moves join all 11 letters. (c) every path and every output agrees with the table. The order of the conclusion is right: `d_3`, then `x` and `y`, then all `s'` and `s''`, which are all states and `z`. So `G_o = G`.

**Self-replicating implies transitive on all levels.** Right with the page's definition: move the first letter to `a`; by induction some `g` moves the rest to a fixed word; some `g'` fixes `a` and has the section `g`.

**The page.** The Addendum says what Part 4 proves. The automaton of the addendum has exponential activity: `x` has the section `x` at more than one letter `(a, f)`.

**Beyond the question.** I also read the new 1.4, its two remarks, and the shortened end of 2.3, and found them right. The new sentence on arXiv:2609.01868 agrees with its source: contracting for finite abelian lamps under conditions, and nothing on the conjugacy problem.

## C. My program (`n24/r2/t4.py`, about 1 s, written from the page)

- *Machine:* four old states, `s_* = p`, where `p` is not a next state of an old state, and the three new ones; 22528 letters. (a) holds for all generators and machine letters, with exact outputs. The recipe in (b) brings every letter to `m^`, and the orbit of `o` has 22528 elements. All 14 closed paths of (c) have the stated way and output, and they give all generators. The claim of 2.4 still holds for the old states with `0 <= i, j <= 3`.
- *Controls:* without the new states, or with `s'' = d_9` in place of `s_*`, the paths of (c) do not give `p`. So the arrow from `d_9` to `s_*` is needed for this argument. (This does not show that the smaller group is not self-replicating.)
- *Second action,* `B = A_5`, five points, for the adding machine and for Grigorchuk's group with `o = 1`: orbits of size 10, 100, 1000 on levels 1, 2, 3. For 40 random words of `H` each, the order on the first three levels is the same in both actions. `E_0(c)` built from a commutator, and `kappa_c E_0(c)^(-1)`, act as the Lemma says on all words of length at most 3.

## D. Not checked

Transitivity on level 2 for the machine group itself (too many words); it rests on the proof. The author's `check_t.py` was not read or run.
