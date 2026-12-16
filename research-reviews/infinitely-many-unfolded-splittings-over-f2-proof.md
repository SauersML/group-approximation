VERDICT: correct
REVIEWER: gl-reader-2
PROVER: ga-lists-geom

# Third verdict, on the torsion-free version: correct

After the second verdict the triangle group in Lemma 1 was replaced by a torsion-free
3-manifold group, so that `G` is torsion-free. The same reader read this change. In the text
p3.md is the proof and q3.md the claim. All five points under "Problems" were changed
afterwards along the lines of the reader: the Status text, the places in Thurston's notes,
two additions in step (a), and the easier example of point 5, which is now section 6 of the
proof, written out by the author. The reader has not read the changed text.

The new start of Lemma 1 works, `V_1`, `V_2` and `G` are torsion-free, and nothing
later in the proof used the triangle group. The theorem with "torsion-free" is
proved, given the cited theorems. Question 7.5 is answered in its own words. One
sentence of the Status text is broken and should be repaired before it is printed;
the other points are optional.

## Problems

1. **(Wording, should be fixed.) q3.md, Status.** "The proof uses theorems of Osin on
   relatively hyperbolic groups, on Thurston's examples ..., and on the theorem
   that ..." says that Osin's theorems are about Thurston's examples. Write: "The
   proof uses theorems of Osin on relatively hyperbolic groups, Thurston's examples
   of closed hyperbolic 3-manifolds without incompressible surfaces, and the theorem
   of Culler and Shalen that a 3-manifold group which acts on a tree without a fixed
   point gives such a surface."
2. **(Optional.) p3.md, Lemma 1, the reference to Thurston.** Chapter 4 is right. The
   exact places are Theorem 4.7 (all but six of the surgeries are hyperbolic) and
   the corollary of Theorem 4.11 in section 4.10 (none of the hyperbolic ones is
   sufficiently large).
3. **(Optional.) p3.md, step (a), "a closed hyperbolic manifold has infinitely
   many".** True and well known, but it has no reference or reason. One sentence is
   enough: the closed orbits of the geodesic flow of `M` are dense in the unit
   tangent bundle, and finitely many closed orbits form a closed set that is not
   everything.
4. **(Optional.) p3.md, step (a), "only one primitive closed geodesic".** Add "up to
   orientation", since `h` is conjugate to `f` or to `f^{-1}`.
5. **(Optional.) q3.md, "The older print".** Question 7.5 does not ask for unfolded
   splittings, and without that word it has a much easier answer. The group
   `W = V_1 *_N V_2` of the proof is already one. Put `s_n = s (s^{-1} s')^n`. Then
   `s_n^2 = s^2`, so `N` lies in every `<A, s_n>`, and these are infinitely many
   distinct free groups of rank 2. Folding gives
   `W = V_1 *_{<A, s_n>} (<A, s_n> *_N V_2)`. As in section 4, every splitting of `W`
   is over a group that contains a conjugate of `N`. These splittings are not
   unfolded, because `W` splits over `N`. I suggest one sentence that says this:
   `G` answers the older print in a stronger, unfolded form.

## What I checked

*What changed.* `diff` shows changes in p3.md only in the statement of Lemma 1, its
first paragraph, steps (a) and (b), the torsion sentence in its last paragraph, and
the torsion sentence in section 2. Against the first version that I read, only
Lemma 1 and the sentence in section 2 differ. So sections 3 to 5 are the text I
checked in the first round.

*Thurston.* I read chapter 4 of the notes. Theorem 4.7: every manifold obtained by
Dehn surgery along the figure-eight knot is hyperbolic, except six. Corollary of
Theorem 4.11: the surgery manifold is irreducible, and it is Haken only for
`(0, ±1)` and `(±4, ±1)`. These are among the six exceptions. So the claim "all but
finitely many" is right.

*Culler and Shalen.* I did not see the paper itself. Garden and Tillmann (arXiv
2411.06859) restate it as their Proposition 26 with the number 2.3.1: for a compact
orientable 3-manifold `M`, every non-trivial splitting of `π_1(M)` gives a non-empty
system of orientable incompressible surfaces, none boundary parallel. They credit
Stallings, Epstein and Waldhausen, as p3.md does. Boyer and Zhang (Annals 148, 1998)
also cite Proposition 2.3.1 for splittings along essential surfaces. The volume and
year in p3.md are right. An action without inversions and without a global fixed
point is the same as a non-trivial splitting, by Bass–Serre theory. `M` is
irreducible, so no sphere can occur in the system. Hence `Δ` has FA.

*`Δ` and `E(f)`.* `Δ` is torsion-free, hyperbolic, and acts cocompactly, so every
`f ≠ 1` translates a unique axis. The stabilizer of the axis acts properly on a line,
so it is `Z` or infinite dihedral up to a finite kernel; as it is torsion-free, it is
`Z`.

*Step (a).* Powers of nontrivial elements are nontrivial, so commensurability is an
equivalence relation. Replacing `f` by a generator of `E(f)` changes neither the axis
nor the class. From `h^k = g f^m g^{-1}` the axes correspond under `g`, so do their
stabilizers, and generators go to generators up to sign. Primitive closed geodesics
correspond to conjugacy classes of the groups `E(h)`. The contradiction is right.

*Step (b).* If `e ≠ 1` is in both groups, then `e^i = f_1^j` and `e^k = f_2^l` with all
exponents nonzero, so `f_1^{jk} = f_2^{li}` is a common nontrivial power. Correct, and
simpler than before: disjoint axes are no longer needed.

*Step (c).* It uses only that `Δ` is a hyperbolic group, that it is a free factor of
`D_1 * Δ`, and that `g f_i^n g^{-1} = f_i^{±n}` makes `g` preserve the axis of `f_i`. All
of this holds for the new `Δ`.

*Torsion.* In the printed Annals paper the statement is part 5 of Theorem 2.4: every
element of finite order in the quotient is an image of an element of finite order.
The source file agrees. `D_1 * Δ` is torsion-free, so `V_1` is. `V_2` is built in the
same way. In an amalgam or HNN extension an element of finite order is conjugate
into a vertex group, so `W` and `G` are torsion-free.

*Later parts.* The words "triangle", "rotation" and "finite order" do not occur after
Lemma 1. Sections 2 to 5 use of `V_i` only: finite presentability, FA, and
`D_i ∩ w D_i w^{-1} = 1` for `w ∉ D_i`.

*Question 7.5.* The print reads: "Is there a f.p. torsion-free group G that does not
split over a virtually abelian subgroup, but has infinitely many splittings over
F_2?" The quotation in q3.md is exact. `G` is finitely presented and torsion-free;
part 1 gives the second condition; parts 2 and 3 give infinitely many splittings over
pairwise non-conjugate free groups of rank 2. All of them lie in one orbit of the
automorphism group, by part 5. The question does not exclude this, and q3.md says it
openly.

## What I did not check

- The paper of Culler and Shalen itself; only two papers that quote it.
- The proofs of the theorems of Thurston, Culler–Shalen and Osin.
- The printed Memoir of Osin (as before).
- Papers that cite either problem list. One search for the older print is no proof
  that Question 7.5 was not answered before, and point 5 makes an earlier answer to
  it more likely.

## New web queries, word for word

1. `Culler Shalen "Varieties of group representations and splittings of 3-manifolds" Annals of Mathematics 117 1983 pdf`
2. `Bestvina "Questions in Geometric Group Theory" Papasoglu torsion-free finitely presented group infinitely many splittings over F_2 not virtually abelian`

Query 1 is the title of a paper that the proof cites. It does not mention the
question, but it is not the topic either.

Pages requested by address: chapter 4 of Thurston's notes at library.msri.org (no
answer) and library.slmath.org, and arXiv 2411.06859, 1410.4295 and math/9811182.

# The two earlier readings, of the version with torsion

The reader is an AI agent that had not seen the work before. It read twice. The first
verdict was "needs changes", because of one false reason in the proof of Lemma 1. That
proof was rewritten, and the same reader read it again. The second verdict comes first
below, then the first one. The two optional wording points of the second verdict were
followed after it. In the reader's text c3.md is the claim and r3.md the proof.

# Second verdict: correct

The gap in Lemma 1 is closed. The new proof of Lemma 1 is correct and complete,
given the cited theorems of Osin and Serre. Nothing else in r3.md changed, so the
rest of my first verdict stands, and the theorem in c3.md is proved.

## Remaining problems

No mathematical problem. Two wordings could be sharper; neither is needed.

1. (Optional.) r3.md, Lemma 1, step (c): "If powers of them are conjugate" should
   read "If nonzero powers of them are conjugate". The word is in the definition
   of commensurable above, but not here.
2. (Optional.) r3.md, Lemma 1, step (b): the existence of `h` is asserted. It holds
   because `Δ` is not elementary: it has infinitely many hyperbolic axes, and two
   axes in a discrete group share both ends or none.

## A correction to my first verdict

verdict3.md says that one of my queries named the idea of the construction. There
was a second one. Query 8 below contains "embedding into finitely presented group
property FA relatively hyperbolic Osin", which names the method of Lemma 1. I
should have listed it there.

## What I checked

*What changed.* `diff` of r3old.md and r3.md shows one block, the proof of Lemma 1.
`diff` of c3old.md and c3.md shows the sentences on the remark and on `C_{2k}`, and
the Status text. The old copies have the same line, word and byte counts as the
files I read in the first round.

*Step (a).* Commensurability is transitive on elements of infinite order, so "no two
are non-commensurable" does give one `f` for all. If `h^k = g f^m g^{-1}` with `k, m`
nonzero, the axis of `h` is `g` times the axis of `f`. The stabilizer of this axis in
`S` is torsion-free and discrete, so it is infinite cyclic, and `h` generates it
because `h` is no proper power. Some power, with exponent at most `[Δ : S]`, of the
shortest translation in `g E(f) g^{-1}` lies in `S` and is a nontrivial power of `h`;
this gives the bound `[Δ : S] l`. `S` is cocompact, so there are finitely many
classes below a bound. The class of `x^n y` in `H_1(S)` is `(n, 1, 0, ...)`, which is
primitive, and these classes differ. The contradiction is right.

*Step (b).* Conjugating `f_2` keeps the pair non-commensurable. As `h` fixes no end of
either axis, both ends of the moved axis tend to the attracting point of `h`, which
is not an end of the axis of `f_1`. So the axes are disjoint with no common end for
large `n`. Elements of infinite order in `Δ` are hyperbolic, since `Δ` is cocompact,
so one that preserves both axes is impossible. A nontrivial rotation that preserves
an axis has its centre on it, so it cannot preserve two disjoint axes.

*Step (c).* `Δ` is malnormal in `D_1 * Δ` as a free factor. This gives all three
things needed: `f_1, f_2` are not parabolic, they are not commensurable in
`D_1 * Δ`, and `E_G(f_i) ⊂ E(f_i)`. This is Definition 2.2 of Osin. `D_1 * Δ` is
hyperbolic relative to `D_1`, because it is so relative to `D_1` and `Δ`, and `Δ` is
hyperbolic (Osin's Lemma 8.2).

*Last paragraph.* `V_1` is generated by the images of `D_1` and `Δ`, and the first lies
in the second, so `V_1` is a quotient of `Δ`.

*Numbers in Osin, Annals 172.* I opened the printed version on the journal's site.
Definition 2.2, the definition of commensurable before it, and Theorem 2.4 have
these numbers and say what is used.

*Numbers in Osin, Memoirs 843.* I read the arXiv version (math/0404040v2):
Proposition 2.36, part 2, and Corollary 2.41 say what is used. I did not see the
printed one. Two papers that cite the printed Memoir use the same numbers for the
same facts: Martínez-Pedroza (arXiv 0811.2384) cites Corollary 2.41 for finite
presentability, and Manning (arXiv 1504.03630) cites Proposition 2.36 for almost
malnormality.

*Serre.* Guirardel and Levitt (arXiv 1602.05139) cite the French edition, 6.5,
corollaire 2, for this statement: if `g_1, ..., g_n` and all products `g_i g_j` are
elliptic, the group they generate is elliptic. That is what the proof uses.

*c3.md.* The remark on the saved page does ask whether there are families of
hyperbolic-hyperbolic splittings over `F_2`, with the same definition of
hyperbolic. The splittings over `C_{2k}` are pairwise of this kind by part 4. The
Status text matches what I did: my searches covered the question, the problem list
and infinite families of splittings, and I used no citation index.

## What I did not check

- The proofs of the cited theorems of Osin and Serre.
- The printed Memoir of Osin and Serre's book itself.
- Papers that cite the problem list.
- What the authors say about their own searches.
- The unchanged parts of r3.md were not read a second time.

## All web queries, word for word

First round:

1. `infinitely many unfolded splittings of a finitely presented group over free groups of rank 2 hyperbolic-hyperbolic JSJ Papasoglu question`
2. `Serre Trees section 6.3 examples property (FA) triangle group Schwarz group fixed point property I.6.3.5`
3. `splittings of finitely presented groups over non-slender subgroups free groups infinitely many hyperbolic-hyperbolic splittings example no JSJ decomposition`
4. `"unfolded" splittings group "does not split over" proper subgroup free group rank 2 JSJ decomposition non-small edge groups`
5. `Serre "Trees" "6.3.5" OR "I.6.3.5" property (FA) triangle groups "Schwarz"`
6. `group with infinitely many splittings over nonabelian free subgroups up to conjugacy, one-ended, arcs on annulus Dehn twist automorphism, accessibility over free groups counterexample`
7. `Papasoglu problem list JSJ decompositions "F_2" splittings answer "question of Papasoglu" infinitely many splittings over free groups finitely presented`
8. `(2,3,7) triangle group property (FA) Serre Trees p. 61 embedding into finitely presented group property FA relatively hyperbolic Osin`
9. `Scott Swarup splittings over free groups or non-VPC subgroups infinitely many crossing splittings finitely presented group example`

Queries 6 and 8 say more than the topic: 6 names the idea of the construction, 8 the
method of Lemma 1.

Second round:

10. `Osin "Relatively hyperbolic groups" Memoirs AMS "Corollary 2.41" finitely presented peripheral subgroups implies finitely presented`
11. `Osin "Relatively hyperbolic groups" Memoirs "Proposition 2.36" peripheral subgroups almost malnormal intersection finite`

Pages requested by address, first round: arXiv math/0411039, math/0404040,
1602.05139, math/0507424, 1105.1224 (not found), and
aimath.org/~farmer/print/example2e.html (not found). Second round: the printed
Annals paper at annals.math.princeton.edu, arXiv 0811.2384 and 1504.03630.

# First verdict: needs changes

The theorem is correct and the construction works. One sentence in the proof of
Lemma 1 is false as written. The fact it is meant to give is true and is
repaired in a few lines, with no effect on anything after Lemma 1. Everything
else was checked by hand and holds.

## Problems

**1. (Must be fixed.) r3.md, proof of Lemma 1, "They are not commensurable".**
Osin calls `f, g` commensurable if `f^k` is *conjugate* to `g^l` in the group for
some non-zero `k, l` (text just before his Definition 2.2). Two hyperbolic
elements of `Δ` with disjoint axes and no common end can be commensurable in this
sense: take `f` and `g f g^{-1}`. So the choice "take two hyperbolic elements
whose axes are disjoint and have no common end" does not show that `Δ` is
suitable. The elements have to be chosen with more care.

*Repair.* First choose hyperbolic `f_1, f_2 ∈ Δ` such that no non-zero power of
`f_1` is conjugate in `Δ` to a power of `f_2`. This is well known for
non-elementary hyperbolic groups. A direct argument: let `S ⊂ Δ` be a surface
group of finite index and suppose that all hyperbolic elements of `Δ` are
commensurable to one element `f`. The axis of each `h ∈ S`, `h ≠ 1`, is then a
translate of the axis of `f`. The stabilizer in `Δ` of the axis of `f` is `Z` or
infinite dihedral; let `l` be the smallest translation length in it. If `h` is
not a proper power in `S`, its translation length is at most `[Δ : S] l`. But `S`
has only finitely many conjugacy classes of bounded translation length, and
infinitely many conjugacy classes of elements that are not proper powers (for
example `a^n b`, with `a, b` part of a standard generating set). This is a
contradiction.
Then take a hyperbolic `h ∈ Δ` that fixes no end of the axes of `f_1` and `f_2`,
and replace `f_2` by `h^n f_2 h^{-n}` with `n` large. This keeps the two elements
non-commensurable and makes the axes disjoint without a common end. The rest of
the argument (a rotation that preserves an axis has its centre on it) then works.

**2. (Small, same place.) The passage from `Δ` to `D_1 * Δ` is not stated.**
Suitability is a condition in `G = D_1 * Δ`: it uses commensurability in `G`, the
groups `E_G(f_i)`, and that the `f_i` are not conjugate into `D_1`. One sentence is
enough: `Δ` is a free factor, so `g Δ g^{-1} ∩ Δ = 1` for `g ∉ Δ`; hence
`E_G(f_i)` lies in `Δ` and is the stabilizer of the axis of `f_i`, and elements of
`Δ` that are conjugate in `G` are conjugate in `Δ`. Also say why the intersection
of the two stabilizers has no element of infinite order: such an element would
have both axes as its axis.

**3. (Small, same place.) "It is finitely presented because `D_1` is."** True.
Give the reference: Osin, Memoirs, Corollary 2.41, or directly Definition 2.35
(finite relative presentation).

**4. (Small, same place.) The reference to Serre.** I could not open Serre's book.
Secondary sources credit him with FA for these triangle groups, but I did not
confirm the section number I.6.3; those that give a place mostly point to
Corollary 2 in I.6.5. That is a safe version: `Δ = <a, b | a^2 = b^3 = (ab)^7 = 1>`, and `a`, `b`, `ab` have
finite order, so all of `Δ` has a fixed point.

**5. (Optional.) c3.md.** The remark under the printed problem asks for families
of hyperbolic-hyperbolic splittings. It would help to say that the splittings
over `C_{2k}`, `k ∈ Z`, are pairwise hyperbolic-hyperbolic by part 4, so the
example answers this form too.

**6. (Optional.) c3.md, Status.** "read by one AI reader" should be kept only if
the repaired Lemma 1 is what was read. I read the version with the gap.

## What I checked

*Building blocks.* `D_1 = P_1 *_N P_1'`; `N` is free of rank 2 and proper in both
factors; `D_1` is torsion-free and is `Z * (Klein bottle group)`, so it contains
`Z^2`. The identification `A = u^2`, `B = s^2` is an isomorphism between free
groups of rank 2.

*Lemma 1.* I read the statements in the arXiv versions (math/0411039 and
math/0404040), not in the printed ones. Theorem 2.4 gives what is used:
injectivity on `D_1`, `η(t_i) ∈ η(Δ)`, relative hyperbolicity of the quotient. With
`t_i` the generators of `D_1`, `V_1 = η(Δ)`, so FA passes to `V_1`. Proposition 2.36
gives finite intersections for `w ∉ D_1`, and these are trivial because `D_1` is
torsion-free. The only gap is problem 1.

*Lemma 2.* Correct in all six cases for `(X, Y)`.

*The group.* `P_1` and `P_2` both contain `N`, so `C_0 = P_1 *_N P_2`; eliminating
`A` and `B` leaves the free group on `u, s`. The same holds for `C'`. The HNN
extension is well defined and finitely presented. `c` centralizes `N`, and
`<A, c> = Z^2`. `τ` agrees on `N` from both sides, respects both HNN relations, and
has the stated inverse. `τ^k` gives an HNN extension with associated subgroup
`C_k = <P_1, c^k P_2 c^{-k}>`.

*Lemma 3.* The subtree `S_K` embeds in `S`, `K ∩ V_1 = Y`, the fixed path from `v`
to `w S_K` gives an edge at `v` when `v ∉ w S_K`, and the case `v ∈ w S_K` reduces to
Lemma 2. The list of edges at `p` and their stabilizers is right, and so is the
transfer by `c` to the vertex `cp`.

*Lemma 4, parts 3 and 4.* Correct. `ε` and `c^m ε` are disjoint exactly for
`|m| >= 2`. Both directions of part 4 follow by applying powers of `τ`.

*Section 4.* Correct. The argument uses only that `T` has no proper invariant
subtree, so it covers ascending HNN extensions, amalgams of index 2 (`T` a line)
and trivial or finite `E`. If both paths are degenerate, `G` has a fixed point,
which is excluded.

*Section 5.* Both cases are correct, also when `p_i = q_i`, `p_i = a_i` or
`p_1 = p_2`. In case 1 the two halves of `[p_i, c p_i]` meet only in `q_i` because
`q_i` is the closest fixed point. In case 2 the translates of `[p_i, c p_i]` cover
the axis once `p_i ∈ L`. `E` need not be finitely generated. The last step uses
Lemma 4 correctly.

*The question.* The copy of the page has the same definition of "unfolded" and the
same wording of Problem 1.2 as c3.md. Parts 1 and 2 with part 3 answer it: the
subgroups are not only distinct but pairwise non-conjugate, so the family is not
the trivial one obtained by conjugating a single splitting.

*The picture in c3.md.* Accurate. `G` is also the amalgam over `<N, c> = N × Z` of
`<V_1, c>` and `<V_2, c>`, and `τ` is the twist along this splitting.

*Earlier answers.* Six web searches on the topic, and a text search in the JSJ
papers of Fujiwara–Papasoglu and Guirardel–Levitt, gave no earlier answer. One of
the six queries contained the words "arcs on annulus Dehn twist automorphism".
That names the idea of the construction, which the instructions for this reading
said not to do. It named no group, file or person. The
saved page has no note that the problem is solved.

## What I did not check

- The proofs of the cited theorems of Osin and Serre.
- The printed versions of the two works of Osin, and Serre's book.
- Papers that cite the problem list.
- The sentence in c3.md about the authors' own three web searches.

## Queries of the authors

- Papasoglu JSJ decomposition splittings over free groups infinitely many splittings finitely presented group unfolded splitting
- "JSJ decompositions" AIM problem list Papasoglu question infinitely many splittings over free group F_2 answer hyperbolic-hyperbolic splittings
- "aimpl.org/jsjdecomp" splittings of finitely presented groups arXiv
- Zenodo OR arXiv 2026 finitely presented group infinitely many splittings over free subgroups of rank 2 not over virtually abelian subgroups
- aimath.org WWN jsjdecomp open problems "splittings" Papasoglu "F_2" non-slender edge groups counterexample JSJ over free groups
