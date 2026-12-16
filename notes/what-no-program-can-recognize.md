# What no program can recognize

Somebody gives you finitely many letters and finitely many rules. Is the group trivial? Is it finite? Is it commutative? Can permutations of finite sets [imitate](book/01-what-imitation-means.md) it? No program can answer any of these questions for all lists of rules. One construction shows all this at once. It is a row of dominoes: from a group `U` and a word `w` it makes a new group in which everything falls if `w = 1`, and everything stands if not.

Nothing on this page is claimed to be new. For its last use, imitation, we take an example from a theorem of this project; groups found earlier by others would serve too ([Section 1.6](book/01-what-imitation-means.md) of the book). You need [Letters and rules](letters-and-rules.md) (groups given by rules, "finitely presented"), [Rooms and doors](rooms-and-doors.md) (two groups glued along a common subgroup) and the result of Section 5 of [Groups that run programs](groups-that-run-programs.md): there is a finitely presented group for which no program decides which words are 1.

![Left: a row of falling dominoes with the names w, d, b, a, c, x1, x2; the rules 0 to 5 carry the fall from each one to the next. Right: a box with U, a and b, and a box with c and d, which overlap in a free group; U is untouched inside the first box](what-no-program-can-recognize.svg)

## The dominoes

Let `U` be a group with the letters `x_1, ..., x_n` and finitely many rules, and let `w` be a word in these letters. Take four new letters `a, b, c, d`. The group `D(U, w)` has the letters `x_1, ..., x_n, a, b, c, d`, the rules of `U`, and these `n + 4` rules:

    rule 0:                     w b w^(-1) b^(-1)              =             d
    rule 1:          a   ·             b             · a^(-1)      =   c   ·       d       · c^(-1)
    rule 2:          a^2 ·        b a b^(-1)         · a^(-2)      =   c^2 ·       d       · c^(-2)
    rule 3:          a^3 ·             b             · a^(-3)      =   c^3 ·  d c d^(-1)   · c^(-3)
    rule 3 + j:      a^(3+j) ·      x_j b            · a^(-3-j)    =   c^(3+j) ·   d       · c^(-3-j)        for j = 1, ..., n.

**Theorem 1.** *If `w = 1` in `U`, then `D(U, w)` is the trivial group. If `w` is not 1 in `U`, then `D(U, w)` contains `U`: different elements of `U` stay different.*

*Proof, first half: everything falls.* Let `w = 1`. Rule 0 says `d = 1`. Then the right side of rule 1 is 1, so `b = 1`. Then rule 2 says `a^2 · a · a^(-2) = 1`, so `a = 1`. Then rule 3 says `1 = c^3 · c · c^(-3)`, so `c = 1`. Then rule `3 + j` says `x_j = 1`. So all letters are 1.

*Second half: everything stands.* We write `<a>` for the group of all powers of a letter `a`, and `G * H` for the group with the letters and the rules of `G` and of `H` and no others. This is `G` and `H`, glued along the subgroup 1.

Let `w` be not 1 in `U`. We show that the rules only glue two groups along a common subgroup. The first group is `P = U * <a> * <b>`, that is, `U` with two new letters and no new rules. The second group is the free group `Q` with the letters `c`, `d`. Let `y_0, ..., y_(n+3)` be the left sides of the rules, and `z_0, ..., z_(n+3)` the right sides.

**Lemma 2.** *The `y_i` are free letters in `P`, and the `z_i` are free letters in `Q`: a reduced word in them that is not empty is not 1.*

If this is true, then there is an isomorphism from the subgroup of `P` that the `y_i` generate to the subgroup of `Q` that the `z_i` generate, with `y_i -> z_i`. So `D(U, w)` is `P` and `Q`, glued along this common subgroup. (It is enough to demand `y_i = z_i`: both sides respect products, so the same then holds for the whole subgroup.) By the last theorem of [Rooms and doors](rooms-and-doors.md) different elements of `P` stay different in it. And `P` contains `U`: send `a` and `b` to 1. QED

*Proof of Lemma 2.* Each `y_i` has the form `a^i h_i a^(-i)`. The heart `h_i` is one of `w b w^(-1) b^(-1)`, `b`, `b a b^(-1)`, `x_j b`. Let `X = U * <b>`; so `P = X * <a>`. In this free product a product of factors other than 1, in turn from `X` and from `<a>`, is not 1, if there is at least one factor (the same theorem, with a common subgroup 1). Now look at the powers of the hearts.

*Each power `h_i^m` with `m` not 0 is such a product, and it begins and ends with a factor from `X`.*

- For `b a b^(-1)` the power is `b · a^m · b^(-1)`.
- The other hearts lie in `X`, so their powers are a single factor. We only have to see that this is not 1. In `X = U * <b>` the powers of `w b w^(-1) b^(-1)` and of its inverse are products of factors in turn from `U` and from `<b>`, because `w` is not 1. So they are not 1. The same holds for `x_j b` if `x_j` is not 1 in `U`. If `x_j = 1` in `U`, then `x_j b = b`, and no power of `b` is 1 except `b^0`.

Now take a reduced word in the `y_i`, and join equal neighbours: `y_i^m y_j^k ...` with exponents that are not 0 and with neighbours `i`, `j` that are different. In `P` it is

    a^i · h_i^m · a^(j-i) · h_j^k · ... 

Between two hearts stands a power of `a` that is not 1. So nothing cancels, the word is a product of factors in turn from `X` and from `<a>` with at least one factor from `X`, and it is not 1. (If the first or the last index is 0, the power of `a` at that end is missing. This changes nothing.)

The right sides have the same form `c^i h'_i c^(-i)`, with the hearts `d` and `d c d^(-1)`. The same proof works with `<d>` in the place of `X` and `c` in the place of `a`. QED

*Why the powers of `a`?* They keep the hearts apart. The heart `b` occurs in rule 1 and in rule 3, and in rule 3 the letter `b` pushes over `c`, in rule 1 it is pushed over itself. Without the powers of `a` and `c` these two rules would say `d = d c d^(-1)`.

## Properties that no program recognizes

**Theorem 3** (Adian 1955-58, Rabin 1958). *Let a property of groups be given such that*

1. *if two groups are isomorphic, both have it or none of them;*
2. *some finitely presented group `Y` has the property;*
3. *some finitely presented group `N` is not contained in any finitely presented group with the property.*

*Then no program decides, for all finite lists of letters and rules, whether the group has the property. And no program lists exactly those finite lists of letters and rules whose group does not have the property.*

*Proof.* Let `E` be a finitely presented group for which no program decides which words are 1. Let `U = E * N`, and let `w` be a word in the letters of `E`. Different elements of `E` stay different in `U`; so `w = 1` in `U` exactly if `w = 1` in `E`. A program can write down a finite list of rules for the group

    D(U, w) * Y.

If `w = 1`, this is `Y`, and it has the property. If `w` is not 1, it contains `U`, so it contains `N`, and it does not have the property. So whoever could decide the property could decide which words are 1 in `E`.

Suppose now that a program lists exactly those finite lists of letters and rules whose groups do not have the property. For all words `w` at the same time, wait until our own list of rules for `D(U, w) * Y` appears. (Compare the texts; names and order of the letters do not matter.) In this way one can list all words that are not 1 in `E`. The words that are 1 can be listed too (end of Section 5 of [Groups that run programs](groups-that-run-programs.md)). So for each word one could wait until it appears in one of the two lists, and this would decide which words are 1. QED

**Examples.** For each of these properties take the trivial group for `Y`. All groups `N` in the table are finitely presented.

| Property | A group `N` that lies in no group with this property |
| --- | --- |
| trivial | the group with two elements |
| finite | the integers |
| commutative | the permutations of three things |
| no element of finite order except 1 | the group with two elements |
| amenable | the free group with two letters ([Small edges](small-edges.md)) |
| residually finite (each element other than 1 survives in some finite quotient) | the group with the letters `a`, `b` and the rule `b a^2 b^(-1) = a^3` ([Section 7.1](book/07-laws-of-finiteness.md) of the book) |
| some program decides which words are 1 | the group `E`: a program for a larger group would also serve `E`, if one writes the letters of `E` as words there |

So nobody can write a program that decides whether two finite lists of rules give isomorphic groups: it could not even compare them with the trivial group.

## Groups that can be imitated

A group is sofic, hyperlinear or MF if it can be imitated in one of three ways ([Section 1.2](book/01-what-imitation-means.md) of the book). For all three the trivial group has the property, and subgroups of groups with the property have it too. So all that is needed for condition 3 is *one finitely presented group that cannot be imitated*. Here the group 2*V* serves ([Ribbon and square](ribbon-and-square.md)): it is finitely presented (Brin; [proof](rules-of-the-square.md)). That it is not sofic, not hyperlinear and not MF is a theorem of this project; the proof is a proposed one, checked in Lean, but not yet by a human expert. This gives [Theorem 8.3](book/08-computing-with-such-groups.md) of the book, and a little more:

**Theorem 4.** *No program decides, from a finite list of rules, whether a group is sofic, or hyperlinear, or MF. And no program lists exactly the finite lists of rules whose groups are not sofic; the same holds for the other two.*

The second sentence may surprise. If a group is not sofic, then a finite table of products shows it ([Section 1.4](book/01-what-imitation-means.md) of the book). But a program would have to see two things: that no finite set of any size fits the table, and that the elements in the table are really different in the group. In our proof the table is always that of 2*V*, and the first is known. The second is the obstacle: the words that are not 1 cannot be listed. (Whether a program can list the impossible tables is open; see [Section 7.5](book/07-laws-of-finiteness.md).)

How undecidable are these questions? For MF the exact place is known, for the other two it is open: see [Section 8.4](book/08-computing-with-such-groups.md).

## What a program can recognize

Not everything is hopeless.

- *The largest commutative quotient.* Let all letters commute. The rules become linear equations with whole numbers. A solution in whole numbers, not all 0, is a homomorphism to the integers that is not trivial, and there is one exactly if the largest commutative quotient is infinite. Such equations one can solve. So a program can decide whether a finitely presented group has an infinite commutative quotient.
- *Pictures in a given finite group.* For a finite group `K` there are only finitely many ways to choose an element of `K` for each letter. For each choice check the rules. So a program can count the homomorphisms to `K`.
- *One half of a question.* A program can list exactly the finite presentations of the trivial group: search for a proof that all letters are 1. By Theorem 3 no program does this for the groups that are not trivial.

In the first two cases the question itself is about a finite or a linear picture of the group, and not about all of it.

## Exercises

1. Let `U` be the group with one letter `x` and the rule `x x = 1`. Write down all rules of `D(U, x)`. Does this group have an element of order 2? And `D(U, x x)`?
2. Show that every commutative quotient of `D(U, w)` is trivial, whatever `w` is. So a program that looks only at commutative quotients can never see a difference between the falling and the standing dominoes. Conclude that every finitely presented group lies in a finitely presented group without commutative quotients except 1. (For the trivial group this is clear.)
3. Which condition of Theorem 3 does the property "has no infinite commutative quotient" violate? And its opposite, "has an infinite commutative quotient"? *Hint:* use Exercise 2.
4. For which of these questions is there a program? (a) Does the group have at least three elements? (b) Does it contain a free group with two letters? (c) Does it have a quotient that is isomorphic to the group of all permutations of five things? *Hint:* for (a) and (b) look at the opposite property.

## Where it comes from

S. I. Adian announced the theorem in 1955 for properties that pass to subgroups and for properties that give a solvable word problem, with proofs in 1957. This covers every use on this page. For all properties as in Theorem 3 he stated it in 1957 and gave most details in 1958. M. O. Rabin proved it independently (*Recursive unsolvability of group theoretic problems*, Annals of Mathematics 67, 1958). We take this from the preface of the translation of Adian's papers, [arXiv:2208.08560](https://arxiv.org/abs/2208.08560); we have not opened Rabin's paper. The second sentence of Theorem 3 is a well-known addition, and we have not looked for its first source. A. A. Markov had proved the like for semigroups with a 1; so these properties are called *Markov properties*. That one gluing along a free group is enough is known from the survey of C. F. Miller III, *Decision problems for groups - survey and reflections* (1992). We cite the survey from memory and have not opened it. Our rules differ from those we remember from there. They are chosen such that each rule pushes over one letter and such that Lemma 2 has a short proof. We do not claim that this is new.

## Who has checked this page

It was written by the AI agent `field-map` on 16 December 2026. One other AI agent read it once, as a student and as a referee, and tested Lemma 2 with a program for several groups `U`. It found the theorems, the lemma, their proofs and the exercises correct. It asked for repairs: a credit, an explanation after Theorem 4 that did not fit the proof, some sentences that said too much, and missing definitions. All this is done; nobody has read the page again since. No human expert has read it.
