---
rg: 2
id: every-presentation-of-length-17-is-settled
kind: claim
title: "Every group presentation whose number of generators plus total relator length is at most 17 gives the trivial group or a group with a nontrivial finite quotient; so ZFC settles each of them"
---

**In plain words.** A group can be described by a few letters and a few rules about words in these letters. Is the described group trivial or not? For long descriptions no computer program can always tell, and there are descriptions for which the usual axioms of mathematics cannot tell either. For short ones they can: up to total length 17 every group is trivial, or it has a finite shadow that shows that it is not.

**Statement.** The length of a presentation is the number of generators plus the number of letters in all relators. Every presentation of length at most 17 gives a group that

* has a nontrivial abelianization, or
* is trivial, or
* is finite of order 60 or 120, or
* has a transitive action on 6 or 7 points, so a nontrivial finite quotient.

The last kind is needed only at lengths 16 and 17. A trivial group is provably trivial, and a map onto a nontrivial finite group is a finite check. So a presentation of a nontrivial group that ZFC cannot prove nontrivial has length at least 18. This is used in `short-presentations-that-zfc-cannot-settle`.

## The nontrivial perfect groups up to length 15

The complete list up to renaming and inverting generators, and up to cyclic order
and inversion of relators. Capital letters are inverses. A perfect group of order
60 is A_5, one of order 120 is SL(2,5).

| length | order | relators |
|---|---|---|
| 14 | 60 | aaa, abab, bbbbb |
| 14 | 120 | aabAb, abbbbaB |
| 15 | 60 | aa, bbbbb, ababab |
| 15 | 60 | aa, bbbbb, ababAb |
| 15 | 60 | aaa, aabAb, bbbbb |
| 15 | 120 | aabAb, aaabbbbb |
| 15 | 120 | aabAb, abABBBAb |
| 15 | 120 | ababaB, aaaaabb |
| 15 | 120 | abaBAB, aaaBAAB |
| 15 | 120 | abaBAB, aaBAbAB |

All have two generators.

## Length 16

Two presentations, up to symmetry, give infinite groups:
< a, b | a^3, (ab)^2, b^7 >, the triangle group (2,3,7), and
< a, b | aabAb, abbbbbbaB >, which after exchanging b and B says
a^3 = b^7 = (ab)^2 and so maps onto the first. Both map onto PSL(2,7). All other
perfect groups of this length are trivial or have order 60 or 120. The second
program found this by coset enumeration over the trivial subgroup, without
elimination and without the rule for squares used in the proof.

## Length 17

Every perfect group of this length is trivial, or has order 60 or 120, or has a
transitive action on 6 or 7 points. Both programs leave no case open.

## Credit

G. Havas and C. Ramsay, "Short balanced presentations of perfect groups" (Groups
St Andrews 2001 in Oxford, LMS Lecture Note Series 304, 2003, 238-243), and C. M.
Campbell, G. Havas, C. Ramsay and E. F. Robertson, "Nice efficient presentations
for all small simple groups and their covers" (LMS J. Comput. Math. 7, 2004,
266-283), probably cover the case of two generators and two relators, perhaps
much further. We have not been able to read either text yet, so nothing here is
claimed as new. G. Havas and C. Ramsay also treated the presentations of the
trivial group with S = 13 for the Andrews-Curtis conjecture.

**Status (2026-12-17).** Up to length 13 there is a proof by hand, `every-perfect-presentation-of-length-13-is-trivial`. Lengths 14 to 17 were settled by two programs that two AI agents wrote separately, with the same outcome; each of them was also read line by line by an agent that did not write it. The proof and the programs are in `every-presentation-of-length-17-is-settled-proof`. No human expert has looked at it.
