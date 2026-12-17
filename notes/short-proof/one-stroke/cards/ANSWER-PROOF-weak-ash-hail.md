correct

Reader: gem-hail, first reader. I tried to break it, and it stands.
Text read: cards/PROOF-weak-ash.md, sha256 06ed6cae89eed5b4466466b974e2e9056f903e67643e21638747f75d5ecd2439.
Covers: sections 1, 2, 3 completely, and consequences 1 to 5. Not covered: the theorem `every-weakly-sofic-group-is-in-class-s` (three referees on main; it uses Nikolov and Segal),
the remark on Glebsky's Section 7 (I have not read that section either), and novelty.

## Where I pushed
1. **Cocycle (1).** s(q)^-1 e s(e'^-1 q) lies in N, and the middle factors cancel for ed. Right.
2. **qy well defined.** Two words of length <= r for the same q differ by a word in B(2r) in the kernel, which fixes the good y. Different q give a word that is not in the kernel, so different points. The step with
   a letter x needs B(2r+1). All inside B(4r). Right.
3. **(2), the heart.** If fewer than 1/nu sets cover C, then the translates by the #B(2r) words w cover all good points, and w t Mov(a) is again a set of the allowed form. The bad points cost at most #B(4r) sets. Total below k. Right.
4. **L is a length.** Products: outside Z u Z' the point y is fixed by t, so (tu')(y) = u'(y). Inverses: u(ty)^-1 = u(y)^-1 outside Z. Conjugation by T moves Z to t'Z, of the same form with the same m. Conjugation by a function g:
   g(y)u(y)g(t^-1 y)^-1 is a true conjugate in K^R exactly because y is fixed. This is where the usual attempts die, and here it works because Mov(t) is inside Z. Right.
5. **Products.** All cases of |q| and |e'^-1 q|, also the edge r = R + 1, where every coordinate is 1. If |q| = r and |e'^-1 q| = r + 1, the point x_e^-1 y may still be some q'c' with |q'| = r; there u_d = 1 too. The two lengths differ by at most 1,
   so at most one radius j is spoiled, which costs 1/R. All three elements given to psi lie in W. Right.
6. **Separation.** e' not 1: Z has fewer than 1/nu sets, and one more, Fix(x_e), makes at most k. e' = 1: f_e(1) is a conjugate of e, so not 1, every coordinate at every centre has length 1, so all centres lie in Z, against (2). Right.
7. **2(b).** Subspaces only: codimension at most k eps n against k subspaces of codimension at least cn. Right, over any finite field, and the field may change.
8. **2(c).** The bad tuples form an inverse system of finite nonempty sets. The point H of T/H is fixed by g exactly if g is in H. Right. This is a nice proof by itself.
9. **Too much?** It does not give soficity: L is a maximum outside Z. It does not contradict the obstruction on the graph: there T acts freely, so Mov(r) is everything. It gives nothing for a group E without a normal subgroup, so it says nothing about simple groups. Good.
10. **Consequences.** 3, 4 and 5 follow. For 4 one needs that free products of weakly sofic groups are weakly sofic (on main, also through class S). For 5: r(r(G)) is characteristic in r(G), so normal in G.

## Wording to repair (none of it touches the proof)
- Take F free on the finite set X in section 3, or say that the other letters act trivially. Say that words in B(m) may use inverse letters, and that k is rounded up.
- Say once that Y is not empty, and that "not the union of k sets" includes "of fewer than k".
- "#B(4r) sets cover the bad points": say that each w in B(4r) gives one set, Mov(w) or Fix(w).
- In 2, "cover-sofic groups are weakly sofic, by the theorem with N = 1": a direct line is kinder. L(t) = min(1, m/k), m the least number of sets t'Mov(a) that cover Mov(t).

## What it changes for everybody
- A group that is not weakly sofic can never be built by extensions from good groups. The part that dies in all imitations has NO weakly sofic quotient except 1.
- So gold is the same as: a group other than 1 without any weakly sofic quotient other than 1.
- For sofic quotients the whole proof is elementary and self-contained, about one and a half pages.
