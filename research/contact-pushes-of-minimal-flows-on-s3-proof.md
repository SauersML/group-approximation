---
rg: 2
id: contact-pushes-of-minimal-flows-on-s3-proof
kind: route
title: "If all invariant measures had the right sign, the pushed flow would be a Reeb flow; and a first push fails only if an invariant density makes l(X) vanish"
target: contact-pushes-of-minimal-flows-on-s3
requires: []
---

Notation as in the claim.

## Proposition 1

*The helicity of `vol`.* `X` is uniquely ergodic and minimal, so its helicity `int l ^ dl` is 0. This is shown at the end of the proof of `volume-flows-on-s3-across-contact-are-not-minimal`, from a theorem of H. Hofer (1993). For `X_d` with the primitive `l + d a` one gets, since `a ^ dl = a(X) vol`,

    int (l + d a) ^ d(l + d a) = 2d int a(X) vol + O(d^2) > 0   for small d > 0.

*A measure with helicity at most 0.* Suppose that all invariant probability measures of `X_d` have positive helicity. By the theorem of D. Sullivan, in the form used by D. McDuff for contact forms, there is a function `g` with `b(X_d) > 0` everywhere for `b = l + d a + dg`. Then `b ^ db = b(X_d) vol > 0`, so `b` is a contact form with `db = d(l + d a)`.

For small `d` the form `d(l + t a)` on `[0,d] x S^3` is symplectic, as in the proof of `volume-flows-on-s3-across-contact-are-not-minimal`. Its lower end carries the flow of `X`, and its upper end is now a sphere of contact type. By Theorem 2 of Fish and Hofer the flow of `X` is not minimal, a contradiction.

So `X_d` has at least two invariant probability measures. QED

## Proposition 2

For smooth 1-forms `a` the pairs `( a(X) + *(l ^ da), a(X) )` form a linear space of pairs of continuous functions. If no pair is positive in both entries, the theorem of Hahn and Banach gives measures `n, m >= 0`, not both 0, with

    int ( a(X) + *(l ^ da) ) dn + int a(X) dm = 0   for all a.

*Choose `a = dg`.* Then `int dg(X) d(n+m) = 0` for all `g`. So `n + m` is invariant, and `n + m = c vol` with `c > 0`. Hence `n = f vol` with a measurable function `f`, `0 <= f <= c`.

*The equation for `f`.* Now for all `a`

    int ( c a ^ dl + f l ^ da ) = 0.

As `int a ^ dl = int l ^ da`, this says `int (c + f) l ^ da = 0` for all smooth `a`.

*Choose `a = g l`.* Since `l ^ dg ^ l = 0`,

    0 = int (c + f) l ^ d(g l) = int (c + f) g l ^ dl = int (c + f) g l(X) vol   for every smooth function g.

As `c + f >= c > 0`, this gives `l(X) = 0` everywhere, against the assumption. QED
