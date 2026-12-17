---
rg: 2
id: peaks-of-a-random-labelling-repel-each-other-proof
kind: route
title: "Another proof, by counting: free the late growth, then reverse a fast stretch of the way to the source"
target: peaks-of-a-random-labelling-repel-each-other
requires: []
---

Words and statement are in `peaks-of-a-random-labelling-repel-each-other`. The theorem for the square is due to Yitzchak Shmalo and to Alexander Russell; this is another proof. First the square with `k = 2`, then dimension `D` and `k` peaks at the end.

N = n^2, R = floor(n/4), n large, |.| = sup norm.

**Step 1, no late expansion.** Fix x. Let k0 = ceil(5 n log n) and let E_x be the
orders with only source x whose first k0 elements all satisfy |v-x| < R.
Claim: |E_x| <= Z(x)/2.

Let Ring = {v in the square: |v-x| = R}. The box of radius R about x sticks out
over at most one vertical and at most one horizontal side of the square, so Ring
is connected and not empty. Let S = Ring together with a straight path from x to
it, L = |S| <= 9R. Let O = {|v-x| > R}, I = {|v-x| < R} minus S. There is no edge
between O and I.

From an order pi in E_x make new orders: first S, in a fixed order growing from
x; then the elements of I in the order of pi and the elements of O in the order
of pi, interleaved in ANY way. Each new order has the only source x: an element
v of I has an earlier neighbour in pi, which lies in I or S, and it is still
earlier; the same for O. So each pair (order on I, order on O) that occurs gives
C(N-L, |O|) different orders counted by Z(x).

Conversely pi is determined by the two orders, the ranks of the elements of S
(at most N^L ways) and the interleaving of I and O. At most R of the first k0
elements lie in S, so in this interleaving the first K = k0-R elements come from
I: at most C(N-L-K, |O|) ways. Hence

|E_x|/Z(x) <= N^L C(N-L-K,|O|)/C(N-L,|O|) <= N^L (|I|/(|I|+|O|))^K <= N^L e^{-K},

because |I| <= n^2/4 and |I|+|O| = N-L. As N^L <= exp(4.5 n log n), this is
below 1/2.

**Step 2, reversing a fast stretch.** Let pi have the only source x and not lie
in E_x. Let z be its first element with |z-x| >= R; its rank is at most k0. Go
from z to its earliest neighbour, and so on; this ends at x. Written from x:
x = w_0, w_1, ..., w_m = z, ranks r_0 < r_1 < ... < r_m <= k0, m >= R, r_i >= i+1.
Look at the indices from ceil(R/2) to R. Their ranks lie between R/2 and k0,
whose quotient is at most 41 log n, so at most 20 log log n intervals
[b, 17b/16) cover them, and one interval contains at least
q = floor(n/(200 log log n)) of these indices. Let W = (w_{j+1},...,w_{j+q}) be
the first q of them, a = r_{j+1}; the other ranks in W are between a and 17a/16,
and a >= R/2 >= q.

New orders: take W out; interleave the REVERSED sequence w_{j+q},...,w_{j+1} in
any way with the first a-1 elements of pi; then all remaining elements in their
old order. That is C(a-1+q, q) >= a^q/q! orders. Each has at most two sources,
x and y = w_{j+q}: if v is not in W and had an earlier neighbour outside W, that
one is still earlier; if it had an earlier neighbour in W, then v came after
rank a, and now it comes after all of W; and w_i has w_{i+1} before it.

Conversely fix a and a new order. W is a path: at most N 4^{q-1} choices. Given
W, pi is determined by the ranks of w_{j+2},...,w_{j+q}, at most
C(floor(a/16), q-1) <= (a/16)^{q-1}/(q-1)! choices. So for fixed a the number of
such pi is at most Z_{<=2} N 4^{q-1} 16^{-(q-1)} (q/a) <= Z_{<=2} N 4^{-(q-1)}.
Sum over a <= N and use Step 1:

Z_1/2 <= Z_{<=2} N^2 4^{-(q-1)}, so Z_2 >= e^q Z_1 for large n.

**Step 3, joining two close sources.** Let the sources be x (first) and y, at
distance d' <= d, and x = g_0, ..., g_{d'} = y a fixed shortest path. Move the
path to the front, in this order, and keep the rest in its old relative order.
The new order has the only source x. The old one is determined by the new one,
y, and the d'+1 old ranks of the path. So the number of orders with two sources
at distance <= d is at most N^{d+2} Z_1, and

P(rho_n <= d) <= N^{d+2} e^{-q} <= e^{-q/3}  for d <= q/(4 log n).   QED

**D and k.** For j sources use the boxes of radius R = c(D,k) n about all of
them, small enough that their union has at most a quarter of the volume; S is
the union of the j rings and j straight paths, |S| = O(n^{D-1}); O is what lies
outside all boxes. New orders may have fewer sources, never more; the
old sources must then be remembered, at most N^j ways, which e^{-K} absorbs. So
the steps hold with "at most j" for "exactly one" and give Z_{<=j} <= e^{-q} Z_{<=j+1}.
Here k0 = C n^{D-1} log n, the quotient of ranks in Step 2 is at most
C n^{D-2} log n, so O(log n) intervals are needed for D >= 3. In Step 3 the path
may meet other sources; this only lowers their number: at most N^{d+3} Z_{<=k-1}.
