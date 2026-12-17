# A hotel that fits into no finite space

On paper two arrows fit at right angles to each other, in a room three, in d dimensions d. Our hotel takes arrows that its staff hardly moves and makes twice as many.

**1. The hotel.** Every infinite sequence of whole numbers (negative ones, too) is the address of a lamp. *Room* k has the lamps kt: first k, then any address t. **So every room looks like the whole hotel.** A store has as many lamps
again. In a *state* finitely many lamps are lit, and a coin shows heads or tails. A *program* s rearranges the lamps of the hotel (lit ones stay lit) and turns the coin if the number of lit lamps in a certain set is odd.
s_k is "s in room k only": it does with the lamps kt what s does with the lamps t. s_+ is "s in all rooms k >= 0 at once". The *staff* S are six programs f, f', i, f_+, f'_+, i_+. Each of them, done twice, is nothing:
  f: room k <-> room -1-k;     i: lamp klt <-> lamp n(k,l)t for all k, l >= 0, where n numbers these pairs by the negative numbers;
  f': room k <-> room -k, and the coin is turned if the number of lit lamps in room 0 is odd.
- *All rooms at once.* (s_+)_+ = i f s_+ f i for s = f, f', i: the lamps klt, k, l >= 0, go to the rooms below 0 by i, and from there to the others by f. So for s in S the word s_+ has 1, 1, 1, 5, 5, 5 letters of S. The squares add up to 78.
- *One room.* a = f'f carries room k to room k+1. So s_0 = s_+ a s_+ a^-1, as s done twice is nothing, and s_k = a^k s_0 a^-k. Let s_* = s_+ s_0 s_1 ... s_157: all rooms from 158 on.
- *A lamp.* x switches the lamp (0,0,0,...). The word h = f'_0 leaves this lamp in its place and counts it. So hx is xh with the coin turned.
- *The whole hotel.* g_k carries each lamp t to lamp kt, and the store to all other lamps.

**2. The theorem.** So the hotel obeys these rules, if -1 means "turn the coin". Here s, t are in S, and j, k are two different ones of the rooms 0, 1, ..., 157, *.
  (1) s_k s_k = 1,   s_j t_k = t_k s_j,   s_+ = s_0 s_1 ... s_157 s_*;     (2) s_k x = x s_k for k not 0, **but hx = -xh**;     (3) g_k s = s_k g_k for k = 1, ..., 157.

> **Theorem.** There is a D > 0 such that in no dimension d there are matrices for the letters (S, x, g_k and inverses) that make no arrow longer and obey (1), (2), (3) and gg^-1 = g^-1 g = 1 up to D.

"Up to D": the two sides send no arrow of length 1 to places more than D apart. The proof uses only the rules and the number 78. We write a ~ b if |a-b| is as small as we like compared with a length E that comes below. For this we
choose three numbers, none of which depends on d: first q, then e, then D.

**3. Fair and quiet.** A matrix u is also an arrow with d*d coordinates, |u| is its length, and <u,v> is the sum of the products of matching coordinates. A word g moves it to **g.u = g u g^-1**. This makes nothing longer, and g^-1.(g.u) ~ u.
So words keep lengths, and hence <u,v>, up to small errors. A *bundle* is a finite list Z = (u_1, ..., u_m) of such arrows. Maps act on each member; the *size* |Z|^2 and <Z,Z'> are sums over the members.
- Z is **fair** if |c_1 u_1 + ... + c_m u_m|^2 <= c_1^2 + ... + c_m^2 for all numbers c_i. Linear maps that make nothing longer keep bundles fair. *A fair bundle has size at most d*d:* write its arrows as columns side by side, and let c be one of the d*d rows.
  Then |c|^2 is a coordinate of c_1 u_1 + ... + c_m u_m, so |c|^4 <= |c|^2 and |c| <= 1. Each row adds at most 1 to the size.
- Z is **quiet** if the sum of |s.Z - Z|^2 over s in S is at most E^2, where E = e|Z|.
The matrix 1 is hardly moved, as g.1 = gg^-1. Divided by its length it is a fair quiet bundle of size 1. So there is a fair quiet Z such that no other one is more than 3/2 times as large. *We make one that is.*

**4. One room is almost quiet.** Let b(g) = g.Z - Z, the *push* of g. Then b(gh) = b(g) + g.b(h). So a word of m letters of S pushes at most mE. If gg = 1 is a rule, then g swaps the two ends of its push: **g.b(g) ~ -b(g).**
*Forget the other rooms.* Take a room k from 1 to 157. Let O be the moves t_j with t in S, j not k. Look at all averages y of the lists h.(b(s_k), s in S), where h is a product of at most 2^q moves from O. Take the shortest y. For larger q it is
shorter, but never below 0. So for some q the step from q to q+1 is as small as we like. But the middle of y and h.y is an average for q+1, and |(y+h.y)/2|^2 <= |y|^2 - |y-h.y|^2/4. So **h.y ~ y for all these h.** Let y_k(s) be the parts of y. Fix s.
- *Different rooms are at right angles.* s_j reverses b(s_j) and commutes with all work outside room j, so it reverses y_j(s). But it keeps y_k(s). It also keeps <y_j(s), y_k(s)>, so this is ~ its own negative, ~ 0.
- *The push in all rooms contains them all.* Let g be the product of all s_j, j not k. It keeps y_k(s) and reverses b(g), so <y_k(s), b(g)> ~ 0. As s_+ ~ g s_k, we get <y_k(s), b(s_+)> ~ <y_k(s), g.b(s_k)> ~ <y_k(s), b(s_k)>. In the same way
  this is ~ <y_k(s), h.b(s_k)> for all h in the average, so it is ~ |y_k(s)|^2.
So 0 <= |b(s_+) - y_1(s) - ... - y_157(s)|^2 ~ |b(s_+)|^2 - |y_1(s)|^2 - ... - |y_157(s)|^2. **One push in all rooms pays for all rooms.** Add this up over s: all |y_k(s)|^2 together are at most 78 E^2, up to a small error. So for one of the 157 rooms k
**the |y_k(s)|^2 add up to less than E^2/2.** Keep this k. Let Y be the same average of the h.Z. Then s_k.Y - Y ~ y_k(s).

**5. Twice as many.** Each h in the average has a bounded number of letters. So if e is small, Y is as near to Z as we like, compared with |Z|, and h.Y, too. *Hang a lamp in room 0. Room k does not notice it, but h does.*
Let Xu = xu, Pu = (u + h.u)/2, Qu = (u - h.u)/2, and let Y' consist of the two bundles **PY and QXY.**
- *Y' is fair:* |Pu + Qv| = |(u+v) + h.(u-v)|/2 <= (|u+v| + |u-v|)/2, and the square of this is at most (|u+v|^2 + |u-v|^2)/2 = |u|^2 + |v|^2. Y is fair, and so is XY.
- *Y' is large:* h.Y is near Y, so PY is near Y. By (2) h.(XY) is near -XY, so QXY is near XY. So the size of Y' is as near to 2|Z|^2 as we like.
- *Y' is quiet in room k:* by (1), (2) s_k commutes with P, Q and X. So the sum of |s_k.Y' - Y'|^2 over s in S is less than 2 * E^2/2 = E^2.
*Room k looks like the whole hotel:* let Z' = g_k^-1.Y'. By (3) s.Z' - Z' ~ g_k^-1.(s_k.Y' - Y'). So Z' is fair and quiet, and more than 3/2 times as large as Z. Contradiction. **QED**

**6. For grown-ups: a group that is not MF.** G is the group of moves generated by S, x and the g_k. "Turn the coin" is a move c in G; it is not 1, cc = 1, and it commutes with G. Let g -> g^ be maps from G to unitary matrices with ||g^k^ - (gk)^|| -> 0
for all g, k. *Then c^ -> 1, so G is not MF.* Proof: 1^1^ - 1^ -> 0 gives 1^ -> 1, so c^c^ -> 1, and the eigenvalues of c^ are near 1 or -1. Let p be the projection to the eigenvectors for those near -1. Then c^ - (1-2p) -> 0, so p nearly commutes with
each g^. If p were not 0 again and again, then on the space of p the matrices p g^ p for g and p g^* p for g^-1 would make nothing longer and obey the rules up to D, as pc^p is near -p. (Complex matrices are real ones of twice the size.) QED

---
