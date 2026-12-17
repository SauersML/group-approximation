# Why?
*A whole proof, as a talk between a stubborn child (C) and a mathematician (M).*

The lines with a bar on the left are the exact version of what was just said. Skip them at the first reading; nothing is hidden outside of them.
[HARD k] marks a place where M had an answer, but not a simple one. They are listed at the end.

**Status.** Proved by the text named below, see the route `gem-hotel-proof-that-cites-no-theorem-pf`. Two AI agents besides the author have checked its exact lines by hand and found no gap: one read parts 2 to 11 and wrote the review, the other, whose task is to look for errors, read parts 2 and 4 to 11. No human expert has read the text, and it is not in Lean. The theorem itself also has a reviewed proof and a Lean proof.

## 1. The question
**C:** What are you looking for?
**M:** Moves that no finite thing can imitate. A *group* is a collection of moves that you can undo and do one after another, like the turns of a magic cube.
`gk` means: first `k`, then `g`.
**C:** And what is a finite thing?
**M:** A square table of numbers, `d` rows and `d` columns, that turns space without changing any length. A shuffle of `d` cards is one of them.
**C:** When does it imitate the moves?
**M:** Give every move `g` a table `g^`. Doing two moves must be almost the same as doing the two tables, and different moves must stay different.
**C:** Why only *almost*?
**M:** Because without mistakes the answer is quick, you will see it in part 3. With mistakes that may be as small as you like, but not zero, it is a real question.

> `|m|^2` = the sum of all `|m_ij|^2`, divided by `d`. An imitation is a sequence of maps `g -> g^` into unitary `d x d` matrices, `d` may change, with
> `|g^ k^ - (gk)^| -> 0` for all `g, k`, while `g^ - 1` does not tend to 0 if `g` is not 1. (*Hyperlinear*; *sofic* if all `g^` are shuffles. *MF*: the same
> with the greatest stretch `||m||` in place of `|m|`. We treat both rulers; `|m| <= ||m||`.) `tau(m)` = average of the diagonal, `<u,v> = tau(u* v)`.
> So `|v|^2 = <v,v>`, `tau(uv) = tau(vu)`, and multiplying by a unitary matrix changes no `| |`.

## 2. The hotel
**M:** Here is my group. A hotel has a room for every whole number, and one more room, called `*`. In each room hang infinitely many lamps, and *room `*` has as
many lamps as all the others together*.
**C:** How can one room be as large as all the others?
**M:** Name the lamps of the numbered rooms by endless rows of whole numbers. The first number is the room. So room 5 has the lamps `5t`, where `t` is any endless row. But
"any endless row" is also a name for each lamp in all rooms. So room 5 alone looks like all rooms together. In room `*` the lamps are `*t`.
**C:** And the moves?
**M:** `sigma` swaps room `*` with all the others together, `*t <-> t`. `p_k` swaps room `*` with room `k`, `*t <-> kt`. `x` switches one lamp of room `*`. The rest are
*programs*: they rearrange the lamps of the numbered rooms, then they may count how many lamps are lit in some places, and if the count is odd they flip a coin.
**C:** Which coin?
**M:** One coin that lies at the reception, plus or minus. The move `c` just flips it. The program `z`, the *check*, only counts: it flips the coin if the number of
all lit lamps in the numbered rooms is odd.
**C:** Why do you want a check?
**M:** Because it notices a switch. Switch a lamp, and the count changes by one: check after switch is switch after check, and one flip more.

> A state is a finite set of lit lamps and a sign. `x_k = p_k x p_k` switches a lamp of room `k`. For a program `b`, `b_k = p_k sigma b sigma p_k` runs `b` in room `k`
> alone (`sigma` brings `b` into room `*`, `p_k` from there into room `k`). `b_+` runs `b` in all rooms `k >= 0` at once. Moves in different rooms commute.
> `z_k x_k = c x_k z_k` and `z x_k = c x_k z`. `c` commutes with everything, `c^2 = 1`, `c` is not 1.

**C:** Which programs do you take?
**M:** Four tricks, and for each trick one more: the same trick *in all rooms 0, 1, 2, ... at once*. Eight programs.
**C:** Why just these four?
**M:** Call the rooms 0, 1, 2, ... the guest wing and the rooms -1, -2, -3, ... the office wing. The mirror `f` swaps the two wings. The mirror `f'` stands half a step further: it swaps 1 with -1, 2 with -2,
and room 0 stays. First `f`, then `f'`, and everybody has moved one room along. The third trick is a folding, `iota`. The guest rooms inside guest rooms form a square table, "small room `l` in room `k`".
`iota` lays this table out in one row, and that row is the office wing. The fourth is the check `z`.
**C:** I want a trick done in one room only. **M:** Do it in the rooms 0, 1, 2, ... and then once more in the rooms 1, 2, 3, ... Each trick undoes itself, so twice is nothing, and only room 0 is left. For another
room walk there first, and back afterwards.
**C:** And in every guest room of every guest room? Then you need copies of copies of copies. Those are infinitely many.
**M:** Nobody new is needed. Fold the table into the office wing, mirror it into the guest wing, do the trick in all guest rooms at once, mirror back, unfold. Five steps. A room in a room is again a room.

> `f`: room `k <-> -1-k`. `f'`: room `k <-> -k`. `iota`: `klt <-> beta(k,l)t` for `k,l >= 0`, with `beta` a bijection from these pairs to the negative integers.
> `S = {z, f, f', iota, z_+, f_+, f'_+, iota_+}`, all with square 1. `A` = all products of elements of `S`. `G` = the group generated by `A`, `sigma`, `x` and all `p_k`. (`p_0` alone is enough: `p_k = e^k p_0 e^-k`
> with the `e` below, which does nothing in room `*`.)
> **`s_+` and all `s_k` are in `A` for `s` in `S`.** For `s = z, f, f', iota`, `s_+` is in `S`. `f s_+ f` runs `s` in the rooms `k < 0`, and `iota` carries these to the
> rooms `kl`; so `(s_+)_+ = iota f s_+ f iota` is in `A`. With `e = f'f`, which carries room `k` to `k+1`: `s_0 = s_+ (e s_+ e^-1)`, as `s s = 1`, and
> `s_k = e^k s_0 e^-k`. So `b_k` is in `A` for every `b` in `A`. And `c = z_0 x_0 z_0 x_0` is in `G`.

## 3. Without mistakes
**C:** Now show me that a finite thing cannot do it. First without mistakes, you said that is quick.
**M:** Collect all tables that commute with every program in `A`: the ones that "do not notice" the hotel being noisy. Call the collection `W`. Next collect the tables that
do not notice the noise in room 1 alone, `W_1`. Which one is larger?
**C:** `W_1`. Less noise, so more tables sleep through it.
**M:** Right, `W` lies inside `W_1`. But room 1 looks like the whole hotel: `p_1 sigma` turns the noise everywhere into the noise in room 1. So it turns `W` into `W_1`, and the two are equally
large.
**C:** So they are the same!
**M:** Because they are finite. And now a switch in room 2. Nobody in room 1 notices it, so it is in `W_1`. But the check `z` notices it, so it is not in `W`. Contradiction.

> `W` and `W_1` are spaces of matrices of the same finite dimension, one inside the other, so equal. `x_2^` is in `W_1`, hence in `W`, so it commutes with `z^`, and `c^ = 1`.

**C:** That was all? Then you are done.
**M:** If nobody makes mistakes. **C:** Why do small mistakes matter?
**M:** Our mistakes are small *on average*. A thousandth of the table may be complete rubbish, and perhaps everything that sleeps lives exactly there. Then we have counted rubbish.
**C:** So count something that cannot hide in a corner.
**M:** That is what we do from now on. It is the only reason why this talk does not end here. [HARD 2]

## 4. The coin is minus one
**M:** First we clean up. We may assume that the table of `c` is exactly -1, and that a move which undoes itself has a table which undoes itself.
**C:** Why?
**M:** Flipping the coin twice does nothing. So `c^` nearly keeps some directions of space and nearly reverses the others. There are some that it reverses, as `c` is not 1. All
other moves commute with `c`, so they nearly keep these directions among themselves. We look only at them.

> Errors in the ruler of the given imitation, `||.||` or `|.|`; `~` means that the difference tends to 0. Pass to terms where the size of `c^ - 1` stays above some `delta > 0`.
> `1^1^ ~ 1^` gives `1^ ~ 1`. If `g^2 = 1`, replace every eigenvalue `t` of `g^` by the nearer one of 1 and -1; this moves `t` by at most `|t-1||t+1| = |t^2 - 1|`, hence `g^` by at most the
> size of `g^g^ - 1`. Let `pi = (1 - c^)/2`, a projection, not 0. `u_g = pi g^ pi` satisfies `u_g u_k ~ u_gk`, `u_g* u_g ~ pi`. Regard `u_g` as a matrix on the space of `pi`: `||.||` stays, `|.|` is
> multiplied by `1/|pi|`, which is at most `2/delta` if `|.|` is the ruler, since `2|pi| = |c^ - 1|`. Write `u_g = w q`, `w` unitary, `q >= 0`; `|u_g - w| = |q - 1| <= |q^2 - 1| ~ 0`; take `w`. `u_c = -1` stays. Repeat the first step. Use `|.| <= ||.||`.
> Result, a **model**: `|g^k^ - (gk)^| -> 0`, `c^ = -1`, and `g^ = g^*` if `g^2 = 1`.

**M:** And we take a magnifying glass, `sqrt(mu)`. It becomes stronger and stronger, but so slowly that the mistakes stay invisible even through the glass.

> `G` is countable, so there are numbers `mu -> infinity` with `sqrt(mu) |g^k^ - (gk)^| -> 0` for all `g, k`. For lists (next part) `Z ~ Z'` now means `sqrt(mu) |Z - Z'| -> 0`.

## 5. Hands
**C:** What is it that cannot hide in a corner?
**M:** A whole cake, cut into pieces. The pieces are tables `u_1, u_2, ...`, and together they fill everything: `u_1 u_1* + u_2 u_2* + ... = 1`, and the same with the stars on
the other side. The corner is only a thousandth of the cake.
**C:** And what do you count?
**M:** How finely it is cut. Each piece gets a *label*, a whole number. Label `j` is a promise: "in no direction is there more than a share `1/2^j` of me and the pieces like me".
**C:** Can I promise too much?
**M:** No, promises must be honest, all of them together. A cake with honest labels is a *hand*, as in a card game. The simplest hand is the uncut cake: the table 1 with the label 0.

> A list is a finite or infinite sequence `Z = (u_1, u_2, ...)` with `|Z|^2 = sum |u_i|^2` finite. *Full*: `sum u u* = 1 = sum u* u`, that is, `|rZ| = |r| = |Zr|` for all matrices `r`.
> *Bounded*: both sums are at most 1, that is, `<=`. *Honest*: `sum_u 2^j(u) |<u,r>|^2 <= |r|^2` for all `r`; labels are integers `>= -6`. *Symmetric*: with `u` also `u*`, equally often,
> same label. A **hand** is full, honest and symmetric. `YZ` = all products `uv`. The *mixture* of `Z_1..Z_k` with shares `q_i` (sum 1) = all members of all `sqrt(q_i) Z_i`; a mixture of hands is a hand.
> A move acts by `gu = g^ u g^-1` on each member. This keeps hands. For unitary `w, w'` and bounded `Z`: `|wZw* - w'Zw'*| <= 2|w - w'|`, however long `Z` is, so
> **`g(hZ) ~ (gh)Z` for bounded `Z`.** If `Y, Y', Z, Z'` are bounded, `|YZ - Y'Z'| <= |Y - Y'| + |Z - Z'|`.

**C:** You said mistakes add up. There are infinitely many pieces!
**M:** But they are pieces of *one* cake. The mistake is made with the table of the move, once, and the cake only shares it out.

## 6. The game
**M:** Two people hold hands `X` and `Z`. We draw a piece from each, and the higher label wins.
**C:** With equal chances?
**M:** No: we draw `v` from `X` and `u` from `Z` with chance `|(sigma u) v|^2`. These numbers add up to 1, since both cakes are full.
**C:** Why `sigma`?
**M:** You will see: my best hands will have been carried through `sigma`, and here it carries them back. **C:** Is it fair?
**M:** Yes. If we exchange the players, every chance stays the same. Read the product backwards, and remember that `sigma` undoes itself.
And there is a *fine*: whoever holds a hand that the programs disturb pays for it, to the other player.
**C:** Why a fine?
**M:** Otherwise you would just cut your cake into crumbs. The programs shake the hotel, and a cake in crumbs does not survive that. I want hands that are finely cut *and* quiet.

> `Phi(X,Z)` = sum over `v` in `X`, `u` in `Z` of `sgn(j(u) - j(v)) |(sigma u) v|^2`, the gain of `Z`. `E(Z)^2 = sum_{s in S} |sZ - Z|^2`. With the fines `Z` gains
> `Psi(X,Z) = Phi(X,Z) - mu E(Z)^2 + mu E(X)^2`. As `sigma^ sigma^ = 1`: `|(sigma v) u| = |v (sigma u)| = |(sigma u*) v*|`, and hands are symmetric. So `Psi(Z,X) = -Psi(X,Z)`.
> If `Z` is a mixture, `Psi(X,Z)` is the average with the same shares, and the same in `X`.

## 7. Somebody is unbeaten
**M:** *In a finite world some hand is beaten by nobody*, or by at most a hundredth.
**C:** Why? In rock, paper, scissors everybody is beaten by somebody.
**M:** But not if you mix: play each a third of the time. Two reasons. First, in a finite world there are only finitely many hands that really differ.
**C:** Why? I can write infinitely many tables of size `d`. **M:** But not infinitely many that differ by more than a hundredth. It is like points in a box: put a fine grid into the box.
**C:** And labels? They can grow without end. **M:** Honest ones cannot, except for crumbs. A piece with label `j` promises to be thin in all `d^2` directions at once. For very large `j` hardly any
cake is left. *After part 3 this is the only place in the talk where I use that tables are finite.*

> *Honest labels die out.* Add up "honest" over an orthonormal basis of the `d^2`-dimensional space of matrices: the members with label `>= J` have together `|.|^2 <= d^2 / 2^J`.
> *Finitely many are enough.* `Psi(X,Z)` depends on `Z` only through the forms `Q_j(r)` = sum of `|<u,r>|^2` over the members `u` with label `j`, and it is linear in them, with coefficients that are bounded
> for fixed `d`, `mu`, uniformly in `X`. The labels `>= J` change it by at most `(2 + 32 mu) d^2 / 2^J`. The other forms are finitely many numbers in a bounded box. Cut it into small boxes and take one hand from
> each small box that contains one. So there are hands
> `Z_1, ..., Z_m` such that for every hand `Z` some `Z_k` has `|Psi(X,Z) - Psi(X,Z_k)| <= 1/100` for all hands `X`.

**C:** And the second reason?
**M:** *Copy from those who beat you.* Mix your hand from `Z_1, ..., Z_m`. Choose the mixture that is beaten least. If somebody still beats you, take a little from everybody who beats you, more from those who
beat you more. Then you are beaten less. But you were already beaten least! So nobody beats you.
**C:** Why am I beaten less?
**M:** What you copied is a mixture too, and against itself it is a draw. That is fairness. So it does well exactly against those who beat you.

> For a mixture `X` of the `Z_k` let `g_k = max(0, Psi(X,Z_k))`, and let `X` have the least `sum g_k^2`. Suppose `g = sum g_k > 0`. Let `C` be the mixture of the `Z_k` with shares `g_k/g`. Mix `(1-t)X` with `tC`.
> For small `t` the sum changes by `2t sum_k g_k (Psi(C,Z_k) - g_k)` + (at most a constant times `t^2`), and `sum_k g_k Psi(C,Z_k) = g Psi(C,C) = 0`. So it falls. Contradiction.
> **So some hand `X` has `Psi(X,Z) <= 1/100` for all hands `Z`.** The uncut cake pays no fine and loses at most 1, so `mu E(X)^2 <= 1 + 1/100`.

**M:** From now on `X` is this hand. Its disturbance is so small that you see it only through the glass.

## 8. One poke pays for all
**M:** Now the hotel. Let `s` be one of the eight programs. Running `s` in room 1 disturbs `X` a little, in room 2 a little, and so on. How much is that for `n` rooms together?
**C:** `n` times as much. **M:** No! At most as much as *one* move costs, if everybody listens only to the own room.
**C:** Why?
**M:** Because there is one single move, `s_+`, that runs `s` in all these rooms at once. In it are the pokes of all rooms, side by side, at right angles. In a box the squares of the edges add up to the square of the
long diagonal. Here `s_+` is the diagonal.
**C:** Why at right angles?
**M:** First, room 1 averages its poke over everything that the other rooms can do. After that the poke of room 1 does not notice them any more.
**C:** Why not?
**M:** Take two arrows that are equally long and not the same. The arrow to the middle between them is shorter. So average until averaging makes nothing shorter. If the poke still noticed what another room
does, then the middle between it and its moved copy would be shorter. But it was already as short as possible.
**C:** And the right angle?
**M:** Run `s` in room 2. The poke of room 1 stays where it is. But the poke of room 2 turns into its opposite: do `s` twice and nothing has happened, so the second time takes back what the first time did. Two arrows,
one stays and the other one turns around, and the angle between them has not changed. Only a right angle can do that.

> For `g` in `A` let `b(g) = sqrt(mu)(gX - X)`, a list of tables. Then `b(gh) = b(g) + g b(h) + o(1)`, and `|b(s)|^2 <= 1.01` for `s` in `S`. If `g^2 = 1`, then `o(1) = b(g) + g b(g)`: *`g` turns `b(g)` around, up to `o(1)`.*
> `A^i` = all programs in `A` that neither move nor count lamps of room `i`; they commute with `s_i`. Fix the number `n` of rooms (see below). Let `B` bound all `|b(s_i)|` and `|b(s_+ s_i)|`, `s` in `S`, `i <= n`, at late terms, and then let `eps > 0` be so
> small that `(10n + n^2) sqrt(eps) B <= 1/8`.
> *As short as possible.* Let `b_i` be the eight lists `b(s_i)`, `s` in `S`, as one arrow. There are countably many averages `L` of finitely many moves in `A^i` (repetitions allowed). Pass to terms along which `|L b_i|` converges for all of them and all `i <= n`.
> Let `R_i` be the greatest lower bound of these limits, and choose `L_i` whose limit has a square of at most `R_i^2 + eps`. Let `y_i` be the part of `L_i b_i` that belongs to `s`.
> *It does not notice.* Let `h` be in `A^i`. The average of `L_i` and `h L_i` is again such an average, so its limit is at least `R_i`. By the parallelogram law `|(1-h) L_i b_i|^2 = 4|L_i b_i|^2 - 4|(1/2)(1+h) L_i b_i|^2 <= 4 eps + o(1)`. So
> `|(1-h) y_i| <= 2 sqrt(eps) + o(1)`.
> *Right angles.* Let `k` differ from `i`, both between 1 and `n`. `s_k` is in `A^i`. It turns `b(s_k)` around and commutes with `A^k`, so it turns `y_k` around. So `2<y_i,y_k> = <(1-s_k) y_i, y_k> + o(1)`, and `|<y_i,y_k>| <= sqrt(eps) B + o(1)`.
> *The diagonal.* `g = s_+ s_i` is in `A^i` and `g^2 = 1`. It turns `b(g)` around, so `2<b(g),y_i> = <b(g),(1-g) y_i> + o(1)`, at most `2 sqrt(eps) B`. And `b(s_+) = b(g) + g b(s_i) + o(1)`, as `s_+ = g s_i`. For `h` in `A^i`, `<h b(s_i), y_i>` differs from
> `<b(s_i), y_i>` by at most `2 sqrt(eps) B`; use this for `h = g`, and for the moves of which `L_i` is the average. So `<b(s_+), y_i>` differs from `|y_i|^2` by at most `5 sqrt(eps) B + o(1)`.
> So `0 <= |b(s_+) - sum y_i|^2 <= |b(s_+)|^2 - sum |y_i|^2 + (10n + n^2) sqrt(eps) B + o(1)`. Each `s_+` is a product of at most 5 elements of `S` (part 2), so `|b(s_+)|^2 <= 1.01 * 25 + o(1)`. Add up over the eight `s`: `sum_s sum_i |y_i|^2 <= 8 * 1.01 * 25 + 1 + o(1)`. Let `K = 225`.
> And `y_i = sqrt(mu)(s_i L_i X - L_i X) + o(1)`. So at late terms
> **`mu sum_{i<=n} E_i(L_i X)^2 <= K + 1`, where `E_i(Z)^2 = sum_{s in S} |s_i Z - Z|^2`. `K` does not depend on `n`.**
> And for every `g` in `A`, `|gX - X| -> 0`, since `b(g)` stays bounded and `mu -> infinity`. So also `|L_i X - X| -> 0`.

**C:** So with many rooms, each room is nearly quiet. **M:** On average, yes: `n` rooms share one bill, and the bill does not grow with `n`. We take `n = 22 600 000` rooms, that is `10^5 (K+1)`.
**C:** That is a big hotel. **M:** It has infinitely many rooms anyway.

## 9. What room `i` sees
**M:** Now I build a hand that beats `X`. Hang a copy of `X` into each of the rooms `1, ..., n`, and look at them from room `i`. Room `i` is as large as the hotel, so what it sees can be carried to where `X` was: through `p_i`, then through `sigma`.
**C:** What does room `i` see?
**M:** All the copies except its own. A piece of a copy, times another piece, times a pattern of hidden switches, times a piece, times a piece. The switches hang in three more rooms, so there are 8 patterns: each switch on or off.
**C:** Why its own copy not? **M:** It hangs in room `i` itself, and we know nothing about what happens to it when room `i` is noisy. The others hang elsewhere. They feel room `i` only as much as `X` does,
and by part 8 that is little. One copy of `n` is missed by nobody.
**C:** What for are the switches? **M:** They cut everything into eight parts, and the checks can tell the eight parts apart. So I may promise more.
**C:** How much more? **M:** Each new piece gets *one more than the highest label of its four old pieces*. **C:** And that is honest?
**M:** Count. One higher costs a factor 2. "The highest of four" costs at most a factor 4. Together 8. And there are 8 patterns that share one cake. Eight eighths are one.
**C:** But the checks make mistakes. **M:** So I use them as sieves: from each piece I keep only the part that answers the three checks exactly as it should. What I throw away is almost nothing, and what is left is honest without any "almost".

> For `I` in `{1,2,3}` (8 subsets) let `x_I` be the product of the `x_{n+a}`, `a` in `I`, and `w_a = (z_{n+a})^`, `theta_a = -1` if `a` is in `I`, else 1. Since `c^ = -1`: `w_a x_I^ w_a ~ theta_a x_I^`.
> `Y` = mixture of `p_1 X, ..., p_n X`, a hand. `Y_i` = mixture of the `n-1` lists `p_j L_i X`, `j <= n`, `j != i`, with zeros in the place of `p_i X`; so its members correspond to those of `Y`, with the same labels.
> `H` = all `u = 8^(-1/2) v_1 v_2 x_I^ v_3 v_4`, `v_a` in `Y`, all `I`, with `j(u) = 1 + max j(v_a)`. It is full and symmetric.
> `H_i` = all `P_1 P_2 P_3 (8^(-1/2) v_1 v_2 x_I^ v_3 v_4)`, `v_a` in `Y_i`, same labels, where `P_a m = (m + theta_a w_a m w_a)/2` for the pattern `I` of the member. `P_a` is a projection and `P_a(m*) = (P_a m)*`.
> `H_i` is bounded and symmetric.
> *`H_i` is honest.* Let `r_I = P_3 P_2 P_1 r`. Each check splits every matrix into two parts at a right angle, so `sum_I |r_I|^2 = |r|^2`. For fixed `I` and one place `a`, the sum of `2^j(v_a) |<v_1 v_2 x_I^ v_3 v_4, r_I>|^2` over all `v`'s is at most
> `|r_I|^2`: bring the other factors to the side of `r_I`, sum over `v_a` first (`Y_i` is honest), then over the others (`Y_i` is bounded). As `2^j(u) <= 2 sum_a 2^j(v_a)`, the whole sum is at most `(1/8) * 2 * 4 * |r|^2 = |r|^2`.
> *`H_i` is near `H`.* `|Y_i - Y| <= sqrt(2/n) + o(1) < 1/200`: leaving out one of `n` lists, and `L_i X` in place of `X`. Four factors: at most `1/50`. The three checks move `X`, so `L_i X`, so `Y_i` by `o(1)` (they commute with `p_j`, `j <= n`), so the
> sieves change the list by `o(1)`. **`|H_i - H| <= 1/50` at late terms.**
> Let `V` be the mixture of `sigma p_1 H_1, ..., sigma p_n H_n`: bounded, symmetric, honest.
> *`V` is quiet.* `s_i = p_i sigma s sigma p_i`, so `s (sigma p_i) = (sigma p_i) s_i`: `s` moves `sigma p_i H_i` as much as `s_i` moves `H_i`. And `s_i` commutes with the checks, the switches and `p_j`, `j != i`. Only the four factors `L_i X` feel it. So
> `sqrt(mu) |s_i H_i - H_i| <= 4 sqrt(mu) |s_i L_i X - L_i X| + o(1)`, and `mu E(V)^2 <= (16/n)(K+1) + o(1)`.

**C:** You threw something away. Then the cake is not whole.
**M:** Right. I add one more piece that is exactly what is missing. It gets the worst label, -6. **C:** And if the new piece is noisy? **M:** It is made from the others by a recipe. If they hardly move, it hardly moves.
**C:** Is that true for every recipe? **M:** No! This recipe has a square root in it, and square roots are steep near zero. So I first shrink the cake by 1/64. Then the missing piece is never near zero. [HARD 3]

> `D = sum u u* = sum u* u` over `V`, `0 <= D <= 1`. `V^+` = `sqrt(63/64) V` and `y = sqrt(1 - (63/64) D)`, label -6. Full, symmetric; honest, as `(63/64)|r|^2 + (1/64)|<y,r>|^2 <= |r|^2`. So `V^+` is a hand.
> If a unitary `w` moves `V` by `nu`, it moves `D` by at most `2 nu`: `D' - D = sum u'(u'-u)* + (u'-u)u*`, Cauchy-Schwarz. The matrix under the root has eigenvalues `>= 1/64`, and there the root changes at most `(1/2) * 8` times as much as its argument
> (write both roots in their eigenbases). So `w` moves `y` by at most `8 nu`, and `mu E(V^+)^2 <= 65 mu E(V)^2 <= 1040/10^5 + o(1) < 1/80` at late terms.

## 10. Why it wins
**C:** One more than the highest of four. So of course it wins!
**M:** Against its own four pieces, yes. But it plays against a fifth piece, `v`, that stands next to `v_3 v_4`. If `v` is higher than both `v_3` and `v_4`, I may lose.
**C:** How often is the last of three the highest? One time in three.
**M:** If they were drawn one by one. But neighbours influence each other, and tables do not commute. **C:** Then perhaps the last one is nearly always the highest?
**M:** Read the row backwards. It has the same chance. So the first one is the highest just as often as the last one. So each of them at most half of the time.
**C:** Half is not enough. Then it is a draw. **M:** So I need that the *middle* one is the highest sometimes. At least one time in six.
**C:** Why one in six?
**M:** Because three pyramids fill a cube. **C:** What?
**M:** Pile up the cake by labels, the highest labels first. At each height the square of what lies above is a square slab, and the slabs form a pyramid. A pyramid is a third of its cube. The middle piece has two neighbours, one pyramid for each: two halves
of one third are lost from one half. One half minus one third is one sixth.

> **Lemma.** Let `Y` be a hand. Draw `(a,b,v)` from `Y` with chance `|abv|^2`. The chance `m` that `j(v)` is higher than both others is at most `5/12`.
> *Proof.* `(v*,b*,a*)` has the same chance, so `m` is also the chance that `j(a)` is higher than both others. Let `F` be the event that `j(b)` is at least as high as both. The three events exclude each other: `2m + P(F) <= 1`. We show `P(F) >= 1/6`.
> For a label `t` let `S_t` be the sum of `aa*` over the members with label `t`, and `N_t` the same over all labels higher than `t`. By symmetry these are also the sums of `a*a`. Let `b` have label `t`, `N = N_t`. The rows in `F` with middle `b` have together the chance
> `tau((1-N) b* (1-N) b)`, and multiplying out gives
>     `2 tau((1-N) b* (1-N) b) = |b|^2 + |b - Nb - bN|^2 - tau(N^2 bb*) - tau(N^2 b*b)`.
> Drop the second term and add up over `b`: `2 P(F) >= 1 - 2 sum_t tau(N_t^2 S_t)`. And `N_{t-1} = N_t + S_t`, so `tau(N_{t-1}^3) >= tau(N_t^3) + 3 tau(N_t^2 S_t)`. Add up over `t`, from `N = 0` at the top to `N = 1` below all labels: `3 sum_t tau(N_t^2 S_t) <= 1`. QED
> *So `H` beats `Y`:* the sum over `v` in `Y`, `u` in `H` of `sgn(j(u) - j(v)) |uv|^2` is at least `7/12 - 5/12 = 1/6`. Indeed the chances `|uv|^2` with the same `v_3, v_4, v` add up to `|v_3 v_4 v|^2`, and `u` wins unless `v` is higher than both `v_3` and `v_4`.

## 11. The end
**C:** So your new hand beats `X`. **M:** By a sixth, minus the small change. The small change is less than a sixth. And nobody beats `X`.
**C:** So there is no imitation. **M:** There is none.

> `sigma` carries `sigma p_i H_i` back to `p_i H_i`, and `|(p_i u) v| = |u (p_i v)|`. So `Phi(X,V)` is the average over `i` of the sum over `v` in `p_i X`, `u` in `H_i` of `sgn(j(u) - j(v)) |uv|^2`. Replacing `H_i` by `H` changes it by at most `2 * 1/50` (Cauchy-Schwarz), and then
> it is the sum in part 10. So `Phi(X,V) >= 1/6 - 1/25`. From `V` to `V^+` we lose at most `1/64 + |y|^2`, and `|y|^2 = 1 - (63/64)|V|^2 <= 1/64 + 1/25`, as `|V| >= 1 - 1/50`. So `Phi(X,V^+) >= 1/6 - 2/25 - 1/32 > 1/20`.
> But `Phi(X,V^+) <= 1/100 + mu E(V^+)^2 - mu E(X)^2 < 1/100 + 1/80 < 1/20`. Contradiction. So `G` is not hyperlinear, not sofic and not MF. QED

## 12. The last whys
**C:** Why does this not show that *nothing* can be imitated? The whole numbers can. **M:** They have no room that is as large as the hotel, with a switch outside that the hotel notices and the room does not.
**C:** Then a small room as large as the hotel, and a switch outside, are enough? **M:** No! That is a trap. Take three moves `u, x, g`, where `g` turns "`u` twice" into `u`, and `x` does not notice "`u` twice". Without mistakes, in every
finite thing `x` cannot notice `u` either, exactly as in part 3. But with small mistakes shuffles can imitate these moves, although `x` does notice `u`.
**C:** What does the hotel have that they have not? **M:** Part 8. One single move that makes the noise in many rooms at once. Without it nobody pays the bill.

> The group with the relations `g u^2 g^-1 = u`, `x u^2 = u^2 x`: the solvable group of `u, g` and the commutative group of `x, u^2`, glued along the powers of `u^2`. Such groups are sofic (Elek and Szabo). This is only a warning, the proof does not use it.

**C:** And infinite tables? They could imitate your hotel. **M:** They do. There "somebody is unbeaten" is false: honest labels need not die out, and everybody can be beaten by a finer hand. It is the game "name the larger number".
**C:** Are there other finite things than tables with lengths? **M:** Yes. Tables over other numbers, and finite groups with any fair ruler. **C:** Does the hotel beat them too?
**M:** Without mistakes, yes, part 3 needs only counting. With mistakes I do not know. My cakes need right angles: for "honest", for the sieves, for "one poke pays for all", for the pyramids. Those worlds have none. [HARD 4]
**C:** Then that is the next question. **M:** Yes. Why did you ask so much? **C:** Why not?

## The places without a simple answer
1. *Why these eight programs?* This one is answered now: two mirrors make one step, and a folding turns rooms in rooms into rooms (part 2). A hotel with six programs is on the page `gem-six-programs-run-the-hotel`.
2. *Why not just count, as in part 3?* Because an average allows a corner of rubbish. This costs parts 5, 6, 7 and 10.
3. *Why does the missing piece hold still?* The square root is steep near zero, so the cake is shrunk first.
4. *Why tables with lengths?* Right angles are used for honest labels, for the sieves, for "one poke pays for all", for the last of three, and for sharing one mistake among the pieces of a cake.
