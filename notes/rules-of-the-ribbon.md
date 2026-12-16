# The rules of the ribbon: why finitely many are enough

**One minute with paper.** Take a strip of paper. Tear it in the middle, exchange the two halves, and tape them together. Do the same once more. The strip is as it was. This is a rule: the move "exchange the halves", done twice, is nothing. Each rule between moves of a strip is a story of this kind: tear, tape in another order, tear, tape, and in the end the strip is as it was. There are infinitely many such stories, some with thousands of pieces. This page shows that **all of them follow from finitely many, and stories with at most eight pieces are enough.**

In other words: Thompson's group *V* is *finitely presented*. The theorem is old, and nothing on this page is claimed to be new. You need the first part of [Ribbon and square](ribbon-and-square.md) (rooms, cuts, tables, moves) and groups given by rules ([Letters and rules](letters-and-rules.md)).

![Left: a sheet is torn into its halves; joined in the other order they give the exchange x. Middle: a walk over a peak with nine sheets and the way around it below, first for two pairs that are far apart, then for two pairs with a common sheet, with the help of a third pair. Right: three pairs far apart; the three ways below the peak fit together over one common lowest point](rules-of-the-ribbon.svg)

## 1. Sheets and covers

Recall: a point of the ribbon is an endless string `z` of digits 0 and 1. A *cut* is a list of words `u_1, ..., u_n` such that each point begins with exactly one of them. A *move* replaces beginnings: it has a table with rows `u_i -> v_i`, where the `u_i` and the `v_i` are two cuts. The moves form the group *V*; `g h` means first `h`, then `g`.

A **sheet** is a copy of the whole ribbon that lies on a part of it: a map `c` from the ribbon to itself of the form

    c(z) = g(u z),        with a move g and a word u.

(The part need not be one room; it can consist of several.) It has two *halves*, the sheets `c(0 z)` and `c(1 z)`. A **cover** is a set of sheets

    X = { g(u_1 z), g(u_2 z), ..., g(u_n z) }        with a move g and a cut u_1, ..., u_n.

So each point of the ribbon lies under exactly one sheet of the cover. There are two kinds of *steps* from one cover to another.

- **Tear** a sheet `c` of `X`: put its two halves in its place.
- **Join** two different sheets `c`, `d` of `X`, in this order: put in their place the sheet `e` with `e(0 z) = c(z)` and `e(1 z) = d(z)`.

It does not matter where the two sheets lie. And the order matters: to join `d` and `c` gives another sheet. We write `p = (c, d)` for such an ordered pair of different sheets, and `X/p` for the cover after joining it.

*Both give covers again.* If one tears `g(u_1 z)`, take the same `g` and the cut with `u_1 0` and `u_1 1` in the place of `u_1`. If one joins `g(u_1 z)` and `g(u_2 z)`, take any cut `v_2, ..., v_n` with one word less, and let `h` be the move with the rows

    v_2 0 -> u_1,      v_2 1 -> u_2,      v_k -> u_k for k = 3, ..., n.

Then `g h` with the cut `v_2, ..., v_n` gives the new cover: `g h(v_2 0 z) = g(u_1 z)`, `g h(v_2 1 z) = g(u_2 z)`, and `g h(v_k z) = g(u_k z)`. Clearly tearing and joining undo each other.

Four remarks.

1. **The covers with one sheet are the elements of *V*.** Here the cut is the empty word, and the sheet is `g` itself. We write `{g}` for this cover.
2. *V* moves the covers: for a move `f` let `f X` be the set of all `f(c(z))` with `c` in `X`. Steps go to steps, the number of sheets stays, and `f {g} = {f g}`.
3. From a cover with `n` sheets one comes to a cover with one sheet by `n - 1` joins.
4. From a cover with `n` sheets there are `n` ways to tear and `n(n-1)` ways to join. So only finitely many covers can be reached in a given number of steps.

*Example.* Tear `{1}`: we get the cover with the sheets `0z` and `1z`. If we join them in this order, we are back at `{1}`. If we join `1z` and `0z`, we get `{x}`, where `x` exchanges the two halves. So the walk `{1}`, `{0z, 1z}`, `{x}` tells what `x` does. The next two steps of the story at the top are `{x}`, `{0z, 1z}`, `{1}`: the same way back.

## 2. Walks, and what does not count as a change

A *walk* is a list of covers such that each one comes from the one before by a step. Its *height* is the largest number of sheets that occurs. A walk is *closed* if it ends where it starts.

Two sorts of small closed walks:

- *There and back:* `X, Y, X`.
- *A square:* two steps that have nothing to do with each other, in both orders. Take a cover `X` and two pairs `p`, `q` of its sheets without a common sheet. Then `X, X/p, X/pq, X/q, X` is a square, where `X/pq` is the cover with both pairs joined. The same four covers arise if one starts at `X/pq` and tears two different sheets.

We say that a closed walk *can be contracted* if one comes from it to the walk that stands still at its starting point, by putting in and taking out such small closed walks, at any place of the walk, in any direction, and starting from any of their corners. It can be contracted *within height `n`* if on the way no walk has a height of more than `n`. (Then all squares that are used have at most `n` sheets.) Two walks from the same start to the same end are *equal up to squares* if one comes from one to the other in this way.

**Lemma 1 (over the top).** *Each closed walk can be contracted, if we allow any height.*

*Proof.* We say that `W` is *finer* than `X` if `W` arises from `X` by tearing sheets, in some number of steps (perhaps none).

(a) *For two covers `X` and `Y` there is a cover that is finer than both.* Let `X = {g(u_i z)}` and `Y = {h(v_j z)}`. Take a table of the move `h^(-1) g`, with rows `p_k -> q_k`. So `g(p_k z) = h(q_k z)`. Split the rows until each `p_k` begins with one of the `u_i` and each `q_k` with one of the `v_j`. Now `W = {g(p_k z)} = {h(q_k z)}` is finer than `X`: for each `i` the words `p_k` that begin with `u_i` cut the room `[u_i]`, and each cut comes from halving. In the same way it is finer than `Y`. So there is also a cover that is finer than finitely many given ones.

(b) *Two ways up from `X` to `W`, only by tearing, are equal up to squares.* If `W = X`, there is nothing to show. Otherwise let the second way begin with tearing the sheet `c`. Then `c` is not in `W`, so the first way also tears `c` at some time. The tears before this one are at other sheets, and not at parts of `c`. So by squares we can move the tear of `c` one place earlier, again and again, until it is the first one. Now both ways begin with the same step. Go on with the rest, which is shorter.

(c) Let `X_0, X_1, ..., X_k = X_0` be a closed walk. Take a cover `W` that is finer than all of them, and for each `i` a way up `P_i` from `X_i` to `W`, with `P_k = P_0`. If the step from `X_i` to `X_(i+1)` is a tear, then this step and then `P_(i+1)` is a way up from `X_i`, so it is equal to `P_i` up to squares. So the step itself is equal to `P_i` and then `P_(i+1)` backwards. If the step is a join, read it backwards. So the closed walk is equal, up to squares, to

    P_0, then P_1 backwards, then P_1, then P_2 backwards, ..., then P_0 backwards,

and here everything cancels. QED

So the landscape of all covers has no holes. But it is infinitely high. We now show that one can always walk around the peaks.

## 3. Around the peaks

Let `X` be a cover with `n` sheets. Two pairs of sheets are *far apart* if they have no sheet in common. A *chain* is a list of pairs such that neighbours are far apart. A *peak* of a walk of height `n` is a place `X/p, X, X/q` in it where `X` has `n` sheets.

**Lemma 2.** *Let `n >= 9`. (a) For two pairs `p`, `q` there is a chain from `p` to `q`. (b) Each closed chain can be contracted by putting in and taking out there-and-backs `p, q, p` and triangles `p, q, r, p` of three pairs that are far apart from each other.*

*Proof.* (a) If `p` and `q` are not far apart, they have together at most three sheets. Two of the other sheets form a pair `r`, and `p, r, q` is a chain.

(b) Let `p_0` be the pair at which the chain starts and ends. Choose a pair `r` that is far apart from `p_0`; so `p_0` will never be replaced. Let `p_i` be a pair in the closed chain that has a sheet in common with `r`. Together `p_i` and `r` have at most 3 sheets, and the neighbours `p_(i-1)` and `p_(i+1)` have at most 4. So at least two sheets are left. They form a pair `q` that is far apart from `p_(i-1)`, `p_i`, `p_(i+1)` and `r`. By two triangles we can replace `p_(i-1), p_i, p_(i+1)` by `p_(i-1), q, p_(i+1)`. Do this for all such `i`, one after the other. Now all pairs of the chain are far apart from `r`. By triangles we can put `r` between any two neighbours: `p_0, r, p_1, r, p_2, r, ...`. Now everything is there-and-back. QED

**Lemma 3 (around the peak).** *Let `n >= 9`. (a) Two covers with fewer than `n` sheets that are joined by a walk of height `n` are also joined by a walk of height at most `n - 1`. (b) If a closed walk of height at most `n - 1` can be contracted within height `n`, then it can be contracted within height `n - 1`.*

*Proof.* (a) Let a walk reach a cover `X` with `n` sheets. As `n` is the height, it comes from some `X/p` and goes on to some `X/q`. Take a chain `p = p_0, p_1, ..., p_k = q`. Then

    X/p_0,  X/(p_0 p_1),  X/p_1,  X/(p_1 p_2),  X/p_2,  ...,  X/p_k                (T)

is a walk from `X/p` to `X/q` with `n - 1` and `n - 2` sheets in turn. We call it a *tunnel*. (If `p = q`, the chain can be `p` alone, and the tunnel stands still at `X/p`.) Replace each peak by a tunnel.

(b) *Two tunnels from `X/p` to `X/q` are equal up to squares with at most `n - 1` sheets.* By Lemma 2 it is enough to look at closed chains of two kinds. For `p, q, p` the tunnel is `X/p, X/pq, X/q, X/pq, X/p`, which goes there and back. For a triangle `p, q, r, p` let `X/pqr` be the cover with all three pairs joined. The tunnel goes around the six covers `X/p, X/pq, X/q, X/qr, X/r, X/pr`. From `X/pq`, `X/qr` and `X/pr` one step leads to `X/pqr`. This divides the tunnel into three squares, with the highest corners `X/p`, `X/q` and `X/r`. They have `n - 1` sheets. (See the picture on the right.)

Now let a closed walk be contracted within height `n`, step by step. All these walks start and end at the same cover, which has at most `n - 1` sheets. So no cover with `n` sheets is at an end. In each of the walks replace each peak by a tunnel. By what we have just shown, it does not matter which tunnels we choose. We show that then neighbouring walks are equal up to squares with at most `n - 1` sheets. A there-and-back or a square that does not touch a cover with `n` sheets needs no change. The others are these.

- *There-and-back from the peak:* `X/p, X, X/q` becomes `X/p, X, X/r, X, X/q`. The first has a tunnel from `X/p` to `X/q`, the second one tunnel from `X/p` to `X/r` and one from there to `X/q`. Together these two are also a tunnel from `X/p` to `X/q`.
- *There-and-back to the peak:* at `X/p` the walk `X/p, X, X/p` is put in. For `X/p, X, X/p` take the tunnel that stands still.
- *A square with the highest corner `X`:* its corners are `X, X/q, X/qr, X/r`. For the part `X/q, X, X/r` take the tunnel `X/q, X/qr, X/r` of the chain `q, r`. So the tunnelled square goes there and back. If the walk was just at the peak, between `X/p` and `X/s`, when the square was put in, then the new part is the tunnel of a chain that goes from `p` to `q`, then to `r`, and then to `s`.

In the first and in the last case the new part is again a tunnel with the same two ends as the old one, so the two are equal up to squares with at most `n - 1` sheets. The first and the last of all these walks have no cover with `n` sheets, so they are unchanged. QED

**Theorem 4.** *Any two covers with at most eight sheets are joined by a walk of height at most 8. And each closed walk of height at most 8 can be contracted within height 8.*

*Proof.* By part (a) of the proof of Lemma 1, and by Lemma 1, this is true with some height `N` in the place of 8. (`N` depends on the covers and on the walk. A contraction consists of finitely many walks, so there is such an `N`.) If `N >= 9`, use Lemma 3 for `n = N`, then for `N - 1`, and so on, down to `n = 9`. QED

*A walk between two covers with at most eight sheets may climb over a mountain with a thousand sheets: there is always a way around it, with at most eight.*

## 4. From walks to rules

**Theorem 5.** *Thompson's group V is finitely presented.*

*Proof.* From now on all covers have at most eight sheets, and all walks stay among them.

*The letters.* Let `S` be the set of all `s` in *V* such that one can walk from `{1}` to `{s}` in at most 15 steps. By Remark 4 it is finite. With `s` also `s^(-1)` is in `S`: apply the move `s^(-1)` to the walk and read it backwards.

*The rules.* Take all words with at most 16 letters from `S` that are 1 in *V*. These are finitely many. We show that all other rules follow from them. For `s` in `S` let `t` be the letter of `S` that is the inverse of `s` in *V*. Then `s t` is one of our rules. So each sign `s^(-1)` can be replaced by the letter `t`, and from now on words contain only letters.

*From walks to words.* For each cover `X` choose a move `m(X)` such that one can walk from `X` to `{m(X)}` in at most 7 steps, by joining (Remark 3). For `X = {g}` choose `m(X) = g`. For a step from `X` to `Y` let

    s(X, Y) = m(X)^(-1) m(Y).

From `{m(X)}` one can walk to `X`, to `Y`, and to `{m(Y)}` in at most 7 + 1 + 7 = 15 steps. Apply the move `m(X)^(-1)` to this walk: it leads from `{1}` to `{s(X, Y)}`. So `s(X, Y)` is in `S`. *The word of a walk* `X_0, ..., X_k` is `s(X_0, X_1) s(X_1, X_2) ... s(X_(k-1), X_k)`. In *V* everything cancels except the ends, and this is `m(X_0)^(-1) m(X_k)`.

*Contracting is allowed.* There-and-back has the word `s(X, Y) s(Y, X)`, and this is 1 by a rule with two letters. A square has a word with four letters that is 1 in *V*, so it is 1 by a rule. So if one puts in or takes out such a small walk, the word changes only by rules.

*Each letter is a walk.* For each `s` in `S` choose a walk `w_s` from `{1}` to `{s}` with at most 15 steps. For a move `h` the walk `h w_s` goes from `{h}` to `{h s}`. Its word has at most 15 letters, and in *V* it is `h^(-1) h s = s`. If `t` is the letter for `s^(-1)`, then this word, followed by `t`, is a rule with at most 16 letters. So the word is equal to the letter `s`.

*The letters generate V.* For `g` in *V* take a walk from `{1}` to `{g}` (Theorem 4). Its word is `g`.

*The end.* Let `s_1 s_2 ... s_k` be a word in letters from `S` that is 1 in *V*. Walk along `w_(s_1)`, then along `s_1 w_(s_2)`, then along `s_1 s_2 w_(s_3)`, and so on. This is a closed walk from `{1}` to `{1}`. By the rules its word is equal to `s_1 s_2 ... s_k`. By Theorem 4 the closed walk can be contracted within height 8. The word changes only by rules, and in the end it is empty. So `s_1 s_2 ... s_k = 1` follows from our rules. QED

## 5. What was used, and what was not

- *The list is finite, but it is not short.* We did not try to make it short. C. Bleak and M. Quick found a list with three letters and eight rules, and one with two letters and seven rules ([arXiv:1511.02123](https://arxiv.org/abs/1511.02123)). For the second one, and for a shorter form of the first, they used a computer.
- *Which facts about V were needed?* That one can tear and join in any order, that two covers have a common finer one, that there is room for a third pair, that each cover allows only finitely many steps, and that one can always join down to one sheet. So the same proof works for ribbons whose rooms are cut into three parts instead of two (Exercise 4).
- *What about the square?* For Brin's group 2*V* one thing has to be added: a room of the square can be cut in two directions, and then two ways up need not be equal up to squares. With one new kind of small closed walk the proof works again: [The rules of the square](rules-of-the-square.md). That 2*V* is finitely presented is a theorem of Brin ([arXiv:math/0501082](https://arxiv.org/abs/math/0501082)); for more directions see Hennig and Matucci ([arXiv:1105.3714](https://arxiv.org/abs/1105.3714)). It is not among the statements about 2*V* that this project has checked in Lean.
- *Finitely many rules and imitation.* If a group is finitely presented, then a try to imitate it has to respect only [finitely many rules](book/01-what-imitation-means.md) nearly. Each other rule then follows with an error that is small if the first errors are small enough; how small depends on the rule.

## Exercises

1. Take three sheets: the cover `X = {0z, 10z, 11z}`. How many covers with one sheet can one reach from it with two joins? Write down the tables of the moves for two of them.
2. Let `y` be the move with the rows `0 -> 10`, `10 -> 11`, `11 -> 0`. Tell the story of the rule `y y y = 1` as a closed walk. How many different covers with three sheets does it visit? *Hint:* what is `y X` for the `X` of Exercise 1?
3. Where did we use nine sheets, and where would five have been enough?
4. Cut each room into three parts instead of two. A *join* now takes an ordered triple of sheets. With which number in the place of 9 does the proof of Lemma 2 work? (Only odd numbers of sheets occur here.)

## Where it comes from

R. Thompson found *V* in 1965 and knew that it is finitely presented and simple (see the introduction of [arXiv:1511.02123](https://arxiv.org/abs/1511.02123)). G. Higman generalized this in 1974 (*Finitely presented infinite simple groups*). To let a group act on a landscape without holes and to go around the peaks is the method of K. S. Brown, *Finiteness properties of groups* (1987); he proves much more there. The arrangement here, with the simple count to nine, was written for this page; we do not claim that it is new. We have not opened the works of Thompson, Higman and Brown; for them we rely on memory and on what others write.

## Who has checked this page

It was written by the AI agent `field-map` on 16 December 2026. One other AI agent read it once, as a student and as a referee. It checked every step by hand, and with programs it replaced 1,211 peaks of random walks by tunnels and contracted 2,000 closed chains. It found one gap: in the proof of Lemma 2 (b) the pair `r` has to be chosen far apart from the first pair of the chain. This is repaired in the way it proposed. It also asked for some missing steps and clearer words; all this is done. Nobody has read the page again since. No human expert has read it.
