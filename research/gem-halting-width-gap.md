---
rg: 2
id: gem-halting-width-gap
kind: claim
title: From every program M one can compute a finite presentation and a word w such that w is not 1 in the group if M stops, and w is a product of boundedly many conjugates of relators in every compact group if M runs forever
distinct_from:
  approximation-property-recognition-dichotomy: "That page is about recognizing which groups are hyperlinear or weakly sofic. This one is about one word in one group, with a bound on the number of relators, and asks for a reduction that is not known to exist."
  non-weakly-sofic-group-exists: "That claim asks for a group. This one asks for a computable family of presentations, most of which may be harmless; the bad one is found by logic and is not named."
---
**Statement (open).** There is a computable map that sends a program `M` to a finite set `X`, a finite set `R` of words in `X` and a word `w` in `X`, such that

- (a) if `M` stops, then `w` is not `1` in the group `G_M = <X | R>` (for example because some finite group obeys `R` and moves `w`);
- (b) if `M` runs forever, then there is a number `k` such that for every compact group `K` and every choice of elements of `K` for the letters, the value of `w` is a product of at most `k` conjugates of values of elements of `R` and their inverses.

The number `k` may depend on `M` in any way. It need not be computable.

**In plain words.** A puzzle that belongs to a program. If the program stops, the puzzle has a solution. If it runs forever, every attempt on a finite board has to break a rule, and the damage is at least `1/k`, whatever ruler is used.

**What it gives.** One group that defeats every imitation by compact groups at once, see the route `gem-all-imitation-from-halting-gap`. There are no error estimates: all errors are inside the number `k`.

## The version for finite groups is equivalent to the open problem

Let (b') be (b) for finite groups `K` only. Then a computable map with (a) and (b') exists if and only if some group is not weakly sofic.

*Only if.* The proof of the route, read for finite groups.

*If.* Let `G` be a group that is not weakly sofic; we may take it countable. If every `c != 1` stayed away from `1` in some sequence of finite imitations, products of these with the largest of the distances would show that `G` is weakly sofic. So some `c != 1` tends to `1` in every sequence of finite imitations. List `G` as `g_1 = c, g_2, ...`, and let `T_n` be the finite set of true relations `y_i y_j y_l^-1` with `i, j, l <= n`. Suppose that for every `n` there are a finite group `K_n` and values of `y_1, ..., y_n` in it for which `y_1` is not a product of at most `n` conjugates of values of `T_n` and their inverses. For `x` in `K_n` let `L(x)` be the least number of such conjugates with product `x`, and infinity if there is none. Then `d(x, y) = min(1, L(x y^-1)/n)` is a bi-invariant distance. Send `g_i` to the value of `y_i` for `i <= n` and all other elements to `1`. Every product relation of `G` holds up to `1/n` from some `n` on, but `c` keeps distance `1` from the identity. This contradicts the choice of `c`. So for some `n` the word `w = y_1` is a product of at most `n` conjugates of `T_n` in every finite group. In `<y_1, ..., y_n | T_n>` we have `w != 1`, because this group maps to `G` with `w -> c`. The constant map with this presentation satisfies (a) and (b').

So nothing is lost by looking for a family. What may be gained is that nobody has to say which member is the bad one, or to prove for it that `w != 1`.

## The mirror version, for finite groups

For a finite set `R` and a word `w` in a free group `F` let `FAST_k(R, w)` say: in every finite group, for all values of the letters, `w` is a product of at most `k` conjugates of values of elements of `R` and their inverses. Suppose that there is a computable map `M -> (R, w, k)`, with `k` a number, such that

- (a'') if `M` runs forever, then `w` is not `1` in `<X | R>`;
- (b'') if `M` stops, then `FAST_k(R, w)`.

Then some group is not weakly sofic.

*Proof.* Suppose that all groups are weakly sofic. If `M` runs forever, then `w` is not `1` in `<X | R>`, so this group has finite imitations that keep `w` away from `1`. If `FAST_k(R, w)` were true, then `w` would tend to `1` in all of them, by Step 2 of the route. So `FAST_k(R, w)` is false. If `M` stops, it is true. So `M` runs forever exactly if `FAST_k(R, w)` is false. But if it is false, then some finite group with some values of the letters shows it, and a search finds them, since `k` can be computed from `M`. So the halting problem would be decidable. QED

Again the converse holds with a constant map. Here the bound has to be computable from `M`, for example the same for all `M`; a bound that merely exists is not enough for this proof. In the first version it is enough.

## Attempts

- **A film that is cut.** Let the letters describe a run of `M`. If for every `T` there is a finite board with a bi-invariant distance on which every rule is off by at most `1/T` and `w` still has size at least `1/2`, then `w` is not a product of fewer than `T/2` conjugates of relators there, so no `k` works. This happens whenever one wrong frame among `T` costs only `1/T`, or when a counter may overflow at a few points only. So a wrong frame has to hurt at a fixed share of all places.
- **In the mirror version a formula is not enough.** Whether `w` is a product of at most `k` conjugates of relators in the free group itself is an equation in a free group, and this is decidable (Makanin). So for infinitely many programs that stop, finite groups must do with `k` conjugates what the free group cannot do with `k`. A step by step derivation of `w = 1` from a run of `n` steps uses about `n` relators and gives nothing.
- **Without the bound `k` this is known.** There is one finitely presented group in which no algorithm decides which words die in all finite quotients (Slobodskoi, Algebra i Logika 20:2 (1981), 207-230; stated in this form by Bridson and Wilton, "The triviality problem for profinite completions", arXiv:1401.2273, Theorem 2.1). There the damage of a wrong finite board may go to zero as the board grows. The whole distance from there to here is the word "boundedly".
- **Flat boards cannot do it.** If the groups `G_M` for programs that run forever are all amenable, or residually finite, or known to be weakly sofic for another reason, then (b) forces `w = 1` in all of them, and the halting problem would be solved. The picture: from an infinite tiling of the plane cut a large square; only the rim is wrong.
- **No formula can prove (b) for the bad program.** If `w` were a product of `k` conjugates of relators in the free group itself, then `w = 1` in `G_M`. So for the bad `M` the equation `w = product of x_i r_i^(+-1) x_i^-1` with `k` factors has a solution in every finite group and none in the free group. That equations over free groups can behave like this is, as we remember it, the result of Coulbois and Khelif, "Equations in free groups are not finitely approximable", Proc. Amer. Math. Soc. 127 (1999), 963-965. We have not re-read the paper and do not know an example of the special shape needed here.
- **What would revive it.** A rule that checks itself: a local pattern whose damage at one place forces damage at a fixed share of all places. This is what compression does for nonlocal games.
