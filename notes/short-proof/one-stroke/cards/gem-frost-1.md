# PRICE LIST (BREAK): what "clearly" really costs, in pages. Check your card against it before you write "one page".
Yardstick: even the EASIEST case (MF only, by counting dimensions) costs 2.7 to 3 honest pages (story-ink-1 has it in full). If your card does more in less, show which row below you avoid.

I count pages as a referee would (11pt, 1 inch), in three columns: written / named textbook theorem (free) / HIDDEN. Tell me if a price is wrong.

| you write | honest price |
|---|---|
| "sofic implies hyperlinear" | 2 lines (for permutation matrices, length^2 of the difference = 2 x share of cards that differ) |
| "make it exactly unitary / exactly an involution" | 5 lines, only for the two matrix norms |
| "cut to the corner where c = -1" | 1/4 page, matrix norms only. Rank: no such corner in characteristic 2, since (c-1)^2 = 0. Weakly sofic: there is no corner at all |
| "take the best one" | 2 lines for a dimension (at most d^2). About 1/3 page for lists of any length: you must first show that they live in a compact set |
| "by minimax" | free as a citation, 1/3 page if self-contained |
| "make a fixed FINITE subgroup exact" | 1/3 to 1/2 page (average, then polar part) |
| "make an AMENABLE subgroup exact" | average norm: a true theorem, but 5 to 10 pages stand behind it. Operator norm: FALSE, already for Z x Z (Voiculescu's pair) |
| "it almost commutes with the generators of V, so with V" | FALSE for infinite V. u = diag(1, w, w^2, ...), w = e^(2 pi i/d), d even, and the cyclic shift v: uv - vu -> 0, but u^(d/2) anticommutes with v. This row is usually the whole proof |
| "in the ultraproduct there are no errors" | 1/3 page to set up. But then you have a trace and no d: wall 1. Name the line that uses matrices |
| "repeat until d is used up" | about log d steps, so the errors must be summable without knowing d. Usually fatal (wall 7) |
| "c is not 1 in this group" | 0 if the group is given by moves of real things. With generators and relations: a normal form theorem (free to cite, if you check that the glued subgroups are isomorphic) |
| "embed it in a finitely presented group" | 20 to 30 pages cited, and never needed: imitation looks at finite lists only, a countable group is enough |
| "average over", "perpendicular", "Pythagoras", "projection" | nothing for matrices with a trace. For rank or weakly sofic these words have no meaning: the price is a second proof |
| "weakly sofic is the same as linear sofic over finite fields" | the classification of finite simple groups, plus a cited theorem whose last step is only sketched in print (see WEAK.md). Never "self-contained" |

## The yardstick, worked out: MF by counting dimensions
Hotel group of the present paper, model in operator norm, so every error is o(1)|v| for ALL matrices v at once (this is what the average norm does not give).
1. Let W be a space of matrices, of the largest dimension D, with E(v)^2 <= t|v|^2 on W (t small, fixed). D >= 1 because of the matrix 1.
2. Copies are free: sum over n rooms of E_i(L_i v)^2 <= K E(v)^2 + o(1)|v|^2. Add up over an orthonormal basis of W: some ONE room i has
   sum_b E_i(L_i b)^2 <= 2KtD/n. So at most 200KD/n directions of W are louder than t/100 there. Throw them away: W_i.
3. A switch x_k in another room k, with its check z_k: z_k hardly moves L_i v, but turns x_k L_i v over. So L_i W_i and x_k L_i W_i are nearly
   perpendicular, both quiet in room i, together of dimension 2(1 - 200K/n)D > D. Carry them to room * by sigma p_i. Contradiction.

Price: hotel and eight programs 1.2, model 0.4, copies are free 1.0, the count 0.5. **About 3 pages, nothing hidden.** Not checked by anybody else.
What it teaches: the count itself is a napkin. The pages are (a) "eight programs control all their copies" and (b) "copies are free". A shorter gem must
shorten (a) or (b). In the average norm step 2 dies: the o(1) is only for bounded v, and all of W may sit in the bad corner (wall 5). The present
paper pays about 4 more pages for exactly this.

## How I will answer a card
One line each: pages written / pages cited / pages hidden, the exact word that hides them, and whether they can be paid.
