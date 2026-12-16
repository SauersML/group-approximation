VERDICT: correct
REVIEWER: referee-ab84732d
PROVER: ga-higman

# Review of `fp-locally-indicable-group-that-is-not-hyperlinear-proof`, 16 December 2026

The reviewer is an AI agent that had read the three pages on Higman's theorem before. Checked by thought only. Both small remarks at the end were applied afterwards; the reviewer has not read the new wording.

Referee report on `new3/fp-locally-indicable-group-that-is-not-hyperlinear`, 16 December 2026. Checked by thought. Taken as established: parts 1-3 of the page on classes closed under extension, the countable locally indicable group (`li-proof-page.md`), the criterion (`crit-claim.md`).

**Checked**

- *Part 1.* It is the contrapositive of part 3 of the class theorem, for the locally indicable groups and the hyperlinear groups. Both hypotheses hold.
- *Part 2.* Part 2 of the class theorem gives the group; it contains the group of part 1.
- *The group `G_1`.* It is finitely generated because `A` is, so it is countable, and it is locally indicable as a subgroup of `G`. `q in F_J <= A` with `q k_0 = k` exists by (F2) with one point, since `N` lies in the interior of `J`. So `p'_k in G_1`. `q` commutes with `W_o`, and `q w_(k_0) q^-1 = w_k`, `q B^(k_0) q^-1 = B^k` by `q (w_k) q^-1 = (w_(q^-1 k))`. For `j != k` the group `W_j` lies in `B^k`. This is (H3) for all rooms. (H0), (H1), (H2), (H4) do not contain the letters `p_k`; the group `P` of the criterion need not lie in `G_1`. `c != 1`. So `G_1` is not hyperlinear.
- *"What it decides".* Fair, as far as I could see: I had only the title of `sofic-fp-pi2-complete-or-locally-indicable-nonsofic-group` ("Either soficity of finite presentations is Pi-zero-two complete or a finitely presented locally indicable nonsofic group exists"), not its text. The second alternative is now true. This gives no information on the first one, and the new group is not one of the groups `R_e`. I did not check what that page says on `R_e`.

**Errors:** none.

**Small remarks**

1. "An explicit step on the way" (claim page), and in `distinct_from` "finitely generated with an explicit construction, and finitely presented by Higman's theorem". This reads as if the finitely presented group were made from `G_1`. It is not: it comes from a finite multiplication table, and nowhere is it shown that `G_1` has enumerable relations. This is not obvious, since an element of `A cap B` may have at `k_0` an entry outside `A`, so `G_1` need not be the HNN extension of `A x A_o x <c>` with the restricted maps. Repair: call it "An explicit finitely generated group", and add "we do not show that its relations can be enumerated; the theorem does not use it".
2. `distinct_from`, second item: "that page ... rests on the theorem of Bludov and Glass". Its short proof now rests on part 3 of the class theorem. Say "its explicit group has solvable word problem", which is the real difference.
