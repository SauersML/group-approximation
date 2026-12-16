VERDICT: correct
REVIEWER: a60d358b7fa81f0e7, a3a31c083d2e064af, a85ef54232dba6400, a8e2e076132206a89
PROVER: ga-nonsofic

Four fresh AI referees read the route on 2026-12-15, each asked to break it. The first three worked at the same time and did not see each other's reports. All re-derived every step by hand and found no gap.

Checked by computation:
- the commutator identity of section 1 and the decomposition of `s'` on levels up to 4 or 5 of the tree;
- the order of the image of `H` on levels 2 and 3 is `60^6` and `60^31`, as `H = H wr Alt(X)` predicts (two independent Schreier--Sims programs);
- the relations of section 3 in finite truncations of each vertex group separately, and in the action of `N` on the 6-regular tree.

Checked at the source: Theorem 1 of Elek--Szabo, arXiv:1010.3424, and Theorem 1.2 with the definitions of Bartholdi--Kaimanovich--Nekrashevych, arXiv:0802.2837. The hypotheses hold. The proofs of these two theorems were not read.

Tests against known cases: a residually finite or LEF group has no compression pair, since a compressor normalizes the image of `C` in a finite group. `N` has no nontrivial finite quotient. An amenable HNN extension that satisfies conditions 1 and 3 but not condition 2 shows that these are compatible with soficity.

Repairs asked for and made: a proof of the remark that `N` is not LEF; the reason why neither `C` nor `N` has property (T); credit to `fully-self-replicating-tree-groups-give-fg-tits-hosts`, which builds the same amalgam. The fourth referee checked the identification with that node.

Weakest point: none of the referees named one inside the route; it rests on the two cited theorems.
