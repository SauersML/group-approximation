# Tiles in torsion groups: which known methods stop, and why

Status 2026-12-16. The question (Chou, Weiss; Kourovka 8.9): does every finite subset of a group G lie in a finite set T such that G is a disjoint union of left translates of T? Root page: `every-group-is-monotileable`. Here all elements of G have finite order, G is infinite and finitely generated.

## Three kinds of infinite torsion groups

1. **Residually finite ones** (Grigorchuk, Gupta and Sidki, Golod and Shafarevich). Settled long ago: a finite quotient in which a given finite set stays injective gives a tile.
2. **Groups with small supports.** Settled: `micro-supported-groups-are-monotileable`. This includes simple ones, see `simple-torsion-groups-with-folner-tiles`; these are amenable, and the tiles can even be almost invariant.
3. **Groups made by small cancellation over hyperbolic groups** (free Burnside groups of large exponent, Tarski monsters, many others). Open as far as we know. Classical small cancellation groups C'(1/6) are not in this list: they are finite, or cyclic up to finite index, or contain two independent loxodromics on a hyperbolic space (Gruber and Sisto), and then they are settled.

## What stops in the third kind

| method | what it needs | why it stops |
|---|---|---|
| finite quotients | enough of them | a Tarski monster has none; an infinite finitely generated group of bounded exponent has too few (Zelmanov) |
| extensions, unions, free products | smaller pieces that are settled | a Tarski monster is simple, and its proper subgroups are cyclic |
| small supports | nontrivial elements supported in every open set | proved: the group then has elements of arbitrarily large order, `micro-supported-groups-have-unbounded-exponent`. So bounded exponent is excluded. If all abelian subgroups are cyclic it is excluded too, since elements with disjoint supports commute |
| one or two long loxodromic elements (MacManus and Mineh; our pages on hyperbolic spaces) | an element of infinite order | there is none |
| ping-pong on any space, with any number of players | the hypotheses of `ping-pong-tile-lemma` | proved: they force an element of infinite order, `ping-pong-tiles-exclude-torsion-and-amenability` |
| almost invariant tiles (Ornstein and Weiss) | amenability | free Burnside groups of large odd exponent are not amenable (Adian), nor are Ol'shanskii's Tarski monsters |
| a tile that moves freely | exchanges of tiles that move one hole anywhere | impossible in every group, Attempt 1 on the root page |

The two entries marked "proved" have complete proofs on their pages. The remark on abelian subgroups: in an infinite Hausdorff space without isolated points there are two disjoint nonempty open sets, and inside one of them two disjoint ones again, and so on. So a micro-supported group contains infinite direct sums of nontrivial cyclic groups.

## What does not stop

The ping-pong lemma chooses for *every* group element one translate, by a rule that looks only at a direction. This rule is what creates an element of infinite order. A tiling does not need a rule. It is enough to peel finite sets, one element at a time. The next section is new here; it is short, and it has a complete proof, but it was not yet read by a referee.

**Peeling lemma.** Let G be a group, F a finite subset, z_1, …, z_k in G, Z = {z_1, …, z_k} and T = F ∪ Z. Put Q_i = (z_i⁻¹T \ {1}) T⁻¹ Z. Suppose that every nonempty finite set B ⊂ G contains an element x such that for some i the set xQ_i contains no element of B except possibly x. Then T is a tile of G.

*Proof.* Let B be finite. Removing such elements one after the other we get an order x_1, …, x_n of B and indices i(m) such that x_mQ_{i(m)} contains none of x_1, …, x_{m−1}. Go through m = 1, …, n. If x_m lies in a translate chosen before, do nothing. Otherwise choose the translate cT with c = x_mz_i⁻¹, i = i(m); it contains x_m. It is disjoint from every translate c'T chosen before, where c' = x_lz_j⁻¹ with l < m and j = i(l): if ct = c't', then ct ≠ x_m, since x_m was not covered. So z_i⁻¹t ≠ 1, and x_l = c'z_j = x_mz_i⁻¹t t'⁻¹z_j lies in x_mQ_i, a contradiction. So every finite set B is covered by disjoint translates of T. By compactness of {0, 1}^G the same holds for G. ∎

The hypothesis is about finite sets only, so it does not exclude torsion. It still excludes amenable groups when T has at least three elements.

**Plan for groups of the third kind.** Let H be a hyperbolic group and Ḡ = H/⟨⟨wⁿ⟩⟩ with n large. In H a fixed positive proportion of the elements of every finite set can be peeled. One would like to carry this over to Ḡ with a *random section*: a random map s : Ḡ → H with s(g) over g, such that for each g in Ḡ and each generator a the probability of s(ga) ≠ s(g)a is at most η. If η is small compared with the constants of H, the peeling hypothesis passes from H to Ḡ. The errors add up along a sequence of quotients. So a limit group in which every element has finite order would be reached if η tends to 0 as n grows. *Open point:* the existence of these random sections. Idea: cut each long relator loop at a random place on its far side.
