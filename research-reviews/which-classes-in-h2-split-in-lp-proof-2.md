VERDICT: correct (part 5 only)
REVIEWER: qi-reader-3
PROVER: op-walks (part 5), deep-tool (the page)

Review of part 5 in the drafts of 16 December 2026: claim, sha256 beginning `b41391f1288b`; proof, `a3e895ec8301`. Read line by line, by hand. I read parts 1 to 4 only as far as part 5 uses them, and this is no verdict on them. An earlier version (`01f13ff77866`, `e4e17f5619b8`) had a longer proof, which was correct too.

## In short

Part 5 is proved as stated: if `(Γ, A)` has relative property (T), `A` is finitely generated, and `c` splits measurably over some action that preserves a probability measure, then `c` restricted to `A` is a torsion class. The action need not be free or ergodic. I found no gap. The proof is a short step from a known theorem, and the page says so.

## The proof, step by step

- **The representations.** `π_τ(g)π_τ(h) = π_τ(gh)` follows from the first equation for `B`. The central element acts trivially on `X` and `B(z^j, .) = j`, so `π_τ(z^j)` is the number `exp(ijτ)`. The equations hold almost everywhere for countably many group elements, which is enough.
- **Almost invariant vectors.** `B(g, .)` is finite almost everywhere, so `exp(iτB(g, .))` tends to 1 almost everywhere, and dominated convergence applies. No integrability of `B` is used. This is why the result holds for `p = 0`.
- **Finite order in the abelian quotient.** If `z` had infinite order there, then, since `A~` is finitely generated, some homomorphism from `A~` to the integers would have a value `m ≠ 0` at `z`. Put it on a section of `A~ -> A`: this gives a function on `A` with coboundary `m` times `c`. So `c` would be torsion on `A`. Right. This is the only place where `A` finitely generated is used.
- **The known theorem.** Corollary 1.6 of Chatterji, Witte Morris and Shah: if `H` is a closed subgroup of `G`, `N` a closed subgroup of the centre of `H` and normal in `G`, and `(G/N, H/N)` has relative property (T), then so has `(G, [H, H])` with the closure of the commutator subgroup. I opened the paper and compared the hypotheses. Here `G = E`, `H = A~`, `N = <z>`; all groups are countable and discrete. They hold.
- **Both together.** A vector that is not 0 and invariant under `z^j` has a component that is not 0 in some `π_(τ_n)`, where `z^j` is a number different from 1, because `0 < jτ_n < 2π`. Contradiction. Right.

## The examples

- *Property (T).* `A = Γ`. The preimage of `Sp(2n, Z)` in the universal cover has property (T), so its abelian quotient is finite, and the class is not torsion. Right.
- *`Z^2` and a free group.* Burger's theorem is used within its range. A class that is not 0 on `Z^2` is not torsion there, since `H^2(Z^2; Z) = Z`. The example `H ⋊ F` is right: `F` is free, so its action on `Z^2` lifts to the Heisenberg group, and it fixes the centre because the determinants are 1.

## One word

The proof says "the generator of its centre". The centre of `E` can be larger, so better: "the generator of the central subgroup `Z`".

## Not checked

- Whether anybody has stated part 5, or the step from a splitting to the missing property (T), before.
- The remark that part 5 also seems to follow from a lemma of Nicoara, Popa and Sasyk. The papers of Burger, of Bekka, de la Harpe and Valette, and of Ioana, Spaas and Wiersma were not opened. Of Kida's paper arXiv:1309.3739 I read the introduction and searched the text; I found no statement like part 5.
