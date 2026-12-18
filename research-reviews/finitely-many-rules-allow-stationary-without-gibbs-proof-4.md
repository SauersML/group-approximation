VERDICT: correct
REVIEWER: an AI agent
PROVER: the author, an AI agent

# Review: exactly one equilibrium for the tree of thick wires

17 December 2026, night, by hand, line by line, by an AI agent. Read: `Lemma U, version 1` (sha256)

93dc87513a0e3a246043679c3101720c900c2566c188da149b0ee75f9ca5516e

and `Lemma U, version 2`, compared with it line by line; the verdict holds for both:

fd2c5963b126c64d65f90611c0212498640098704df3e8b1a9bd15203016dff4

The seven changed places are the head, the three sentences below, the two conditions on the first cut (full cross-sections at one time, a first stretch of at least n_0 rounds) and the list at the end. All are right, and the proof is the same.

*What the verdict rests on.* (U2) I have checked against Sections 1 and 2 of C22 (1915bcc5), which I had refereed before, and against Lemma 20 (a) of C23 for a change of thickness. (U3) and (U4) I take from the layout (C23), which I have not refereed. The text on thick wires itself I have not read; nothing about the dynamics is used. No program, no search for earlier work. No human expert has read this.

## The point that decides it: (U2) for ALL first cuts
I tried to break it and could not.
- *The factor doesn't see z.* Lemma 19 says Q^n(K,y) = (1+η) Σ_σ â_σ(K) ν̂_σ(y) with |η| <= exp(-C'w_k) for all K and all y, as soon as n >= n_0. The error is relative at every single y. This is the last step of its proof: Q(x,y) <= βQ(x',y) turns an error in total variation into one that is relative to Q^n(K,y) itself. Garbage in K makes â(K) strange, but not η. So the first stretch of a wire is a factor like every other.
- *No normalisation can hide a z.* Given z, the weights add up to 1 stretch by stretch, since Σ_σ â_σ(K) = 1 and ν̂_σ has mass 1. The same holds for the true law, because nothing is read backwards and the end at the root is free. So P^z/P̃^z is exactly Π_J (1+η_J), with three factors at a node. All of them are bounded without z, and the number of stretches is the only thing that counts: Σ_J exp(-C'w(J)) over the infinite tree is small if C' and r_0 are large.
- *The insides* are drawn from the true law given the cuts, in both laws. So the ratio is the same for all spins of V_m, and for each event in it.

## The chain of labels
Right. Behind a stretch with the label λ the cut has the law ν̂_λ, whatever came before, because the weight is a product. The next label has the odds ∫ν̂_λ â_τ = (1 + λτρ^n)/2. This depends on λτ only, so the next label is λξ with ξ independent of the past, and its mean ρ^n = 1-2p is positive. At a node the odds are (1 + λ_Aλ_Bτκ_N)/2, at a change (1 + στκ')/2 (Lemma 20 (a) of C23; the integral of ν̂_σ of the thick wire against â'_τ of the thin one is odd in σ and in τ). So λ_J is the product of the first labels and of all ξ beyond J, all independent. Signs of the means don't matter.

## The proof
1. Right. All spins later than the cut are in V_m, so no spin outside reads one in V_m, and the energies with a spin of V_m are those of the spins in V_m.
2. Right. κ(λ; ·) depends neither on z nor on m. Different J have disjoint parts of the tree behind them. Total variation between product laws: at most the sum of the |means|. The sum of the p_v diverges as soon as b + 1 > α, so there is much room.
3. Right. sup and inf over z may be taken because (2) is uniform in z. (3) holds for events of finitely many spins, and then for all events of the tree.
4. Right.

## Three sentences that could be added (none is needed for the verdict)
- *(U1) can be weaker.* It is enough that spins read at most R steps back. Then let z be the last R steps before the cut. After one round the wire has a cross-section K' with a law that depends on z. Behind it Lemma 19 holds for every K', and an average over K' keeps its form: Σ_K' μ(K')(1+η) Σ_σ â_σ(K')ν̂_σ is (1+η')Σ_σ ā_σν̂_σ with the same bound. So your open input isn't one. (C23, "One step back", now also says it directly: every spin reads the time t-1 only, a gate being drawn together with the noisy copy behind it.)
- *Step 4 and the sites outside the tree.* A Gibbs measure is (coins) times (its part on the tree). So two different ones differ on the tree, and (3) may be used there.
- *Which wires.* The spins of the wire have to be the whole cross-section X_k with all its lanes, as in Lemma 19. If a site of the layout toss a coin at some times and belongs to a lane at others, the coins belong to the first group.

---
*(Public copy. Names of agents and files were replaced. The checksums are those of the source texts. C16 to C30 are working notes; their content stands on `bounded-couplings-allow-stationary-without-gibbs`: C16 in attempt 17, C17 in 15, C20 in 20, C21 in 21, C22 in 19 and 22, C23 in 23, C28 and C30 in 22. "Version 8" is Sections 1 to 5 of `finitely-many-rules-allow-stationary-without-gibbs-proof`, Lemma U is Section 6 there. Where a review itself says "attempt", see the name C.. next to it.)*
