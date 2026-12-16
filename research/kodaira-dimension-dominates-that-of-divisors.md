---
rg: 2
id: kodaira-dimension-dominates-that-of-divisors
kind: claim
title: "If a positive multiple of the canonical divisor of a smooth connected projective complex variety minus an effective divisor D is pseudo-effective, then the Kodaira dimension of the variety is at least the Iitaka dimension of D (OpenAI)"
---
**ESTABLISHED (literature import)** by `kodaira-dimension-dominates-divisors-via-openai`. The theorem is due to
OpenAI, [*Schnell fiber spaces and good canonical models*](https://github.com/openai/math/tree/main/preprints/Schnell-fiber-spaces-and-good-canonical-models-September-24-2026), 24 September 2026.

**In plain words.** The Kodaira dimension of a smooth projective complex variety measures how many forms of top degree, and of their powers, it has. Suppose one knows only numerically, that is by intersection numbers, that some positive multiple of the canonical divisor is at least as large as a divisor `D`. Does the number of sections of the multiples of the canonical divisor then grow with at least the same power as for the multiples of `D`? Yes.

**Statement.** Let `X` be a smooth connected projective complex variety, `D` an effective Cartier divisor on `X`, and `m` a positive integer such that `m K_X - D` is pseudo-effective, that is, its numerical class is a limit of classes of effective divisors with real coefficients. Then `kappa(X) >= kappa(D)`. Here `kappa(D)` is the Iitaka dimension of `D`: the largest dimension of an image of `X` under the maps given by the sections of the multiples of `D`; and `kappa(X)` is that of `K_X`.

For fibrations one gets: let `f: X -> Y` be a surjective morphism with connected fibres between smooth connected projective complex varieties, `F` a very general fibre and `H` an ample Cartier divisor on `Y`. If `m K_X - f^* H` is pseudo-effective for some `m > 0`, then `kappa(X) = kappa(F) + dim Y`, and there are `r, l_0 > 0` such that `l r K_X - f^* H` has a nonzero section for every `l >= l_0`.

**History, as told in the paper.** The inequality was conjectured by Campana and Peternell, the statement on fibrations by Schnell, who also reduced both to fibres of Kodaira dimension zero, given that a pseudo-effective canonical divisor always has a multiple with a section. Schnell also proved a special case in which the canonical divisor of the base is pseudo-effective. For fibres of Kodaira dimension zero Kim proved the conclusion under further hypotheses, for example if the canonical class of the general fibre contains only one closed positive current. Zou proved it for these fibres without such hypotheses; the paper cites version 4 of Zou's preprint, of December 2025. So by the paper this case, its Theorem 1.1, has also been proved by Zou, and the paper gives another proof of it. We have not opened these works.
The proof here takes good minimal models from another preprint of OpenAI; see `log-abundance-holds-in-characteristic-zero`.

**What it gives us.** No page here depends on it yet. Popa and Schnell had derived the upper bound for the Kodaira dimension of smooth projective families from the conjecture of Campana and Peternell; see `orbifold-iitaka-subadditivity-holds`, where this bound is now proved in another way.

**Not said.** The numbers `r` and `l_0` depend on the case; no uniform choice is claimed.
