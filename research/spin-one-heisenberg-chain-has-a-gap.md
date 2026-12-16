---
rg: 2
id: spin-one-heisenberg-chain-has-a-gap
kind: claim
title: "On rings of even length the energy gap of the antiferromagnetic spin-one Heisenberg chain stays above one positive constant, however long the ring is (OpenAI)"
---
**ESTABLISHED (literature import)** by `spin-one-heisenberg-chain-has-a-gap-via-openai`. The theorem is due to
OpenAI, [*The periodic spin-one Haldane gap*](https://github.com/openai/math/tree/main/preprints/The-periodic-spin-one-Haldane-gap-September-24-2026), 24 September 2026.

**In plain words.** Put small quantum magnets on a ring and let neighbours prefer to point in opposite ways. How much energy does the first excitation cost if the ring gets longer and longer? For magnets of spin one half it can be made as small as one likes. Haldane predicted that for spin one a fixed amount is always
needed. This is now proved for rings with an even number of magnets.

**Statement.** Let `S^x, S^y, S^z` be the spin-one matrices of size three. For even `L >= 4` let `H_L` be the sum over the `L` neighbouring pairs `j, j + 1` of the ring of `S^x_j S^x_(j+1) + S^y_j S^y_(j+1) + S^z_j S^z_(j+1)`, a matrix of size `3^L`. Let `g_L` be the difference between the two smallest different eigenvalues of `H_L`. Then:
1. For every even `L >= 60` the smallest eigenvalue is simple, and `g_L > (4/105) log(80/79)`.
2. For every even `L >= 2304` one has `g_L > log(20)/784`.

So there is one positive number that is a lower bound of `g_L` for all even `L >= 4`; its value for `L < 60` is not given.

**History, as told in the paper.** Haldane made the prediction in 1981. That chains of half-odd-integer spin have small excitations goes back to Lieb, Schultz and Mattis and to Affleck and Lieb. Affleck, Kennedy, Lieb and Tasaki proved a gap for a spin-one chain with another interaction, and Yarotsky for all interactions close to that one.
Numerical work of White and Huse gives a gap of about `0.41` for the chain treated here. Batista and Ortiz proposed a proof of the gap in 2001. According to the paper, their argument for the gap (in the preprint version) identifies the chain with another one to first order of perturbation theory, and this step gives neither a uniform bound for the error nor a continuation to the original value of the pairing coefficient.

**What it gives us.** No page here depends on it yet.

**Not said.** The lower bounds are far below the numerical value. Rings of odd length and open chains are not treated in this paper. By OpenAI's list, a companion paper of the same day has a gap for open chains of odd length with a certain field at the ends; we have not read it.
