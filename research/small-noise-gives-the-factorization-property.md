---
rg: 2
id: small-noise-gives-the-factorization-property
kind: claim
root: true
title: "A countable group has Kirchberg's factorization property exactly if positive Hilbert-Schmidt operators can almost commute with it, compared with how far the group moves them"
distinct_from:
  quantum-walks-on-recurrent-graphs-can-be-imitated: "That page applies the criterion of this page to groups of operators with finite range; here is the criterion itself."
---

`G` is a countable group, `pi` a unitary representation of `G` on a Hilbert space `H`, and `A` a positive Hilbert-Schmidt operator on `H`. `|| ||_2` is the Hilbert-Schmidt norm. Put

    noise(g)  = || pi(g) A - A pi(g) ||_2,        signal(g) = || (1 - pi(g)) A ||_2.

Always `noise(g) <= 2 signal(g)`. The question is whether the noise can be much smaller than the signal.

**Theorem 1.** For a countable group `G` the following are equivalent.

1. `G` has Kirchberg's factorization property.
2. For every `h` in `G` other than 1, every finite subset `F` of `G` and every `eps > 0` there are `pi` and `A` with `signal(h) > 0` and `noise(g) <= eps signal(h)` for all `g in F`.

In particular a group with 2. is hyperlinear.

**Theorem 2 (the same for permutations).** For a countable group `G` the following are equivalent.

1. `G` acts on a set with an invariant mean such that for every `h` other than 1 the fixed points of `h` have mean 0.
2. For every `h` in `G` other than 1, every finite subset `F` of `G` and every `eps > 0` there are an action of `G` on a set `X` and a function `f >= 0` on `X` with finite support, such that for all `g in F`

        sum over all x of |f(gx) - f(x)|^2   <=   eps * (sum over all x with hx != x of f(x)^2),   and the right side is not 0.

In particular a group with 2. is sofic (Elek and Szabo), and it has the factorization property.

**The point.** The signal may be tiny compared with `||A||_2`. The usual criteria ask for a signal that stays away from 0 when `||A||_2 = 1`. A permutation of the integers that moves only two points gives a signal that tends to 0 when the window `f` gets wider. If the window also fades out slowly, the noise tends to 0 faster, and that is enough.

**In plain words.** Put a token on a random place of a long line, more often in the middle than near the ends. You want to find out whether somebody has exchanged the places 3 and 6. One token will hardly ever stand there. So put many tokens, independently. The more tokens, the better you see the exchange; but the more you also notice that the line has ends, because a shift of the line changes the distribution of the tokens a little. On a line of length `n`, about `n` tokens are needed to see the exchange, and the ends are noticed only with about `n^2` tokens. Between `n` and `n^2` there is room. So a line can be replaced by finitely many positions of tokens, and all permutations of the integers with bounded displacement can be imitated by finite shuffles.

**Corollary (an inequality for simple groups).** Let `G` be a finitely generated simple group without the factorization property, for example one that is not hyperlinear, and let `S` be a finite set of generators. Then there is a constant `c` such that for every unitary representation of `G` and every positive Hilbert-Schmidt operator `A`

    max over s in S of signal(s)   <=   c * max over s in S of noise(s).

**The inaudible elements.** Call `h` *audible* if it satisfies the condition in 2. of Theorem 1 for all `F` and `eps`. The elements that are not audible form a normal subgroup, and `G` has the factorization property if and only if this subgroup is trivial.

**What was known.** The proof is a short variation of a known method: add a trivial representation and take tensor powers (Kirchberg; Radulescu; Elek and Szabo). The only new thing is that the number of factors is chosen after the signal, which may tend to 0.

- Closest to Theorem 1: *Hyperlinearity via amenable near representations*, [arXiv:2504.10988](https://arxiv.org/abs/2504.10988). Theorem D says that `G` has the factorization property if and only if it has a unitary representation `pi` with an invariant state on all bounded operators that vanishes at `pi(g)` for all `g != 1`; its long form at the end of the paper has a version in which the state only has to see each `g != 1`. We use Theorem D.
- Closest to Theorem 2: Abert and Elek, [arXiv:1105.3200](https://arxiv.org/abs/1105.3200), Proposition 5.1: for soficity it is enough that no `h != 1` has fixed points of full mean. In 2. of Theorem 2 they may have full mean.
- For permutations of the integers, and of graphs on which the random walk is recurrent, invariant means on the finite subsets that give full weight to the sets containing any given point were found by Juschenko and Monod, [arXiv:1204.2132](https://arxiv.org/abs/1204.2132), and by Juschenko, Nekrashevych and de la Salle, [arXiv:1305.2637](https://arxiv.org/abs/1305.2637). They also give soficity, see `notes/new-branches/symmetries-of-infinite-graphs.md`, Remark C. The argument with tokens is simpler, but it says nothing about amenability.
- If `A` runs through operators of finite rank between 0 and 1 that tend to 1, and the noise tends to 0, then Voiculescu's quasicentral modulus for the Hilbert-Schmidt ideal is 0 ([arXiv:2107.11924](https://arxiv.org/abs/2107.11924)).

**What we searched** (16 December 2026): this repository; the titles of OpenAI's manuscripts; the web with the words hyperlinear, factorization property, amenable trace, Hilbert-Schmidt, almost commuting, tensor power, second quantization, quasicentral modulus, amenable representation, extensively amenable, sofic; the text of arXiv:2504.10988. We did not find the two theorems in this form.

**Status.** Proved in `small-noise-gives-the-factorization-property-proof`. A first version of the proof used the antisymmetric Fock space; the present one was found by the AI agent that read the first, and the author checked it. No human expert has read it. A page for strangers, with a picture: `notes/new-branches/tokens-on-a-line.md`.
