VERDICT: correct
REVIEWER: ref-2v-hyperlinear
PROVER: two-tapes authors

# Review of two-tapes-mf-via-one-test

**What was refereed.** The route `two-tapes-mf-via-one-test` with the section "Scope" of `research/artifacts/two-tapes-branches/idle-room.md`, SHA-256 `4fd28a8ea67a351c33f14f468cbc5cb552c426cc2a116b30b7c68f9f587eee5a`, as a proof of `brin-thompson-2v-is-not-mf` from `involution-idle-room` and `brin-2v-tracial-collapse`.

**Independence.** I am not an author. I also reviewed both required claims, so this review is not independent of those two.

## Statement

For a fixed finite presentation of 2V there are delta_0 > 0 and C such that, in every dimension, a unitary tuple with relator errors at most delta <= delta_0 in operator norm has all generators within C delta of I. In particular every homomorphism from 2V to the unitary group of a norm matrix corona is trivial, so 2V is not MF in that sense.

## Line by line

1. **Switch generators.** 2V is simple, so the conjugates of one nontrivial transposition generate it. It is finitely generated, so finitely many of these conjugates suffice, and each is an involution. Correct.
2. **A finite presentation on the switches.** 2V is finitely presented, so it also has finitely many defining relators on the new generators, and the squares can be added. Correct.
3. **The test.** By the tracial collapse, applied to this presentation, the hypothesis of `involution-idle-room` holds. Correct. Only the qualitative form is used.
4. **From old to new generators.** Evaluate each switch as a fixed word in the given unitaries. A relator on the switches becomes a word that is trivial in 2V, hence a fixed product of conjugates of old relators and their inverses. Its error is at most a constant times delta. Correct.
5. **Back again.** Each old generator equals a fixed word in the switches, up to a word that is trivial in 2V. So it is within a constant times delta of I. Correct.
6. **Corona.** Unitaries of the corona lift to unitaries, relator errors tend to zero, and so all generators tend to I. Correct. For errors above delta_0 a linear bound holds trivially with C >= 2/delta_0.

## What it depends on

The route needs the normalized HS theorem for 2V, that 2V is simple and finitely presented, and the lemma. If the tracial collapse failed, this route would give nothing. The artifact of the target claim, `two-tapes-non-mf.md`, is a separate argument that I have not read as a whole.

## Problems

None that affects the statement. Some authors include a trace condition in "MF group". Anyone who quotes "2V is not MF" should say that no nontrivial homomorphism to the unitary group of a norm matrix corona exists, which is the stronger form.

**Weakest point.** Step 3, because the whole content is in the tracial collapse.

## Not checked

The published proofs that 2V is simple and finitely presented. Novelty.
