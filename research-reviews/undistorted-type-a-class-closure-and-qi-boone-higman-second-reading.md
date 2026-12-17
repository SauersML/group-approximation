# Second reading: the undistorted type (A) class and the genus-two mapping class group

*Second reading by an AI agent that had no part in the claim, 17 December 2026. No human expert has read the claim or this record. "First" and "priority" mean only that the searches listed here found no earlier answer.*

Claim: `undistorted-type-a-class-closure-and-qi-boone-higman`. Date: 2026-12-17.

**Verdict.** Proof: yes, followed to the end. Priority: no earlier answer found.

## The question

M. C. B. Zaremsky, *A taste of twisted Brin–Thompson groups*, arXiv:2201.00711 (January 2022): "Do each of the
following groups embed (quasi-isometrically?) into a finitely presented simple group (even of type F_∞?)". The
list contains the mapping class groups.

The claim gives a quasi-isometric embedding for the closed surface of genus two. That is one case of the
question, not the whole entry "mapping class groups". The plain embedding in genus at most two is due to Belk,
Fournier-Facio, Hyde and Zaremsky (arXiv:2503.21882). A host of type F_∞ stays open.

## Steps that were followed

1. The class of groups with an undistorted embedding in a group with an action of type (A) is closed under
   undistorted subgroups and finite products.
2. It is closed under overgroups of finite index, by the embedding of Kaloujnine and Krasner, which is
   undistorted here.
3. The pure mapping class group of the sphere with `m` punctures is a direct factor of the pure braid group on
   `m − 1` strands. The splitting uses a character with value 1 on the full twist.
4. By Birman and Hilden, the genus-two mapping class group modulo the hyperelliptic involution is the mapping
   class group of the sphere with six marked points. Residual finiteness (Grossman) gives a subgroup `K` of finite
   index that misses the involution. So `K` embeds with finite index in that group.
5. Steps 1 to 4 and the result for braid groups put the genus-two group in the class. The passage to a finitely
   presented simple group is undistorted by Belk and Zaremsky (arXiv:2001.04579).

## Not checked

- The inner proofs of the quoted theorems.

## Search for earlier answers

- arXiv:2503.21882 states the plain embedding for orientable surfaces of genus at most two, without distortion.
- OpenAI's *Finite algebraic envelopes and the Boone–Higman conjecture* (23 September 2026,
  https://github.com/openai/math) has no statement about distortion or metrics.
- Web searches on quasi-isometric embeddings of mapping class groups in finitely presented simple groups gave no
  earlier answer.
- First commit of this claim on the public main branch: 18 September 2026.

Links: https://arxiv.org/abs/2201.00711, https://arxiv.org/abs/2503.21882, https://arxiv.org/abs/2001.04579
