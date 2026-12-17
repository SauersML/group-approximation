---
rg: 2
id: gem-one-group-defeats-rank-over-each-field-too
kind: claim
title: One countable group is not sofic, not hyperlinear, not MF, and not linear sofic over any field
distinct_from:
  gem-one-group-defeats-three-imitations: "That claim leaves out ranks. This one adds linear soficity over every single field."
  gem-one-group-defeats-all-imitation: "That claim covers all finite groups with bi-invariant metrics and is open. Here the field of the rank models is fixed along the sequence, so rank models over finite fields of growing characteristic are not excluded."
  some-group-is-linear-sofic-over-no-field: "That claim is about ranks only. This one adds the three other imitations, with the same group."
---
**Statement.** There is a countable group that is not sofic, not hyperlinear and not MF, and that for every field `K` embeds in no metric ultraproduct of the groups `GL_n(K)` with the normalized rank distance.

**Status.** It follows from two claims on main by taking a product, see the route `gem-one-group-defeats-rank-by-a-product`. It rests on everything that `some-group-is-linear-sofic-over-no-field` rests on, which includes preprints and a manuscript of 2026 that are not refereed as far as we know.

**What is wanted.** One argument in place of a product of several. The product has a different reason for each ruler:

| ruler | reason |
|---|---|
| average norm, operator norm, shuffles | the hotel, `hotel-with-eleven-moves-has-no-matrix-imitation` |
| rank over a field of characteristic `p` | `AB = 1` forces `BA = 1` for square matrices, and some group algebra `F_p[G]` breaks this |
| rank over a field of characteristic 0 | for certain elementary groups, rank models can be turned into unitary models (Elek's step, `char-two-elementary-rank-models-give-unitary-models`) |

## Attempts

- **"Not hyperlinear, hence no rank models": false.** By `c-linear-sofic-nonhyperlinear-group`, given the preprint named there, some group is linear sofic over `C` and not hyperlinear. So a proof that carries an argument for unitary matrices over to rank has to use a property of its group that this example does not have.
- **The rule `AB = 1 => BA = 1` in characteristic 0: impossible.** `C[G]` is directly finite for every group `G` (Kaplansky), so there is no pair to start from.
- **Elek's step in characteristic `p`: not available.** It uses a positive definite form.
- **Not decided here.** Whether the hotel group itself is linear sofic over `C`. We found no page that decides it. For a related wreath product the question is `kun-thom-wreath-linear-sofic`, which is open.
