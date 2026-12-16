---
rg: 2
id: only-known-inclusions-from-four-separations
kind: route
title: Four separating groups and the known ones decide all twenty ordered pairs
target: approximation-classes-have-only-known-inclusions
requires: [sofic-implies-hyperlinear, sofic-implies-linear-sofic-over-every-field, linear-sofic-implies-weakly-sofic-over-every-field, finitely-presented-sofic-non-mf, fp-surjunctive-mf-nonhyperlinear-group, c-linear-sofic-nonhyperlinear-group, weakly-sofic-not-c-linear-sofic, hyperlinear-non-weakly-sofic-group, mf-non-weakly-sofic-group]
---

Notation as in the target. The first three requirements give `S <= H`, `S <= L` and `L <= W`, hence `S <= W`. It remains to
refute the other 16 ordered pairs. If `X <= Y`, a group in `X` and outside `Z` shows that `Y` is not in `Z`; if `Z' <= Z`, it
also shows that `X` is not in `Z'`.

1. A sofic group that is not MF: `S`, `H`, `L`, `W` are not in `M`. (4 pairs)
2. A group in `M` and not in `H`: `M` is not in `H`. (1)
3. A group in `M` and not in `W`: `M` is not in `W`, `L` or `S`. (3)
4. A group in `L` and not in `H`: `L` is not in `H` or `S`, and `W` is not in `H` or `S`. (4)
5. A group in `W` and not in `L`: `W` is not in `L`. (1)
6. A group in `H` and not in `W`: `H` is not in `W`, `L` or `S`. (3)

That is 16 pairs.
