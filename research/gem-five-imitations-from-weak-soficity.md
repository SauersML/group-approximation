---
rg: 2
id: gem-five-imitations-from-weak-soficity
kind: route
title: The direct product of a group that is not weakly sofic with the hotel group has none of the five properties
target: gem-one-group-defeats-five-imitations
requires: [non-weakly-sofic-group-exists, hotel-with-eleven-moves-has-no-matrix-imitation, linear-sofic-implies-weakly-sofic-over-every-field]
---
Let `A` be a countable group that is not weakly sofic, and `B` the group of `hotel-with-eleven-moves-has-no-matrix-imitation`. It has eleven generators, so it is countable. Let `G = A x B`. Each of the five properties passes to subgroups, by restricting the maps.

- `G` contains `A`, so `G` is not weakly sofic.
- Every group that is linear sofic over some field is weakly sofic, by `linear-sofic-implies-weakly-sofic-over-every-field`. So `G` is not linear sofic over any field.
- `G` contains `B`, so `G` is not sofic, not hyperlinear and not MF.
