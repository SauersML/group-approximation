---
rg: 2
id: gem-one-group-defeats-five-imitations
kind: claim
title: One countable group is not sofic, not hyperlinear, not MF, not linear sofic over any field and not weakly sofic
distinct_from:
  gem-one-group-defeats-all-imitation: "That asks for one element that disappears in every imitation by compact groups, with every bi-invariant metric. This only lists the five properties that have names."
  gem-one-group-defeats-three-imitations: "That is known. This adds linear sofic and weakly sofic, and is open."
  every-approximation-class-omits-a-group: "That allows a different group for each property."
  non-weakly-sofic-group-exists: "The two are equivalent, see the text. Here the point is one group for all five."
---
**Statement (open).** There is a countable group that has none of the five properties: sofic (shuffles), hyperlinear (unitary matrices, errors on average), MF (unitary matrices, errors on the worst vector), linear sofic over some field (invertible matrices, errors in rank), weakly sofic (finite groups with any bi-invariant metric).

**It is exactly the conjecture of Glebsky and Rivera.** If some group is not weakly sofic, its direct product with the hotel group is an example: route `gem-five-imitations-from-weak-soficity`. The other direction is clear. So nothing but `non-weakly-sofic-group-exists` is missing, and every road to that claim ends here too.

**Four of the five are known together.** `gem-one-group-defeats-rank-over-each-field-too` gives one group that is not sofic, not hyperlinear, not MF and not linear sofic over any single field, given the preprints named there. Rank models over finite fields whose characteristic grows are not excluded by it, and they are exactly what is left (`non-weakly-sofic-iff-no-large-char-rank-models`).

**What this does not give.** The direct product glues two reasons together. The aim of the search is one reason for all five. `gem-one-group-defeats-all-imitation` asks for one element that dies in every imitation by compact groups; by `gem-all-imitations-die-when-two-do` this is not harder.

## Attempts

Each road to `non-weakly-sofic-group-exists` has its own page. Two of them belong to this search: `gem-non-weakly-sofic-from-rank-burnside`, through groups of bounded exponent, and `gem-fixed-price-in-every-compact-group`, which gives all compact groups at once.
