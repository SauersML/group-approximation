# Counting pictures instead of comparing them

**The question.** A group is given by a few letters and a list of rules, perhaps endless, such as `ab = ba`. A *picture* of it
consists of `d` numbered dots and, for each letter, one arrow from every dot, so that each letter permutes the dots. The rule
`ab = ba` holds at a dot if both routes, first `a` then `b` and first `b` then `a`, end at the same dot. The picture is *exact* if
every rule holds at every dot. It is an *almost picture* if the rules in a chosen finite part of the list fail only at a small share
of the dots. Can every almost picture be repaired by moving a few arrows, perhaps after adding a few dots?

If yes, the group is called flexibly stable. The usual way is to take an almost picture and look for an exact one close to it.
Here we do not look at any single picture. We count.

![Left: a cloud of almost pictures that a few discs around the exact pictures cannot cover. Right: clusters around exact pictures and one cluster without an exact picture](counting-pictures.svg)

**The idea.** Draw a small disc around every exact picture, also around those with a few more dots. If all almost pictures can be
repaired, the discs cover them. A disc holds many pictures, but on the ruler of the next paragraph a small disc and a few extra dots
count for almost nothing. So on that ruler the almost pictures cannot outnumber the exact ones. If they do, some almost picture is
far from every exact one, and we know this without having seen it. (The drawing is a sketch, not data.)

**The right ruler.** Giving the dots new numbers turns one picture into up to `d! = 1 * 2 * ... * d` pictures. So we measure in
powers of `d!`. Write the number of almost pictures as roughly `(d!)^(1 + b)` and the number of exact ones as roughly
`(d!)^(1 + t)`, for large `d` and an ever smaller share of failures. The numbers `b` and `t` belong to the group. They say how much
freedom is left after renumbering.

**An example to check by hand.** For the group of two commuting letters an exact picture is a pair of commuting permutations. There
are `d!` times `p(d)` such pairs, where `p(d)` is the number of ways to write `d` as a sum, ignoring order: 3 = 2 + 1 = 1 + 1 + 1, so
`p(3) = 3`. This gives 2 * 2 = 4 pairs for `d = 2`, 6 * 3 = 18 for `d = 3` and 24 * 5 = 120 for `d = 4`. As `p(d)` is tiny compared
with `d!`, we get `t = 0`: no freedom apart from renumbering.

## The table

| Group | almost: b | exact: t | Can every almost picture be repaired? |
|---|---|---|---|
| free group on n letters | n - 1 | n - 1 | yes, there are no rules |
| two commuting letters, Z^2 | 0 | 0 | yes |
| BS(1,2), one letter doubles the other | 0 | 0 | yes |
| closed surface with g >= 2 holes | 2g - 2 | 2g - 2 | yes |
| infinite amenable group without finite quotients | 0 | -1 | **no, and the count shows it** |
| some products of alternating groups | at least 1 | at most 0 | **no, and the count shows it** |
| SL_3(Z) | 0 | 0 | not known; without extra dots: no |
| two free letters and a third that commutes with both | 1 | 1 | **no, but the count is silent** |

*Words in the table.* Amenable: the group has large finite pieces with comparatively little boundary, like a square grid. Finite
quotient: a finite group with more than one element that one gets by adding rules. SL_3(Z): the 3 by 3 matrices of whole numbers
with determinant 1. The value -1 means `(d!)^0 = 1`: the only exact picture is the one in which every arrow is a loop.

Proofs and sources: [the table](../../research/action-densities-of-well-known-groups.md),
[the alternating groups](../../research/alternating-products-more-almost-actions-than-true.md).

## What is proved

1. **The count is a test.** If a group is flexibly stable, then `b = t`
   ([statement](../../research/almost-action-density-bounds-permutation-stability.md)).
2. **The total count can be blinded.** Add enough free letters that commute with the group, and the two totals agree, whatever the
   group was. So one should sort the pictures first. The *local view* of a dot is the list of the short words that lead from it
   back to it. Count only pictures with nearly the same *mixture*, that is, the same share of dots for each local view. This finer
   count is still a test, and it is not blinded in this way
   ([statement](../../research/total-action-counts-can-hide-instability.md)).
3. **For amenable groups the finer count decides.** Equal numbers for every mixture are then the same as stability. This is a
   translation of a theorem of Becker, Lubotzky and Thom.
4. **Without extra dots, equal numbers are not enough in general.** For SL_3(Z) the numbers agree for every mixture, and still some
   almost pictures cannot be repaired without adding dots. That SL_3(Z) shows the limits of local views was remarked by the same
   three authors.
5. **With extra dots, equal numbers for one mixture are not enough.** Take the last row of the table and the pictures in which almost
   no dot is led back by a word unless the rules force it. For this mixture the numbers agree, and yet some of these pictures cannot
   be repaired, by a theorem of Ioana. Whether the numbers agree for the other mixtures of this group is not known to us
   ([statements for 3, 4 and 5](../../research/equal-action-counts-do-not-give-stability.md)).

**Why it can be silent.** The ruler `d!` measures freedom: how many choices there are per dot. When the rules leave no freedom, all
kinds of pictures come in about the same number, the good and the bad. Then the count notices only one thing: that there are no
exact pictures with the given mixture at all.

## A finer ruler

`d!` counts free choices of arrows. There is a finer ruler, `2^d`: the number of ways to write a label 0 or 1 at each of `d` dots.
On it one cannot count pictures, because moving a small share of the arrows already gives more pictures than any power of `2^d`. So
we count *kinds*: the largest number of pictures no two of which become nearly equal after renumbering. This is a test too: if
every almost picture can be repaired, there are not more kinds of almost pictures than there are exact pictures up to renumbering
with `d` dots or a few more.

| Ruler | It counts | An example where it is the first to notice a difference |
|---|---|---|
| Are there exact pictures at all? | existence | infinite amenable groups without finite quotients |
| powers of `d!` | choices of arrows | some products of alternating groups |
| powers of `2^d` | choices of labels | a group of lamps, see below |
| none of these three | | two free letters and a third that commutes with both |

Each row is about one suitable mixture. *The group of lamps.* Take a group P whose finite pictures come in very different sizes with
wide gaps between them, and hang a lamp, on or off, at each of its elements. In a gap there is an almost picture in one large piece
that holds together firmly. Labels on its dots give about `2^(d/2)` kinds. The exact pictures of that size consist of many small
pieces, and labels on many equal small pieces give far fewer kinds. The ruler `d!` sees no difference there.

For the last row the finer ruler fails for the opposite reason: both numbers of kinds are larger than every power of `2^d`. So `d!`
is too coarse for this group and `2^d` is too fine. For amenable groups the number of kinds stays bounded
([statements and proofs](../../research/rulers-for-counting-almost-actions.md)).

## Open

- Is there a group with equal numbers for every mixture that is not *flexibly* stable, that is, not even with extra dots?
- Is `b` always at least the first L2-Betti number of an infinite group, a standard measure of its freedom? This is known for some
  classes ([statement](../../research/free-by-cyclic-groups-have-many-almost-actions.md)).
- Is there a ruler that notices the difference for two free letters and a third that commutes with both?
- Does `2^d` see something for a group without lamps, for instance for P itself?

**What it does not do.** Some pictures always exist, for example the one with loops only. The count does not say whether every group
has almost pictures in which almost no dot is led back by a word unless the rules force it. Groups that have them are called sofic.

*Status.* The statements behind this page were read by independent AI agents, and so was an earlier version of the page, without the
section on the finer ruler. Nothing is formalised.
