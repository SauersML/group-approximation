---
rg: 2
id: general-simpson-conjecture-only-units-are-weak
kind: claim
root: true
title: "Every weak higher category is equivalent to one in which all compositions are strict and only the identities are weak"
---

**OPEN**, as far as our searches of 16 December 2026 show. C. Simpson conjectured it in 1998 (*Homotopy types of strict
3-groupoids*, arXiv:math/9810059). The precise form below is S. Henry's (*Regular polygraphs and the Simpson conjecture*,
arXiv:1807.02627, 2018, Conjecture 6.4.1, "the general Simpson conjecture").

**In plain words.** Arrows can be composed, arrows between arrows too, and so on. In nature the rules, such as `(ab)c = a(bc)`, hold only
up to a further arrow, and those further arrows obey rules up to further arrows, without end. One cannot simply demand all the rules as
equations: then most shapes of spaces are lost, from dimension three on. The conjecture says that the whole trouble comes from doing
nothing. If "do nothing" is only required to be neutral up to a further arrow, every other rule can be an equation.

**Statement for spaces.** A *non-unital infinity-category* is a globular set with all compositions `x #_i y` (for `x`, `y` of any dimensions
above `i` whose `i`-dimensional target and source agree), strictly associative and strictly satisfying the interchange laws, and with no
identities. Let `P+` be the category of polygraphs (free such objects, built by attaching cells) with Henry's weak model structure: the
cofibrations are the inclusions, and the fibrant objects are those in which every equation "one cell unknown" has a solution up to a cell
of the next dimension, which gives weak units and weak inverses. *The inclusion of semi-simplicial sets into `P+` by Street's orientals is
a Quillen equivalence.* So these objects describe exactly the homotopy types of spaces.

**Statement for categories.** The same for `(infinity,n)`-categories, where the cells above dimension `n`, and the units, are marked as
invertible.

## Why this form

There are several forms, because it is not clear what a category without units is. This one makes strict everything that is not itself an
identity, whiskering included, so it is the strongest. It has one test that all agree on: when strict units are added, one gets the usual
strict infinity-categories. A form that makes fewer compositions strict, the *regular* one, is a theorem.

## What is known

- Strict units and strict everything: false. Strict infinity-groupoids do not give the homotopy type of the 2-sphere in dimension three
  (Simpson 1998; the classical argument is that of Eckmann and Hilton).
- Dimension three with one object: A. Joyal and J. Kock, *Weak units and homotopy 3-types*, 2006 (arXiv:math/0602084), in another
  formulation, that of Kock's fair categories.
- **Regular form.** Only diagrams that are topological balls, with a sphere as boundary, get a strict composite; whiskering and horizontal
  composition do not. For infinity-groupoids: Henry 2018. For `(infinity,n)`-categories: C. Chanavat and A. Hadzihasanovic,
  *Semi-strictification of (infinity,n)-categories*, 2025 (arXiv:2507.00146).
- The polygraphs without units form a presheaf category on the shapes of single cells, called plexes (Henry, *Non-unital polygraphs form a
  presheaf category*, arXiv:1711.00744). So no Eckmann-Hilton collapse happens in a free object.

## The wall between the regular and the general form

A single cell need not be contractible. Take two parallel 2-cells `a, a'` from `f` to `g` and two parallel 2-cells `c, c'` from `h` to `k`,
where `h`, `k` start at the end of `f`, `g`. One 3-cell from `a #_0 c` to `a' #_0 c'` fills the difference of two spheres that touch in a
point, and what remains has the homotopy type of a 2-sphere (Henry, 1711.00744, A.8). For balls one can send every cell to a point-like
space and everything fits, by contractibility. For general shapes the space of a cell must be chosen, dimension by dimension, and each
choice depends on ways to cut a diagram into pieces. Two ways differ by a chain of associativity and interchange laws, and nobody has
shown that a closed chain of such laws always acts trivially. In a category with units it does not: that is the braiding, and it is why the
fully strict version is false. So the wall is one question: *do closed chains of interchange laws, in all dimensions, act trivially on
diagrams without identities?* If yes, a realization functor exists. If some closed chain acts non-trivially, the general form is false.

## Attempts

- None recorded yet. Work started on 16 December 2026.
