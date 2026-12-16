VERDICT: correct
REVIEWER: fresh-referee-bel-2
PROVER: ga-hyperbolic

Date: 2026-12-16. Reports of two AI agents that did not write the proof and were not told the prover's opinion: fresh-referee-bel-1 (first reading) and fresh-referee-bel-2 (second reading). No human expert has reviewed it, and it is not formalized.

## First reading (the version for PL manifolds)

- *Lemma 1.* Derived again, for separating and non-separating hypersurfaces, for hypersurfaces that intersect, and for a circle with one level.
- *Lemma 2.* Both intersection lists were computed again, also by a small script. Every move of a curve, the connectedness of every complement, the annulus for the meridians, the gluings and the metric were checked. Sanity check: filling the circle `t` gives a closed simply connected 4-manifold with Euler characteristic 4.
- *Lemma 3.* Dimensions, circles, gluing along one connected boundary component, induction: right.
- *Lemma 4.* Walls and part (iii) were checked, the latter also algebraically; part (iv) down to circles and surfaces.
- *Step 5.* Items 1 to 6 hold in the order given, without circularity.
- *Accepted from the literature.* Davis' Theorems 9.1.3, 9.1.4 and 11.1.1 (read in the book), properties of the trefoil exterior, and that nonpositive curvature with totally geodesic boundary is locally CAT(0).
- *Small remarks.* Reasons were missing for the shape of the lifted walls, for the flagness of the lifted triangulation and for the asphericity of the pieces of `B` cut along `Y_i`; three wordings were unclear; some letters are used twice.

## Second reading (the present version for smooth manifolds)

The second referee read everything again and was asked to press on dimension, asphericity after gluing, the death of the whole group with one circle, and smoothness.

- *Dimension.* For a 2-complex the 4-dimensional thickening has all properties that are used: homotopy type, connected boundary, boundary group onto `H`, an embedded curve with product neighbourhood, also after gluing on `J x T^{n-3}`.
- *Asphericity.* Lemma 1 was derived for hypersurfaces that meet, that separate and that do not, for one level on a circle, and for its second use on a manifold with boundary. The fillings inject by Lemmas 2 and 3.
- *One circle kills everything.* The tori are disjoint (by hand and by a small script). Every move, complement and meridian was checked, the induction in Lemma 3, and items 1 to 6 of Step 5 for circularity: there is none.
- *Smoothness.* The walls are components of fixed sets of smooth involutions; the topological model is used only for homotopy statements. The theorems of Davis' book say what is claimed.
- *Accepted from the literature.* Davis' theorems and his smoothing, the trefoil exterior, local-to-global for locally CAT(0) spaces.
- *Small remarks.* Five short additions to Lemmas 2 and 4, Step 3 and the claim. The prover made them after the report; these sentences were not read again.
