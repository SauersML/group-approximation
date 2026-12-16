VERDICT: correct
REVIEWER: fresh-referee
PROVER: ga-positive

One reader, a fresh agent (ac215dd5f206), 2026-12-16, by hand. Its verdict was "correct after small repairs". It read Sections 1 to 4 of the proof and the page, was told to look for an error, and found none in the theorem, in the constant or in the sharpness. **Section 5 of the proof (other presentations of the same group) was written after the reading. Nobody but the author has read it.** The theorem does not use it.

Repairs asked for and made, not read again:
- Lemma 3: the form `b` is carried from one copy of a cell to the next by the gluing functions themselves. The first version used constants, which fit together only up to errors of first order. This was the one real gap.
- the gluing map of the two polygons is smooth up to the boundary, with constant speed on the sides; half a sentence on forms that are only bounded; formula (3) is used once and not twice.
- on the page: "in the limit of small errors" in the first paragraph; "a small cheap example" in place of "the smallest" (the reader found a smaller one that is also below `8 pi^2`, with matrices of size `3N^2`, index 27 and `8 pi^2 * 16/27` per unit); "carry this index at the lowest cost" in place of "the cheapest counterexamples"; the reading of the price as a norm is said only for these groups; "price per unit"; the question about the index 1; the energy in the paragraph on physics.
- the picture did not open in a browser; now it does.

The reader also noticed that superfluous generators can make the price grow. This led to Section 5, where the author added that superfluous generators can also make it fall.

A small calculation by the reader with exact matrices (N = 40) confirmed that the long relation of genus 2 holds exactly in the example on the page and in the reader's own one, and it gave their totals. The index in these examples is computed by hand as an area, not from the matrices.

Taken as given: the homotopy operators of Bogovskii, Costabel and McIntosh, and the formulas of Chern and Weil. The reader did not check the paragraph on the literature; it rests on excerpts, as the page says. Nothing here has been checked by a human or formalized.
