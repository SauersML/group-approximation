---
rg: 2
id: exact-groups-need-not-be-hyperlinear
kind: claim
title: A finitely generated exact group (amenable at infinity) need not be hyperlinear or sofic
distinct_from:
  kun-thom-wreath-family-is-not-hyperlinear: that is the failure of hyperlinearity; this adds that the same groups are exact, which is what the printed question asks about.
  exact-groups-are-closed-under-extensions: that is the permanence theorem used here.
  nonsofic-hyperbolic-group: hyperbolic groups are exact, so that also answers the question for the word "sofic"; the wreath products are needed for the word "hyperlinear".
---
**Statement.** Let `q` be a prime power, `r, d >= 3`, let `Γ < G` be the pair of Kun and Thom (`kun-thom-nonsofic-wreath`, Theorem E) and `W = (⊕_{G/Γ} Z/2) ⋊ G`. Then `W` is finitely generated and exact, and it is neither sofic nor hyperlinear.

**The question it answers.** V. G. Pestov, *Hyperlinear and sofic groups: a brief guide*, arXiv:0804.3968v8, p. 22, Open question 9.6: "Is every group amenable at infinity (= exact group) hyperlinear (sofic)?" No, for both words.

**Other answers for one of the two words.** For the word "sofic" the answer is in substance not ours. Hyperbolic groups are exact, as Pestov writes in the same paragraph, and hyperbolic groups that are not sofic were found in October 2026: by S. Douglas and N. Mghirbi (OpenAI's torsion-free hyperbolic group, https://doi.org/10.5281/zenodo.23202474, 7 October) and independently by H. Sandhu and A. Thom (arXiv:2610.24836, 17 October); see `nonsofic-hyperbolic-group`. We saw no remark on exactness in the paper of Sandhu and Thom. Ours is only the word "hyperlinear", with the wreath products, and it is short from what is in print.

**Trust.** Same as for the two inputs on approximation: unrefereed preprints of 2026. Exactness uses only published theorems. Proof: `exact-groups-need-not-be-hyperlinear-proof`.

**What it does not say.** Open question 9.5 of the same survey, on groups with the Haagerup property, is not addressed. `W` has an infinite subgroup with property (T), so it does not have the Haagerup property. `W` is not claimed to be finitely presented.
