---
rg: 2
id: sofic-full-groups-are-not-closed-under-products
kind: claim
title: Soficity of the topological full group of an ample groupoid does not pass to the product of the groupoid with itself
distinct_from:
  kun-thom-product-action-alternating-full-group-is-nonsofic: that builds a nonsofic full group from a product action that contains a property (T) configuration; this compares the full group of one groupoid with that of its square, for the groupoid of the full two-shift.
---

Let `G_2` be the ample groupoid of germs of prefix replacements `au -> bu` on the Cantor space `{0,1}^omega`.
Its topological full group is Thompson's group `V`, which is sofic. The topological full group of
`G_2 x G_2` is Brin's group `2V`, which is not sofic.

So there is no theorem of the form "if the full groups of two ample groupoids are sofic, then so is the full
group of their product". The direct product `V x V` of the full groups is sofic and sits inside `2V` as the
elements acting on the two tapes separately. What is lost is lost by gluing such products along rectangles.

**Dependence.** The negative half is `brin-2v-nonsofic-research-proof`, which main records as a research proof
for scrutiny. This claim is exactly as certain as that one.

**The positive side of the same boundary.** By `subexponential-activity-rn-groups-are-sofic` soficity does
survive a different enlargement of `G_2`: adding a self-similar group of tree automorphisms of
subexponential activity.
