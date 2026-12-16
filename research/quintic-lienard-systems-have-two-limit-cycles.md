---
rg: 2
id: quintic-lienard-systems-have-two-limit-cycles
kind: claim
title: "A Lienard system x' = y - F(x), y' = -x with a real polynomial F of degree at most five has at most two limit cycles, and two occur (OpenAI)"
---
**ESTABLISHED (literature import)** by `quintic-lienard-systems-have-two-limit-cycles-via-openai`. The theorem is due to
OpenAI, [*Two limit cycles for quintic Liénard systems*](https://github.com/openai/math/tree/main/preprints/two-limit-cycles-for-quintic-lienard-systems-September-24-2026), 24 September 2026.

**In plain words.** An oscillator whose friction depends on its position can settle into a periodic motion. How many periodic motions can one oscillator have that are isolated from all its other periodic motions? If the friction coefficient is a polynomial of degree at most four in the position (it is the derivative of the `F` below), there are at most two, and some oscillators have two.

**Statement.** Let `F` be a real polynomial of degree at most five. A limit cycle is the image of a nonconstant periodic solution that is isolated among the periodic orbits; each is counted once. The system `x' = y - F(x)`, `y' = -x` has at most two limit cycles in the plane, and for some `F` of this kind it has exactly two.

**History, as told in the paper.** Lins, de Melo and Pugh conjectured that for degree `n` there are at most `[(n - 1)/2]` limit cycles. For degree four this was proved by Li and Llibre, and for odd `F` of degree five by Rychkov. The conjecture is false from degree six on: Dumortier, Panazzolo and Roussarie had four cycles in degree seven, De Maesschalck and Dumortier four in degree six, and De Maesschalck and Huzak at least `n - 2` in every
degree `n >= 6`. That left degree five undecided, and Chen, Li, Zhang and Zhang still reported it as open in August 2026. In degree five Li and Lu had shown that at most two limit cycles arise from a nondegenerate slow-fast cycle. A preprint of August 2026 by Hernandez Rosales proposes an example of degree five with four cycles. According to the paper this system has exactly two: after a change of scale it is an example for which Odani proved this in 1996, and the paper names the step at which its own calculation of the amplitudes differs from the one in the preprint.

**What it gives us.** No page here depends on it yet. That for each degree there is some bound for all polynomial systems in the plane is in `op-limit-cycles-uniformly-bounded-by-degree`, but without a value; here is an exact value for a special family.

**Not said.** The theorem is only for this form of the equation, with the restoring force `x`. General polynomial systems of degree five are not covered.
