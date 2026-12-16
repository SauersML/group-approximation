# The 99 problems on nuclear C\*-algebras: what is known

In June 2025 C. Schafhauser, A. Tikuisis and S. White wrote a list of 99 problems on nuclear C\*-algebras
([arXiv 2506.10902](https://arxiv.org/abs/2506.10902); second version of May 2026). Since then many of them have been settled. This page
says for each problem what we know on 16 December 2026.

**In numbers.** 35 problems are settled, 32 are settled in part, and for 32 we found no answer. The rows XXVII(2), XXIX, XXX, LX(1) and LXXVIII rest on a
preprint of 14 December 2026.

**How to read the table.** The second column is a statement, not a question. "Yes" means that the statement is true, "no" that it is
false. The name in code type is our page with the exact words and with our own attempts. For the problems that we call open we searched
the web on 16 December 2026, with one to four searches for each, and found nothing. This is no proof that there is no answer. For the
settled problems we read the statements of the theorems, not the proofs. Most of the sources are preprints. If you know of an answer
that is missing here, please tell us.

| No. | Statement | True? | Source |
|---|---|---|---|
| I | Every bounded quasitrace on a C\*-algebra is a trace. `stw99-problem-i-quasitraces-are-traces` | no | OpenAI, [A counterexample to Kaplansky's quasitrace conjecture](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-Kaplanskys-quasitrace-conjecture-September-23-2026) |
| II | All separable nuclear C\*-algebras satisfy the universal coefficient theorem. `stw99-problem-ii-nuclear-uct` | open |  |
| III | KK into the tracial ultrapower of R is computed by Hom on K_0 for separable nuclear algebras. `stw99-problem-iii-r-omega-uct` | open |  |
| IV | The Kunneth map is an isomorphism for nuclear A and torsion-free K-theory targets. `stw99-problem-iv-kunneth-tensor-products` | open |  |
| V | KK(A, B) is Hausdorff for separable nuclear A and separably Q-stable B. `stw99-problem-v-kk-hausdorff-q-stable` | open |  |
| VI | Quasidiagonal traces force generalised tracial rank one for Q-stable algebras. `stw99-problem-vi-qd-traces-gtr-one` | in part | yes for real rank zero: Lin, [2610.14711](https://arxiv.org/abs/2610.14711) |
| VII | Every separable nuclear stably finite C\*-algebra is quasidiagonal. `stw99-problem-vii-blackadar-kirchberg` | in part | yes for unital simple algebras: Lin, [2610.14711](https://arxiv.org/abs/2610.14711) |
| VIII | Every separable exact quasidiagonal C\*-algebra is AF-embeddable. `stw99-problem-viii-exact-quasidiagonal-af-embeddable` | open |  |
| IX | Every separable nuclear C\*-algebra with a faithful trace is quasidiagonal. `stw99-problem-ix1-nuclear-faithful-trace-quasidiagonal` | in part | yes for unital simple algebras: Lin, [2610.14711](https://arxiv.org/abs/2610.14711) |
| IX | Every separable exact C\*-algebra with a faithful quasidiagonal trace is AF-embeddable. `stw99-problem-ix2-exact-faithful-qd-trace-af-embeddable` | open |  |
| X | Every amenable trace on a C\*-algebra is quasidiagonal. `stw99-problem-x1-amenable-traces-quasidiagonal` | no | this project, with a proof in Lean (`stw99-problem-x1-fails-on-full-group-algebras`) |
| X | The hyperfinite II1 factor is quasidiagonal. `stw99-problem-x2-hyperfinite-factor-quasidiagonal` | no | Ozawa, [2609.08892](https://arxiv.org/abs/2609.08892) |
| XI | Stably finite crossed products of Z^d-actions on compact spaces are quasidiagonal and AF-embeddable. `stw99-problem-xi-zd-crossed-stably-finite-qd` | open |  |
| XII | Quasidiagonal Z-crossed products of real rank zero AH algebras are AF-embeddable. `stw99-problem-xii-ah-rr0-crossed-qd-afe` | open |  |
| XIII | Strongly self-absorbing algebras satisfy the UCT and are the known list. `stw99-problem-xiii-ssa-uct` | open |  |
| XIV | Every finite strongly self-absorbing C\*-algebra is quasidiagonal. `stw99-problem-xiv-finite-ssa-quasidiagonal` | yes | Lin, [2610.14711](https://arxiv.org/abs/2610.14711) |
| XIV | Every strongly self-absorbing C\*-algebra other than O_2 embeds into the ultrapower of Q tensor O-infinity. `stw99-problem-xiv2-ssa-embeds-in-q-oinfty` | in part | yes for finite algebras, from part 1 |
| XV | Embeddable strongly self-absorbing algebras have known K-theory. `stw99-problem-xv-ssa-k-theory-range` | open |  |
| XVI | Ordered K-theory determines embeddable strongly self-absorbing algebras. `stw99-problem-xvi-ssa-k-theory-rigidity` | open |  |
| XVII | Permanence, central sequence characterisation, and a direct self-absorption proof for W. `stw99-problem-xvii-w-stability` | open |  |
| XVIII | Strict comparison forces Jiang–Su stability. `stw99-problem-xviii-toms-winter-conjecture` | yes | OpenAI, [Cuntz comparison and Jiang–Su absorption](https://github.com/openai/math/tree/main/preprints/Cuntz-comparison-and-Jiang-Su-absorption-September-23-2026); also Thiel, [2610.06761](https://arxiv.org/abs/2610.06761), with [2610.09390](https://arxiv.org/abs/2610.09390) |
| XIX | Every unital simple separable nuclear non-elementary stably finite C\*-algebra has uniform property Gamma. `stw99-problem-xix-uniform-gamma-stably-finite-nuclear` | no | Toms, [2606.12188](https://arxiv.org/abs/2606.12188) |
| XX | The Villadsen algebras of the first type have uniform property Gamma. `stw99-problem-xx-villadsen-algebras-uniform-gamma` | yes | Vaccaro, [2604.24682](https://arxiv.org/abs/2604.24682) |
| XXI | Real rank zero of the tracial ultrapower forces uniform property Gamma. `stw99-problem-xxi-tracial-rr0-implies-gamma` | yes | OpenAI, [Tracial projection methods](https://github.com/openai/math/tree/main/preprints/Tracial-projection-methods-and-uniform-property-Gamma-September-23-2026) |
| XXII | Every trace on a uniform tracial completion is uniformly 2-norm continuous. `stw99-problem-xxii-tracial-completion-traces` | no | this project (`stw22-nuclear-type-i-counterexample-trace-problem`) |
| XXII | All traces on a factorial tracially complete C\*-algebra are uniform-2-norm continuous. `stw99-problem-xxii-tracial-completion-traces-continuous` | no | the same counterexample |
| XXIII | All ranks occur in unital simple separable stably finite non-elementary C\*-algebras. `stw99-problem-xxiii-rank-problem` | in part | yes up to ε, for traces: Thiel, [2610.06761](https://arxiv.org/abs/2610.06761) |
| XXIV | All ranks almost occur in every unital simple non-elementary ASH algebra. `stw99-problem-xxiv-ash-ranks-almost-occur` | yes | Thiel, [2610.06761](https://arxiv.org/abs/2610.06761) |
| XXV | Simple nuclear unique-trace algebras of stable rank one are Z-stable. `stw99-problem-xxv-unique-trace-sr1-z-stable` | open |  |
| XXVI | Cuntz semigroup Z-absorption forces Z-stability for simple nuclear algebras. `stw99-problem-xxvi-cu-regularity-z-stability` | yes | OpenAI, [Cuntz comparison and Jiang–Su absorption](https://github.com/openai/math/tree/main/preprints/Cuntz-comparison-and-Jiang-Su-absorption-September-23-2026) |
| XXVII | Strict comparison implies pure, and almost divisibility implies pure. `stw99-problem-xxvii-comparison-vs-divisibility` | in part | first part yes for exact algebras: OpenAI, [Cuntz comparison and Jiang–Su absorption](https://github.com/openai/math/tree/main/preprints/Cuntz-comparison-and-Jiang-Su-absorption-September-23-2026); second part no: `almost-divisible-nuclear-algebra-that-is-not-pure`, from An, Gong and Liu, [2612.22470](https://arxiv.org/abs/2612.22470) |
| XXVIII | Winter's tracial divisibility property forces uniform property Gamma. `stw99-problem-xxviii-tracial-divisibility-gamma` | yes | Fu, [2605.21655](https://arxiv.org/abs/2605.21655), together with OpenAI's answer to XXI |
| XXIX | Simple real rank zero C\*-algebras are stably finite or purely infinite. `stw99-problem-xxix-rr0-dichotomy` | in part | no without nuclearity: An, Gong and Liu, [2612.22470](https://arxiv.org/abs/2612.22470), Theorem B; the nuclear case is open |
| XXX | Simple nuclear real rank zero algebras are Z-stable. `stw99-problem-xxx-rr0-z-stable` | no | An, Gong and Liu, [2612.22470](https://arxiv.org/abs/2612.22470), Theorem A |
| XXXI | Algebraic Cuntz semigroups detect real rank zero in simple stably finite algebras. `stw99-problem-xxxi-cu-algebraic-rr0` | open |  |
| XXXII | Free minimal actions give Z-stable crossed products, amenable and nonamenable halves. `stw99-problem-xxxii-z-stable-crossed-products` | in part | first part yes: Glasner and Liu, [2609.23702](https://arxiv.org/abs/2609.23702) |
| XXXIII | All free minimal amenable actions have dynamical comparison. `stw99-problem-xxxiii-dynamical-comparison` | in part | Glasner and Liu, [2609.23702](https://arxiv.org/abs/2609.23702) |
| XXXIV | Z-stability of minimal amenable crossed products is dynamically characterised by almost finiteness. `stw99-problem-xxxiv-dynamical-characterisation` | in part | yes for the integers: OpenAI, [Radius of comparison](https://github.com/openai/math/tree/main/preprints/Radius-of-comparison-equals-half-the-mean-dimension-September-25-2026) |
| XXXV | Giol-Kerr crossed products and Villadsen algebras share tracial completions. `stw99-problem-xxxv-giol-kerr-tracial-completion` | yes | this project (`giol-kerr-and-villadsen-share-one-tracial-completion`), with Vaccaro, [2604.24682](https://arxiv.org/abs/2604.24682), and [2310.20594](https://arxiv.org/abs/2310.20594) |
| XXXVI | Radius of comparison of minimal Z-crossed products is half the mean dimension. `stw99-problem-xxxvi-phillips-toms` | yes | OpenAI, [Radius of comparison](https://github.com/openai/math/tree/main/preprints/Radius-of-comparison-equals-half-the-mean-dimension-September-25-2026) |
| XXXVII | Compute the classification invariant of classifiable crossed products. `stw99-problem-xxxvii-compute-ktu` | open |  |
| XXXVIII | Outer actions of amenable groups on Z-stable stably finite algebras give Z-stable crossed products. `stw99-problem-xxxviii-noncommutative-crossed-z-stable` | yes | OpenAI, [Equivariant Jiang–Su stability for amenable actions in the unital stably finite case](https://github.com/openai/math/tree/main/preprints/Equivariant-Jiang-Su-Stability-for-Amenable-Actions-in-the-Unital-Stably-Finite-Case-October-5-2026) |
| XXXIX | All amenable-group actions on unital simple nuclear Z-stable algebras are equivariantly Z-stable. `stw99-problem-xxxix-szabo-equivariant-z-stability` | yes | Gardella, [2611.00995](https://arxiv.org/abs/2611.00995); stably finite case also OpenAI |
| XL | Every exact nonamenable group acts amenably on a unital stably finite classifiable algebra. `stw99-problem-xl-amenable-actions-exact-groups` | in part | yes for free groups: Suzuki, [2610.01460](https://arxiv.org/abs/2610.01460) |
| XLI | Z-stable crossed products over non-Z-stable base algebras are dynamically characterised. `stw99-problem-xli-nonregular-base-z-stable-crossed` | in part | a sufficient condition: Elliott, Li, Niu and Wang, [2610.37558](https://arxiv.org/abs/2610.37558) |
| XLII | Compute the invariant of crossed products by actions on classifiable algebras. `stw99-problem-xlii-compute-ktu-noncommutative` | open |  |
| XLIII | Every classifiable C\*-algebra is an untwisted etale groupoid algebra. `stw99-problem-xliii-untwisted-groupoid-models` | yes | Ivanov and Raad, [2611.16079](https://arxiv.org/abs/2611.16079); Evington and Sibbel, [2611.04648](https://arxiv.org/abs/2611.04648) |
| XLIV | Stable stably finite classifiable algebras are transformation groups. `stw99-problem-xliv-stable-crossed-product-models` | open |  |
| XLV | Characterise unital classifiable transformation-group algebras. `stw99-problem-xlv-unital-crossed-product-models` | in part | `Z` is of this form: Curda, Hua and Slutsky, [2611.21817](https://arxiv.org/abs/2611.21817) |
| XLVI | Characterise classifiable algebras decomposable as crossed products by nontrivial groups. `stw99-problem-xlvi-crossed-product-decompositions` | yes, always | Curda, Hua and Slutsky, [2611.21817](https://arxiv.org/abs/2611.21817) |
| XLVII | Cantor C\*-diagonals in AF algebras are AF Cartans. `stw99-problem-xlvii-af-cartan-criterion` | no | Kopsacheilis and Winter, [2508.04837](https://arxiv.org/abs/2508.04837) |
| XLVIII | Cantor Cartans in AF algebras are unclassifiable up to conjugacy. `stw99-problem-xlviii-cantor-cartan-classification` | open |  |
| XLIX | A nuclear algebra with Cartans with and without relative uniform Gamma exists. `stw99-problem-xlix-two-cartans-relative-gamma` | open |  |
| L | Construct explicit automorphism-loop generators for the rotation algebra or its Kirchberg counterpart. `stw99-problem-l-explicit-automorphism-loops` | yes | this project (see the page) |
| LI | Strongly outer actions of torsion-free amenable groups on strongly self-absorbing algebras are unique. `stw99-problem-li-unique-ssa-actions` | yes | Gardella, [2612.11494](https://arxiv.org/abs/2612.11494); Gabe and Szabó, [2205.04933](https://arxiv.org/abs/2205.04933) |
| LII | Actions of amenable groups on the total invariant lift to actions on the algebra. `stw99-problem-lii-lift-actions-on-invariant` | open |  |
| LIII | Classify strongly outer amenable actions on stably finite classifiable algebras equivariantly. `stw99-problem-liii-stably-finite-dynamical-kp` | in part | yes for actions, with the UCT: Gardella, [2612.11494](https://arxiv.org/abs/2612.11494) |
| LIV | A classification framework for circle actions on Kirchberg algebras with stably finite crossed products. `stw99-problem-liv-circle-actions-framework` | open |  |
| LV | Classify the positive-parameter quasifree flows on the Cuntz algebra O2. `stw99-problem-lv-quasifree-flows-o2` | yes | this project (see the page) |
| LVI | Determine when strongly outer cocycle actions on classifiable algebras untwist. `stw99-problem-lvi-untwisting-cocycle-actions` | open |  |
| LVII | KK plus trace data classifies Z-stable nuclear algebras without the UCT. `stw99-problem-lvii-kk-trace-classification` | open |  |
| LVIII | Pure C\*-algebras are K1-bijective and K-stable. `stw99-problem-lviii-pure-k1-bijective` | in part | unital simple algebras whose quasitraces are traces: [2610.09390](https://arxiv.org/abs/2610.09390) |
| LIX | Unital simple C\*-algebras are K1-injective. `stw99-problem-lix-simple-k1-injective` | no | this project (see the page) and Toms, [2609.09535](https://arxiv.org/abs/2609.09535) |
| LX | Real rank zero algebras have weak cancellation and are K1-surjective. `stw99-problem-lx-rr0-weak-cancellation` | in part | weak cancellation: no, An, Gong and Liu, [2612.22470](https://arxiv.org/abs/2612.22470), Corollary 6.4; `K_1`-surjectivity is open |
| LXI | Properly infinite unital C\*-algebras are K1-injective. `stw99-problem-lxi-properly-infinite-k1-injective` | no | Ravnanger, Rørdam and Toyota, [2612.11305](https://arxiv.org/abs/2612.11305) |
| LXII | Vanishing KK class gives strong asymptotic unitary equivalence for absorbing representations. `stw99-problem-lxii-kk-uniqueness` | yes | Szabó, [2601.23029](https://arxiv.org/abs/2601.23029) |
| LXIII | Any two unital embeddings of the Jiang–Su algebra into a unital C-star algebra are approximately unitarily equivalent. `stw99-problem-lxiii-z-embedding-uniqueness` | no | Pagliero, [2610.02174](https://arxiv.org/abs/2610.02174) |
| LXIV | Compute the Cuntz semigroup of the stable-rank-one Villadsen-Toms counterexamples. `stw99-problem-lxiv-cu-of-villadsen-toms` | in part | a first step: Cano and Toms, [2610.38142](https://arxiv.org/abs/2610.38142) |
| LXV | Characterise the unital algebras admitting a Jiang-Su embedding. `stw99-problem-lxv-jiang-su-embeddings` | in part | infinite tensor powers: OpenAI, [The Kirchberg–Rørdam character criterion](https://github.com/openai/math/tree/main/preprints/The-Kirchberg-Rordam-character-criterion-September-25-2026) |
| LXVI | A simple infinite C\*-algebra contains a unital CAR algebra whose image has a nonzero finite projection. `stw99-problem-lxvi-car-embedding-with-finite-projection` | open |  |
| LXVII | Classify Z-stable nuclear algebras with exactly one proper ideal. `stw99-problem-lxvii-one-ideal-classification` | open |  |
| LXVIII | W-stabilized nuclear algebras are determined by their tracial cone. `stw99-problem-lxviii-robert-trace-cone` | yes | OpenAI, [The trace cone classifies Razak–Jacelon stabilizations](https://github.com/openai/math/tree/main/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026) |
| LXIX | Ideal-preservingly null-homotopic nuclear algebras have 1-NCCW W-stabilizations. `stw99-problem-lxix-null-homotopic-nccw` | in part | after LXVIII a question on cones of traces is left |
| LXX | Abstractly characterise stable isomorphism to finite-vertex graph algebras. `stw99-problem-lxx-finite-vertex-graph-algebras` | open |  |
| LXXI | Every Dini space is a primitive ideal space. `stw99-problem-lxxi-dini-primitive-spectra` | open |  |
| LXXII | Weakly purely infinite, purely infinite, and strongly purely infinite coincide. `stw99-problem-lxxii-weakly-purely-infinite` | in part | OpenAI, [Weak pure infiniteness and O-infinity absorption](https://github.com/openai/math/tree/main/preprints/Weak-pure-infiniteness-and-O-infinity-absorption-September-25-2026) |
| LXXIII | Full square-zero elements exist at every scale without finite-dimensional representations. `stw99-problem-lxxiii-global-glimm` | in part | finite nuclear dimension: OpenAI, [Nuclear dimension and Jiang–Su stability without elementary subquotients](https://github.com/openai/math/tree/main/preprints/Nuclear-dimension-and-Jiang-Su-stability-without-elementary-subquotients-September-23-2026); topological dimension zero: [2507.16261](https://arxiv.org/abs/2507.16261) |
| LXXIV | A simple unital algebra whose nonzero projections are infinite is purely infinite. `stw99-problem-lxxiv-infinite-projections-purely-infinite` | no | Ma and Zheng, [2611.21234](https://arxiv.org/abs/2611.21234) |
| LXXV | The nonsimple Toms-Winter equivalences for nowhere scattered nuclear algebras. `stw99-problem-lxxv-nonsimple-toms-winter` | yes | OpenAI, [Nuclear dimension and Jiang–Su stability without elementary subquotients](https://github.com/openai/math/tree/main/preprints/Nuclear-dimension-and-Jiang-Su-stability-without-elementary-subquotients-September-23-2026) |
| LXXVI | Every pure C\*-algebra is Cuntz semigroup regular. `stw99-problem-lxxvi-pure-implies-cu-regular` | in part | simple nuclear algebras: [2610.09390](https://arxiv.org/abs/2610.09390) |
| LXXVII | Finite nuclear dimension and properly infinite image force O-infinity-stability. `stw99-problem-lxxvii-proper-image-map-oinfty-stable` | in part | identity maps: OpenAI, [Weak pure infiniteness and O-infinity absorption](https://github.com/openai/math/tree/main/preprints/Weak-pure-infiniteness-and-O-infinity-absorption-September-25-2026) |
| LXXVIII | Every unital map from a simple nuclear Z-stable algebra to a quasitraceless target is O-infinity-stable. `stw99-problem-lxxviii-zstable-map-to-quasitraceless-target` | no | Gabe's remark in the list together with An, Gong and Liu, [2612.22470](https://arxiv.org/abs/2612.22470); `stw78-finite-target-containing-jiang-su` |
| LXXIX | Characterise finite decomposition rank by quasidiagonality conditions for nowhere scattered algebras. `stw99-problem-lxxix-decomposition-rank-qd` | in part | unital simple algebras: Lin, [2610.14711](https://arxiv.org/abs/2610.14711) |
| LXXX | Character-free central sequence algebras force Z-stability. `stw99-problem-lxxx-central-sequence-characters` | yes | OpenAI, [The Kirchberg–Rørdam character criterion](https://github.com/openai/math/tree/main/preprints/The-Kirchberg-Rordam-character-criterion-September-25-2026) |
| LXXXI | One-dimensional commutative hereditary shadows force nuclear dimension zero, one, or infinity. `stw99-problem-lxxxi-commutative-hereditary-dimension` | in part | no elementary subquotients: OpenAI, [Nuclear dimension and Jiang–Su stability without elementary subquotients](https://github.com/openai/math/tree/main/preprints/Nuclear-dimension-and-Jiang-Su-stability-without-elementary-subquotients-September-23-2026) |
| LXXXII | Nuclear dimension should be the maximum across an extension. `stw99-problem-lxxxii-nuclear-dimension-extensions` | in part | no elementary subquotients: OpenAI, [Nuclear dimension and Jiang–Su stability without elementary subquotients](https://github.com/openai/math/tree/main/preprints/Nuclear-dimension-and-Jiang-Su-stability-without-elementary-subquotients-September-23-2026); bounds: [2611.03082](https://arxiv.org/abs/2611.03082) |
| LXXXIII | Graph C\*-algebras have nuclear dimension at most one. `stw99-problem-lxxxiii-graph-nuclear-dimension` | in part | always at most 2, often at most 1: Evington, Faurot and Schafhauser, [2611.03082](https://arxiv.org/abs/2611.03082) |
| LXXXIV | Determine which amenable groups have group C\*-algebras of finite nuclear dimension. `stw99-problem-lxxxiv-nuclear-dimension-amenable-groups` | in part | virtually polycyclic groups: Eckhardt and Wu, [2408.07223](https://arxiv.org/abs/2408.07223) |
| LXXXV | Compute the invariant of irreducible-representation quotients for polynomial growth groups. `stw99-problem-lxxxv-polynomial-growth-invariants` | open |  |
| LXXXVI | The strongly quasidiagonal Berend groups Z^3 x\| Z^2 have infinite decomposition rank. `stw99-lxxxvi-berend-groups-decomposition-rank` | open |  |
| LXXXVII | Nuclear dimension of the uniform Roe algebra equals asymptotic dimension. `stw99-problem-lxxxvii-roe-algebra-nuclear-dimension` | no | Guo, Li, Zhang and Zhu, [2611.18311](https://arxiv.org/abs/2611.18311) |
| LXXXVIII | Separable algebras are limits of semiprojective algebras. `stw99-problem-lxxxviii-semiprojective-limits` | open |  |
| LXXXIX | The reduced free group C\*-algebra has strict comparison. `stw99-problem-lxxxix-f2-strict-comparison` | yes | Amrutam, Gao, Kunnawalkam Elayavalli and Patchell, [2412.06031](https://arxiv.org/abs/2412.06031) |
| XC | The reduced C\*-algebra of every C\*-simple group has strict comparison. `stw99-problem-xc-cstar-simple-strict-comparison` | in part | linear groups: Vigdorovich, [2602.10616](https://arxiv.org/abs/2602.10616); same question as XCI: Robert, [2609.15776](https://arxiv.org/abs/2609.15776) |
| XCI | The reduced C\*-algebra of every C\*-simple group is selfless. `stw99-problem-xci-cstar-simple-selfless` | in part | see XC; free groups yes |
| XCII | Outer amenable actions on pure algebras give pure crossed products. `stw99-problem-xcii-pure-crossed-products` | in part | nuclear stably finite algebras, from [2610.09390](https://arxiv.org/abs/2610.09390) and OpenAI, [Equivariant Jiang–Su stability for amenable actions in the unital stably finite case](https://github.com/openai/math/tree/main/preprints/Equivariant-Jiang-Su-Stability-for-Amenable-Actions-in-the-Unital-Stably-Finite-Case-October-5-2026) |
| XCIII | C\*_r(F2) tensor the Jiang–Su algebra has property (SI). `stw99-problem-xciii-free-group-jiang-su-si` | open |  |
| XCIV | The hyperfinite II1 factor is separably Z-stable. `stw99-problem-xciv-hyperfinite-factor-separably-z-stable` | open |  |
| XCV | Two C\*-algebras with Cuntz semigroup Cu(Z) again have tensor product Cuntz semigroup Cu(Z). `stw99-problem-xcv-cu-z-tensor` | no | this project (`stw95-cu-z-tensor-counterexample`) |
| XCV | Minimal tensor products of pure C\*-algebras are pure. `stw99-problem-xcv-pure-tensor-permanence` | open |  |
| XCVI | Every unital separable nowhere-scattered C\*-algebra is singly generated. `stw99-problem-xcvi-nowhere-scattered-single-generation` | no | Elliott, Li and Niu, [2608.13707](https://arxiv.org/abs/2608.13707) |
| XCVI | Every unital simple separable C\*-algebra is singly generated. `stw99-problem-xcvi-simple-single-generation` | no | Elliott, Li and Niu, [2608.13707](https://arxiv.org/abs/2608.13707) |
| XCVII | Every unital simple separable nuclear C\*-algebra is singly generated. `stw99-problem-xcvii-nuclear-single-generation` | no | Elliott, Li and Niu, [2608.13707](https://arxiv.org/abs/2608.13707) |
| XCVIII | Distinguish or identify finite reduced free powers of Jiang-Su and the interval. `stw99-problem-xcviii-free-isomorphism` | yes, all isomorphic | Shlyakhtenko, [2610.19590](https://arxiv.org/abs/2610.19590) |
| XCIX | Z-stability is uniformly open for the Kadison–Kastler metric. `stw99-problem-xcix-z-stability-kadison-kastler` | open |  |

**Combinations.** Some answers or partial answers come from putting two papers together, and we have not seen them written down:
XXVIII (Fu, and OpenAI's answer to XXI), the second part of XXVII,
uniform property Γ for unital stably finite algebras of real rank zero (see XXX), and the nuclear stably finite case of XCII. The proofs are a few lines, on the pages named in the table.
