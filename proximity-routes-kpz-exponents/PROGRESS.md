# Progress

State: unfinished. Use `[library proximity-routes-kpz-exponents]`.

## Done (no `sorry` outside `Challenge.lean`; all files compile on CI)

* `Defs.lean`: the statement's definitions (byte-identical block with `Challenge.lean`).
* `Poisson.lean`: a planar Poisson process of rate 1 exists (`PoissonConstruction.isPoisson`).
* `Geometry.lean`: RNG in every template graph in Gabriel in Delaunay; statement (1.1) for template
  graphs and for Delaunay (`empty_disc_template`, `empty_disc_delaunay`).
* `Routes.lean`: route length at least the distance of the ends; RNG on a finite set is connected;
  a shortest route exists if some route does, `V` is locally finite and the start set is finite
  (`exists_shortest`); nearest points.
* `Void.lean`: void probability; almost surely there are nearest points.
* `Solution.lean`: `exists_poissonProcess`.

## A note on `[library]` mode

`Challenge.lean` and `Defs.lean` repeat the same definitions, so the last step of the `library`
workflow (which imports every file at once) fails with "environment already contains", after the
build has succeeded. To run the axiom check, rename `Challenge.lean` for one push.

## Remaining

`sorry` count outside the Challenge: 0. Compared theorem not yet in `Solution.lean`:
`kpz_exponents`. So `[build-only]` cannot pass yet. `formalization.yaml` is still to be written.
By the lemma tree of `PLAN.md`: A except existence and voids; planarity of B; all of C to G. These
are almost the whole written proof. No published theorem may be assumed instead (see `PLAN.md`).

## Next steps

1. Independence of the restrictions of `IsPoissonProcess` to disjoint regions, and the Mecke
   formula for tuples (first for `PoissonConstruction`, then transfer by equality of laws of counts).
2. Lemma 1 of Part 1 (chains with decreasing steps) and almost sure existence of routes.
3. Planarity: two Delaunay edges meet only in common ends.
