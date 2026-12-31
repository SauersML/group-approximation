# Progress

State: unfinished. Use `[library proximity-routes-kpz-exponents]`.

## Done (no `sorry` outside `Challenge.lean`)

* `Defs.lean`: the statement's definitions (byte-identical block with `Challenge.lean`).
* `Poisson.lean`: a planar Poisson process of rate 1 exists (`PoissonConstruction.isPoisson`).
* `Geometry.lean`: RNG in every template graph in Gabriel in Delaunay; (1.1) for templates.
* `Routes.lean`: route length at least the distance of the ends; RNG on a finite set is connected.
* `Solution.lean`: `exists_poissonProcess`.

## Remaining

`sorry` count outside the Challenge: 0. Compared theorem not yet in `Solution.lean`:
`kpz_exponents` (all of items A to G of `PLAN.md` not marked done). So `[build-only]` cannot pass
yet. `formalization.yaml` is still to be written.

## Next steps

1. (1.1) for Delaunay: for `u` on the edge, `|u - x| |u - y| >= t^2` gives an empty disc of radius
   `t/2` with centre within `t/2` of `u`, inside the witness disc.
2. A shortest route exists when `V` is locally finite, the start set is finite and a route exists.
3. Void probability, nearest points exist almost surely, routes exist almost surely (needs Lemma 1
   of Part 1, hence the Mecke formula).
