# Incoming

Not built yet, not part of the library, nothing here is a claim.

Each folder `incoming/LANE/` holds Lean files that somebody is working on, with the path they are meant to have later: `incoming/LANE/GroupApproximation/X/Y.lean` becomes `GroupApproximation/X/Y.lean`. The library does not import them. The workflow `lean-check` lays one folder at a time over main and builds it. When the files compile and somebody else has read the statements, they move to their place in one commit and disappear from here.

`ORDER` says which lanes are built first and which are left out for now; the builder reads it again before every round.

Put `set_option autoImplicit false` at the top of a new file. The library allows Lean to bind unknown names silently, so a name from a namespace that is not open becomes an arbitrary variable, and the error is then a type mismatch or a timeout inside the statement instead of "unknown identifier".

The rules of main hold here too: no `sorry`, no new axiom, no raised limits.
