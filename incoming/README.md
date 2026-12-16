# Incoming

Not built yet, not part of the library, nothing here is a claim.

Each folder `incoming/LANE/` holds Lean files that somebody is working on, with the path they are meant to have later: `incoming/LANE/GroupApproximation/X/Y.lean` becomes `GroupApproximation/X/Y.lean`. The library does not import them. The workflow `lean-check` lays one folder at a time over main and builds it. When the files compile and somebody else has read the statements, they move to their place in one commit and disappear from here.

The rules of main hold here too: no `sorry`, no new axiom, no raised limits.
