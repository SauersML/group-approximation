# Checking and landing Lean files, and typesetting papers, from a small machine

Nothing is built where these tools run. They need Python, git and `gh`, and two variables that say where they work (see `work.py`).

- `lane.py push LANE` puts a set of Lean files on main under `incoming/LANE/`, outside the library. `lane.py log LANE` shows the newest log.
- `incoming.py start` starts one background process for everybody. It looks every five minutes, starts the workflow `lean-check` when something waits, and fetches the logs. `incoming.py news` sleeps until there is something new.
- `land_lean.py LANE -m TEXT --read-by NAME` moves the files of a green check to their places in the library, in one commit. `DRY=1` in front checks everything and lands nothing.
- `typeset.py` hands papers to the workflow `typeset` and brings back PDF, log and a picture of every page.

What a check has to show before files land: a strict build with warnings as errors, exit 0, only the axioms `propext`, `Classical.choice` and `Quot.sound`, statements read by somebody other than the author, and nothing behind the files that has changed on main since.
