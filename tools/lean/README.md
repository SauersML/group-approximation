# Checking and landing Lean files, and typesetting papers, from a small machine

No Lean is built where these tools run. They need Python, git and `gh`, and a few variables that say where they work (see `work.py`).

- `lane.py push LANE` hands in a set of Lean files and ends at once. `lane.py wait LANE` sleeps until their log is there, `lane.py log LANE` shows the newest log.
- `incoming.py` is one background process for everybody. Every two minutes it puts all files that were handed in on main under `incoming/LANE/`, outside the library, in one commit. It keeps up to twelve machines of the workflow `lean-lanes` at work on them and fetches the logs. `incoming.py news` sleeps until there is anything new.
- `land_lean.py LANE -m TEXT --read-by NAME` moves the files of a green check to their places in the library, in one commit. `DRY=1` in front checks everything and lands nothing. `--read-by nobody` lands it before anybody has read the statements, and the commit says so.
- `typeset.py start` typesets papers on the machine where it runs and gives PDF, log and a picture of every page. Only with `--github` it hands them to the workflow `typeset`, for what the local TeX can't do; `typeset.py get` then brings back the same files.

What a check has to show before files land: a strict build with warnings as errors, exit 0, only the axioms `propext`, `Classical.choice` and `Quot.sound`, statements read by somebody other than the author, and nothing behind the files that has changed on main since.
