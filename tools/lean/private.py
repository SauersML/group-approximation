"""Does a file hold something that belongs to one machine or person and not into a public repository?
  private.py FILE...      names each place and ends with 1, or says nothing and ends with 0
  from private import found; found(b"...", "a/b.py")   the same for bytes and the path they are meant for, as a list of (line, text)
Compiled Python files are refused whatever they hold: they keep the folders of the machine that made them.
Home folders and temporary folders of a computer are recognised by their form. Folders of a cluster and names of accounts, groups and machines
don't stand here, because this file is public too: GA_PRIVATE names a local file with one regular expression to a line.
Write a placeholder instead: /MAC/home, /MAC/tmp, /CLUSTER/group, /CLUSTER/scratch, GROUP, USER, NODE."""
import os, re, sys
FORMS = [rb"/Users/(?!runner\b)[A-Za-z][\w.-]*", rb"(?<![\w-])-Users-(?!runner\b)[a-z][\w-]*", rb"/private/tmp/claude-\d+"]
words = os.environ.get("GA_PRIVATE")
if not words: print("private.py: GA_PRIVATE is not set, so only folders of a computer are recognised", file=sys.stderr)
else: FORMS += [l.strip() for l in open(words, "rb") if l.strip() and not l.startswith(b"#")]
RX = re.compile(b"|".join(b"(?:%s)" % f for f in FORMS))
def found(b, path=""): return [(0, "a compiled Python file")] * path.endswith((".pyc", ".pyo")) + [(b.count(b"\n", 0, m.start()) + 1, m[0].decode("utf-8", "replace")) for m in RX.finditer(b)]
if __name__ == "__main__":
    if len(sys.argv) < 2: sys.exit(__doc__)
    bad = [(p, n, t) for p in sys.argv[1:] for n, t in found(open(p, "rb").read(), p)]
    for p, n, t in bad: print(f"{p}:{n}: {t}")
    sys.exit(bool(bad))
