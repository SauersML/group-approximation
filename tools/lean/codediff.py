"""Do two Lean texts differ in comments only?  (taken unchanged from comments.py)"""
import os, re

def code(t):
    """The text with every comment turned into blanks; markers stay where a doc comment or a section text begins."""
    out, i, n = [], 0, len(t)
    def blank(s): out.append(re.sub(r"[^\n]", " ", s))
    while i < n:
        if t.startswith("--", i):
            j = t.find("\n", i); j = n if j < 0 else j; blank(t[i:j]); i = j
        elif t.startswith("/-", i):
            mark = "\x01" if t.startswith("/--", i) and not t.startswith("/--/", i) else "\x02" if t.startswith("/-!", i) else ""
            d, j = 1, i + 2
            while d:
                a, b = t.find("/-", j), t.find("-/", j)
                if b < 0: raise ValueError("a comment does not end")
                if 0 <= a < b: d += 1; j = a + 2
                else: d -= 1; j = b + 2
            if mark: out.append(mark); blank(t[i + 1:j])
            else: blank(t[i:j])
            i = j
        elif t[i] == '"':
            r = re.search(r'(?<![\w.!?\'])r(#*)$', t[max(0, i - 20):i])
            if r: end = '"' + r[1]; j = t.index(end, i + 1) + len(end)
            else:
                j = i + 1
                while t[j] != '"': j += 2 if t[j] == "\\" else 1
                j += 1
            out.append(t[i:j]); i = j
        elif t[i] == "'" and not (i and (t[i - 1].isalnum() or t[i - 1] in "_'!?₀₁₂₃₄₅₆₇₈₉")) and (c := re.match(r"'(\\x[0-9a-fA-F]{2}|\\u[0-9a-fA-F]{4}|\\.|[^\\'\n])'", t[i:i + 9])):
            out.append(c[0]); i += len(c[0])
        else: out.append(t[i]); i += 1
    return [l.rstrip() for l in "".join(out).split("\n") if l.strip()]

def differs(new, old):
    """None if only comments differ, otherwise the reason."""
    if "#guard_msgs" in new or "#guard_msgs" in old: return "has #guard_msgs"
    try: a, b = code(new), code(old)
    except (ValueError, IndexError) as e: return f"cannot be read: {e}"
    if os.environ.get("DOCS"): a, b = ([l for l in x if l != "\x02"] for x in (a, b))
    if a == b: return None
    for x, y in zip(a, b):
        if x != y: return f"code differs: {x.strip()[:70]!r} instead of {y.strip()[:70]!r}"
    return f"code differs in length: {len(a)} lines instead of {len(b)}"
