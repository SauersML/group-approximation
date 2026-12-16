"""Development helper, used only for pushes marked [build-only].

Builds the package. If a declaration has an error, its proof is replaced by
`sorry` in this runner's working copy only, and the build is repeated, so that
one run reports the errors of all files. The exit code is 0 only if the first
build had no error.
"""
import pathlib
import re
import subprocess
import sys

LIB = "HigmanSofic"
START = re.compile(
    r"^(@\[[^\]]*\]\s*)?(private |protected |noncomputable |public )*"
    r"(theorem|lemma|def|abbrev|instance|structure)\b")
ERROR = re.compile(r"error: (?:\./)*(" + LIB + r"/[\w/]+\.lean):(\d+):(\d+): ")


def block(lines, number):
    """First and last line index of the declaration around a 1-based line."""
    first = number - 1
    while first >= 0 and not START.match(lines[first]):
        first -= 1
    if first < 0:
        return None
    last = first
    while last + 1 < len(lines):
        following = lines[last + 1]
        if following.strip() and not following[0].isspace() and not following.startswith("|"):
            break
        last += 1
    return first, last


def stub(text):
    """The declaration with everything after `:=` replaced by `by sorry`."""
    depth = 0
    i = 0
    while i < len(text):
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            return text[:i], text[i:]
        elif depth == 0 and text.startswith(" where\n", i):
            return text[:i + 1], text[i + 1:]
        elif depth == 0 and text.startswith("\n  | ", i):
            return text[:i + 1], text[i + 1:]
        i += 1
    return None


def patch(path, numbers):
    lines = pathlib.Path(path).read_text().split("\n")
    done = []
    for number in sorted(set(numbers), reverse=True):
        found = block(lines, number)
        if not found:
            continue
        first, last = found
        if lines[first].startswith("structure"):
            continue
        text = "\n".join(lines[first:last + 1])
        parts = stub(text)
        if not parts or parts[1].startswith(":= by sorry"):
            continue
        head, body = parts
        new = head + ":= by sorry" + "\n" * body.count("\n")
        lines[first:last + 1] = new.split("\n")
        done.append(lines[first][:90])
    pathlib.Path(path).write_text("\n".join(lines))
    return done


def main():
    for round_number in range(1, 13):
        run = subprocess.run(["lake", "build"], stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True)
        log = run.stdout
        print(f"===== round {round_number}, exit code {run.returncode} =====")
        print("\n".join(line for line in log.split("\n")
                        if "declaration uses" not in line), flush=True)
        if run.returncode == 0:
            break
        errors = {}
        for match in ERROR.finditer(log):
            errors.setdefault(match[1], []).append(int(match[2]))
        changed = False
        for path, numbers in errors.items():
            for name in patch(path, numbers):
                changed = True
                print(f"STUBBED {path}: {name}", flush=True)
        if not changed:
            print("nothing left to replace")
            break
    sys.exit(0 if round_number == 1 and run.returncode == 0 else 1)


if __name__ == "__main__":
    main()
