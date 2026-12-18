"""Where the tools of this folder work. Nothing about a machine is written here; three variables say it:
  GA_WORK      a folder with  tt/ga  and  land/ga  (two clones of this repository without a checkout: one to read, one to commit from),
               tt/jobs  (one job file for each lane)  and  tt/checks, tt/typeset  (logs, PDFs; made by the tools)
  GA_TRAILER   lines that end every commit message (may be empty)
  GA_TEX       the command that typesets one .tex file here, for example "tectonic --only-cached", with whatever has to stand before it (only typeset.py start)"""
import json, os, subprocess, sys
W = os.environ.get("GA_WORK") or sys.exit(__doc__); TRAILER = os.environ.get("GA_TRAILER", "").replace("\\n", "\n")
G, R, LOCK, JOBS, CHECKS, SET = W + "/tt/ga", W + "/land/ga", W + "/land/ga.lock", W + "/tt/jobs", W + "/tt/checks", W + "/tt/typeset"
M = "refs/remotes/origin/main"; REPO = ["-R", "SauersML/group-approximation"]; HERE = os.path.dirname(os.path.abspath(__file__))
os.makedirs(CHECKS + "/logs", exist_ok=True); os.makedirs(SET + "/out", exist_ok=True)
def git(*x, inp=None, ok=False, cwd=G, env=None):
    p = subprocess.run(["git", *x], cwd=cwd, capture_output=True, input=inp, env={**os.environ, **(env or {})})
    if p.returncode and not ok: sys.exit(f"git {x[0]} failed: {p.stderr.decode()[-1200:]}")
    return p if ok else p.stdout.decode("utf-8", "replace").strip()
def registry():
    """Branches of package runs for the registry that wait for a machine: they go first. A run between two of its jobs waits too, although GitHub calls it in_progress. None: GitHub did not answer."""
    def gh(*a):
        p = subprocess.run(["gh", *a], cwd=G, capture_output=True, text=True); return p.stdout if p.returncode == 0 else None
    o = gh("run", "list", *REPO, "--limit", "60", "--json", "databaseId,workflowName,headBranch,status"); wait = []
    if o is None: return None
    for r in json.loads(o):
        if r["workflowName"] != "Palomar package" or r["status"] not in ("queued", "in_progress"): continue
        jobs = (gh("api", f"repos/{REPO[1]}/actions/runs/{r['databaseId']}/jobs", "-q", ".jobs[].status") or "").split() if r["status"] == "in_progress" else []
        if not {"in_progress", "pending", "waiting"} & set(jobs): wait.append(r["headBranch"])   # pending, waiting: held up by another run, not by a missing machine
    return wait
