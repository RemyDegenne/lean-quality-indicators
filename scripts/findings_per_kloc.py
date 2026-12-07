"""Repeated proof machinery, Sonnet first pass: files flagged, findings per 1,000 lines with a
bootstrap 95% interval over files (2,000 resamples, seed 0), and median file length.

    python3 scripts/findings_per_kloc.py [OUT.json]

Reads every `repeated-proof-machinery/claude-sonnet-5-5-high*` result under runs/ (the
validation run excepted), pairs it with its run's sample manifest, and counts each file once.
The per-file rate grows with file length, so libraries with long files (the DeepMind ones) are
better compared per line."""
import json, glob, collections, random, sys
from pathlib import Path

def manifests(d: Path):
    while d != Path("runs"):
        rows = {}
        for p in [d / "samples.jsonl", *sorted(d.glob("samples/*/samples.jsonl"))]:
            if p.exists():
                for l in p.read_text().splitlines():
                    r = json.loads(l)
                    if "id" in r: rows[r["id"]] = r
        if rows: return rows
        d = d.parent
    return {}

seen = {}
for res_dir in sorted(glob.glob("runs/**/repeated-proof-machinery/claude-sonnet-5-5-high*/results", recursive=True)):
    if "validation" in res_dir: continue
    rows = manifests(Path(res_dir).parent.parent.parent)
    for f in sorted(glob.glob(res_dir + "/*.json")):
        res = json.load(open(f))
        if "id" not in res or "findings" not in res: continue
        r = rows.get(res["id"])
        if r is None or r.get("unit") != "file": continue
        key = (r["lib"], r.get("commit"), r["path"])
        seen.setdefault(key, (r["lib"], r["end_line"], len(res["findings"])))
by = collections.defaultdict(list)
for lib, n, k in seen.values(): by[lib].append((n, k))
rng = random.Random(0)
out = {}
for lib, v in sorted(by.items()):
    rate = lambda s: 1000 * sum(k for _, k in s) / sum(n for n, _ in s)
    boots = sorted(rate([rng.choice(v) for _ in v]) for _ in range(2000))
    flagged = sum(1 for _, k in v if k)
    out[lib] = {"files": len(v), "flagged": flagged, "per_kloc": rate(v),
                "per_kloc_ci": [boots[49], boots[1949]],
                "median_lines": sorted(n for n, _ in v)[len(v) // 2]}
    o = out[lib]
    print(f"{lib:16} {flagged}/{len(v)}  per kLOC {o['per_kloc']:.2f} [{o['per_kloc_ci'][0]:.2f}, {o['per_kloc_ci'][1]:.2f}]  median {o['median_lines']} lines")
if len(sys.argv) > 1: Path(sys.argv[1]).write_text(json.dumps(out, indent=1) + "\n")
