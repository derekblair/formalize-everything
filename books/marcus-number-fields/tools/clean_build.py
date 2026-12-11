#!/usr/bin/env python3
"""Clean-slate build of the Marcus library from a fresh checkout of one commit.

Usage (from books/marcus-number-fields/ in any checkout of the repository):
    python3 -I tools/clean_build.py --workdir DIR --logs LOGDIR [--rev REV] [--seed-from BOOKDIR] [--keep]

Steps, each logged to LOGDIR:
  1. `git worktree add --detach DIR REV`: a fresh checkout containing only committed files
     (REV defaults to HEAD; the record says whether `origin` has REV).
  2. Dependency sources at the manifest revisions. With --seed-from, each package in
     lake-manifest.json is cloned with `git clone --shared` from BOOKDIR/.lake/packages at the
     manifest revision (sources only: no build outputs and no local artifact cache are
     carried over); without it, Lake clones every package itself.
  3. `scripts/lake.sh exe cache get` (Mathlib's olean cache), the TauCeti cache mapping for the
     pinned revision (TauCeti oleans are then downloaded from TauCeti's public cache into the
     fresh checkout's own empty cache), then `scripts/lake.sh build`. Neither cache holds
     Marcus artifacts, so every Marcus module is compiled from source; the record counts the
     Marcus .olean files the build produced.
  4. Forbidden-token scan of the checkout's Marcus/ sources.
The result goes to audit/build.json in the checkout this script was run from; the paper and
PROGRESS.md read it from there. The fresh checkout is removed afterwards unless --keep.
"""
import argparse
import datetime
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent          # this checkout's book directory
sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit import scan_sources  # noqa: E402
BOOK_REL = ROOT.relative_to(Path(subprocess.run(
    ["git", "rev-parse", "--show-toplevel"], cwd=ROOT, capture_output=True, text=True,
    check=True).stdout.strip()))


def run(cmd, cwd, log, env=None):
    t0 = time.time()
    with open(log, "w", encoding="utf-8") as fh:
        fh.write("$ " + " ".join(cmd) + "\n")
        fh.flush()
        res = subprocess.run(cmd, cwd=cwd, stdout=fh, stderr=subprocess.STDOUT, env=env)
    return res.returncode, round(time.time() - t0, 1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workdir", required=True, type=Path)
    ap.add_argument("--logs", required=True, type=Path)
    ap.add_argument("--rev", default="HEAD")
    ap.add_argument("--seed-from", type=Path)
    ap.add_argument("--keep", action="store_true")
    a = ap.parse_args()
    work = a.workdir.resolve()
    if work.exists():
        sys.exit(f"{work} exists; choose a fresh directory")
    logs = a.logs.resolve()
    logs.mkdir(parents=True, exist_ok=False)
    git = lambda *args: subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True)
    rev = git("rev-parse", a.rev).stdout.strip()
    on_origin = bool(git("branch", "-r", "--contains", rev).stdout.strip())
    rec = {"commit": rev, "on_origin": on_origin, "fresh_checkout": True,
           "seeded_from_local_sources": bool(a.seed_from),
           "date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
           "steps": {}}
    r = git("worktree", "add", "--detach", str(work), rev)
    if r.returncode:
        sys.exit("git worktree add failed: " + r.stderr)
    book = work / BOOK_REL
    try:
        manifest = json.loads((book / "lake-manifest.json").read_text(encoding="utf-8"))
        rec["toolchain"] = (book / "lean-toolchain").read_text(encoding="utf-8").strip()
        pins = {p["name"]: p["rev"] for p in manifest["packages"]}
        rec["pins"] = {k: pins[k] for k in ("TauCeti", "mathlib") if k in pins}
        if a.seed_from:
            seed = a.seed_from.resolve()
            for p in manifest["packages"]:
                dst = book / ".lake" / "packages" / p["name"]
                dst.parent.mkdir(parents=True, exist_ok=True)
                for cmd in (["git", "clone", "-q", "--shared", "--no-checkout",
                             str(seed / ".lake" / "packages" / p["name"]), str(dst)],
                            ["git", "-C", str(dst), "checkout", "-q", "--detach", p["rev"]],
                            ["git", "-C", str(dst), "remote", "set-url", "origin", p["url"]]):
                    if subprocess.run(cmd, capture_output=True).returncode:
                        sys.exit("seeding failed: " + " ".join(cmd))
        lake = str(book / "scripts" / "lake.sh")
        steps = [("mathlib_cache_get", [lake, "exe", "cache", "get"]),
                 ("tauceti_cache_mapping", [lake, "cache", "get", "--package=TauCeti",
                                            "--service=tauceti-public",
                                            "--repo=TauCetiProject/TauCeti",
                                            f"--rev={pins['TauCeti']}", "--mappings-only"]),
                 ("build", [lake, "build"])]
        for name, cmd in steps:
            code, secs = run(cmd, book, logs / f"{name}.log")
            rec["steps"][name] = {"exit_code": code, "seconds": secs}
            if code:
                break
        rec["exit_code"] = rec["steps"].get("build", {"exit_code": "not reached"})["exit_code"]
        text = (logs / "build.log").read_text(encoding="utf-8") if (logs / "build.log").exists() else ""
        m = re.search(r"Build completed successfully \((\d+) jobs\)", text)
        rec["jobs"] = int(m.group(1)) if m else None
        out_dir = book / ".lake" / "build" / "lib" / "lean"
        rec["compiled_marcus_modules"] = (len(list((out_dir / "Marcus").rglob("*.olean")))
                                          + (out_dir / "Marcus.olean").exists())
        rec["build_errors"] = len(re.findall(r"^error:", text, re.M))
        rec["forbidden_token_hits"] = scan_sources(book)
        rec["lean_files"] = len(list((book / "Marcus").rglob("*.lean"))) + 1
        rec["logs"] = str(logs)
    finally:
        if not a.keep:
            git("worktree", "remove", "--force", str(work))
            rec["checkout_removed"] = True
    out = ROOT / "audit" / "build.json"
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(rec, indent=1) + "\n", encoding="utf-8")
    print(json.dumps({k: rec.get(k) for k in ("commit", "exit_code", "jobs",
                                              "compiled_marcus_modules", "build_errors")}))
    print("forbidden-token hits:", len(rec.get("forbidden_token_hits", [])), "| logs:", logs)
    return 0 if rec.get("exit_code") == 0 and not rec.get("forbidden_token_hits") else 1


if __name__ == "__main__":
    sys.exit(main())
