"""Reproduce six finite checks offline with CPython 3.13 and its standard library."""
import json
from pathlib import Path
import os
import subprocess
import sys

root = Path(__file__).resolve().parent
jobs = {"Round6": ("slots", "integration", "dynamic"),
        "Audit6Math": ("flows", "return_test", "geometry_test")}
if not __debug__ or os.getenv("PYTHONOPTIMIZE"):
    sys.exit("Enable assertions and clear PYTHONOPTIMIZE before running.")
print("Python", sys.version.split()[0], flush=True)
for folder, names in jobs.items():
    for name in names:
        script = root / folder / (name + ".py")
        data = subprocess.check_output([sys.executable, "-B", script.name], cwd=script.parent)
        expected = json.loads(script.with_suffix(".json").read_text(encoding="utf-8-sig"))
        if json.loads(data) != expected:
            sys.exit(f"Mismatch in {folder}/{name}.json")
        print("PASS", folder + "/" + name, flush=True)
