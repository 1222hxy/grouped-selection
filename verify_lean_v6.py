"""Audit the recorded v6 Colab evidence offline. For a rebuild use lean-v6/verify.py."""
import ast
import hashlib
import json
import re
import zipfile
from pathlib import Path

root = Path(__file__).resolve().parent
src = root / "lean-v6"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def audit():
    with zipfile.ZipFile(root / "grouped-selection-lean-v6.zip") as z:
        require(z.testzip() is None, "ZIP CRC")
        require(len(z.namelist()) == len(set(z.namelist())) == 56, "Archive entries")
        for name in z.namelist():
            require(Path(name).name == name, name)
            require(z.read(name) == (src / name).read_bytes(), name)
        files = {n[:-5]: z.read(n) for n in z.namelist() if n.endswith(".lean")}
        log = z.read("lean-check.txt").decode()
        notebook = json.loads(z.read("GroupedSelection-v6.ipynb"))
        verifier = z.read("verify.py").decode()
    require(len(files) == 51, "Lean file count")
    cells = ["".join(c["source"]) for c in notebook["cells"] if c["cell_type"] == "code"]
    for cell in cells:
        compile(cell, "<notebook>", "exec")
    embedded = ast.literal_eval(cells[1].split("=", 1)[1].strip())
    require({n: s.encode() for n, s in embedded.items()} == files, "Notebook sources")
    require(verifier.endswith(cells[2]), "Notebook verification code")
    checks = ast.literal_eval(verifier.split("checks = ")[1].splitlines()[0])
    require(set(checks) == set(files), "Verification manifest")
    require(log.count("Mathlib db584cd6d46c92f209a44c0f1c829460d327499d") == 2, "Mathlib")
    require(log.count("Lean (version 4.33.0,") == 2, "Lean")
    require("sorryAx" not in log and "error:" not in log, "Lean errors")
    pairs = re.findall(r"^(\w+) Source SHA256 ([a-f0-9]{64})$", log, re.M)
    require(len(pairs) == 51 and list(dict(pairs)) == list(checks), "Source order")
    for name, data in files.items():
        require(hashlib.sha256(data).hexdigest() == dict(pairs)[name], name + " SHA-256")
        require(log.count("\n" + name + " Exit: 0 ") == 1, name + " compiler result")
        require(not re.search(rb"\b(?:sorry|admit|axiom|native_decide)\b", data), name)
    reports = re.findall(r"'GroupedSelection\.([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    expected = [th for entries in checks.values() for th in entries]
    require(len(reports) == len(set(expected)) == log.count("depends on axioms:") == 278,
            "Axiom report count")
    require(sorted(name for name, _ in reports) == sorted(expected), "Theorem names")
    for name, deps in reports:
        require(set(map(str.strip, deps.split(","))) <= {"propext", "Classical.choice", "Quot.sound"}, name)
    print("PASS - 51 source hashes, 278 axiom reports, ZIP and notebook match.")
    print("This audits recorded evidence. Use lean-v6/verify.py to recompile.")

if __name__ == "__main__":
    audit()
