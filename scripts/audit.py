"""Small source checks and an optional fresh Lean axiom audit after lake build."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / "comparator.json").read_text())
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAMES = [
    "HartshorneC.Full.exists_prime_counterexample",
    "HartshorneC.ResidueFactorPilot.exists_noetherian_localDomain_surjective_factor",
    "HartshorneC.PrimeLocalLiftPilot.finiteFlatLiftStage",
    "HartshorneC.PrimeLocalLiftPilot.noLocalLift",
    "HartshorneC.geometric_conjectureC",
    "HartshorneC.prime_field_no_scheme_lift",
    "HartshorneC.PointedFamily.lift_of_mem_closure",
    "HartshorneC.HilbertSchemeAt.exists_chart",
    "HartshorneC.comparison",
    "HartshorneC.prime_field_hilbert_obstruction",
    "HartshorneC.prime_field_no_local_lift",
]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def source_checks():
    require(set(CONFIG["permitted_axioms"]) == AXIOMS, "Unexpected permitted axioms")
    require(CONFIG["theorem_names"] == [NAMES[-1]], "Unexpected target")
    require(CONFIG["challenge_module"] == "Challenge", "Unexpected challenge")
    require(CONFIG["solution_module"] == "Solution", "Unexpected solution")
    sources = {}
    for path in ROOT.rglob("*.lean"):
        rel = path.relative_to(ROOT)
        if set(rel.parts) & {".lake", ".git"}:
            continue
        require(not path.is_symlink(), f"Symlink at {rel}")
        text = path.read_text(encoding="utf-8")
        require(text.startswith("module\n"), f"Missing module header in {rel}")
        require(len(text.splitlines()) <= 10000, f"Long file {rel}")
        sources[".".join(rel.with_suffix("").parts)] = text
    challenge = sources["Challenge"]
    require(len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 102400,
            "Challenge exceeds limits")
    imports = re.compile(r"^(?:public )?import (\S+)", re.MULTILINE)
    require(all(i.startswith("Mathlib.") for i in imports.findall(challenge)),
            "Non-Mathlib challenge import")
    require(challenge.count("sorry") == 1, "Expected one statement placeholder")
    start = "theorem prime_field_no_local_lift"
    endpoint = challenge[challenge.index(start):].split("  sorry")[0]
    require(endpoint in sources["Solution"], "Endpoint differs")
    for marker in ["abbrev grading", "noncomputable def universalProjectiveSpace",
                   "noncomputable def universalStructure", "noncomputable def fromIntegers",
                   "noncomputable abbrev P3", "noncomputable def structureMap",
                   "noncomputable def ambientMap", "def HasFlatEmbeddedLift",
                   "noncomputable abbrev extended"]:
        snippet = challenge[challenge.index(marker):].split("\n\n")[0]
        require(snippet in sources["HartshorneC.Statement"], f"Definition differs: {marker}")
    pending, visited = ["Comparison"], set()
    suspicious = re.compile(
        r"\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by|native_decide|run_tac|"
        r"run_cmd|extern|opaque)\b"
    )
    while pending:
        mod = pending.pop()
        if mod in visited:
            continue
        require(mod != "Challenge", "The solution imports the challenge")
        visited.add(mod)
        source = sources[mod]
        # A quick lexical check only. Lean's transitive axiom report follows.
        code = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.DOTALL)
        match = suspicious.search(code)
        if match:
            raise SystemExit(f"Inspect {mod} at {match.group()}")
        for dep in imports.findall(code):
            if not dep.startswith(("Mathlib.", "StacksFrontier.")):
                pending.append(dep)
    require(set(sources) == visited | {"Challenge"}, "Unreachable source files")
    print(f"{len(visited)} files reached from Comparison. Challenge is separate.", flush=True)


def check_axioms():
    program = "module\nimport Comparison\n" + "".join(f"#print axioms {n}\n" for n in NAMES)
    with tempfile.TemporaryDirectory() as tmp:
        audit = Path(tmp) / "Audit.lean"
        audit.write_text(program, encoding="utf-8")
        run = subprocess.run(["lake", "env", "lean", str(audit)], cwd=ROOT, check=True,
                             text=True, stdout=subprocess.PIPE)
    print(run.stdout, end="")
    records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", run.stdout)
    require([name for name, _ in records] == NAMES, "Missing axiom report")
    for name, deps in records:
        require({a.strip() for a in deps.split(",")} <= AXIOMS, f"Review axioms for {name}")
    print(f"Checked {len(records)} transitive axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-only", action="store_true", help="Skip the Lean subprocess")
    args = parser.parse_args()
    source_checks()
    if not args.source_only:
        check_axioms()
