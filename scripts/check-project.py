#!/usr/bin/env python3
"""Fast consistency checks for this project. Lean checks the actual proofs."""

import argparse
import hashlib
import json
import os
import re
from pathlib import Path
from urllib.request import urlopen

try:
    import tomllib
except ImportError:
    import tomli as tomllib

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = (
    "https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/"
    "99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json"
)
SCHEMA_HASH = "25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce"
LICENSE_HASH = "b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1"
TARGETS = [
    "DirichletPolya.counting_bound",
    "DirichletPolya.strict_polya",
    "DirichletPolya.spectral_data",
    "DirichletPolya.quantitative_counting_bound",
    "DirichletPolya.main_theorem",
    "DirichletPolya.main_theorem_v19",
]
RESULTS = [
    "DirichletPolya.main_theorem_v19",
    "DirichletPolya.main_theorem",
    "DirichletPolya.quantitative_counting_bound",
    "DirichletPolya.counting_bound",
    "DirichletPolya.strict_polya",
]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUTHORS = ["Xiang He", "Quanyu Tang", "Zuoqin Wang"]


def require(ok, message):
    if not ok:
        raise SystemExit(f"error: {message}")


def load_json(path):
    def unique(pairs):
        result = dict(pairs)
        require(len(result) == len(pairs), f"duplicate key in {path}")
        return result

    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=unique)


def check_metadata(schema_path):
    if schema_path:
        schema = schema_path.read_bytes()
    else:
        with urlopen(SCHEMA, timeout=45) as response:
            schema = response.read()
    require(hashlib.sha256(schema).hexdigest() == SCHEMA_HASH, "wrong schema hash")
    meta = yaml.safe_load(Path("formalization.yaml").read_bytes())
    jsonschema.validate(meta, json.loads(schema))
    require(meta["version"] == "v0.4", "expected formalization.yaml v0.4")
    project = meta["project"]
    require(0 < len(project["name"].strip()) <= 300, "invalid project name")
    require(project["authors"] == AUTHORS, "author list changed")
    require(meta["sources"][0]["authors"] == AUTHORS, "manuscript author list changed")
    require(project["responsible_maintainers"], "missing responsible maintainer")
    require(0 < len(project["description"].strip()) <= 10000, "invalid project description")
    require(project["license"] == "Apache-2.0", "unexpected license in metadata")
    license_hash = hashlib.sha256(Path("LICENSE").read_bytes()).hexdigest()
    require(license_hash == LICENSE_HASH, "license differs from the recorded Apache-2.0 text")
    citation = yaml.safe_load(Path("CITATION.cff").read_bytes())
    require(citation["license"] == project["license"], "citation license mismatch")
    names = [person["given-names"] + " " + person["family-names"] for person in citation["authors"]]
    require(names == AUTHORS, "citation authors differ from formalization.yaml")
    status = meta["status"]
    require(status["sorry_count"] == status["sorry_in_definitions"] == 0, "proof holes reported")
    require(set(status["axioms"]) == AXIOMS, "unexpected axiom list")
    require([r["declaration"] for r in status["main_results"]] == RESULTS, "main results changed")
    for entry in status["main_results"]:
        require(entry["file"] == "Solution.lean" and entry["comparator_config"] == "comparator.json",
                f"check the location of {entry['declaration']}")
        require(entry["sorry_count"] == 0 and set(entry["axioms"]) == AXIOMS, "check result status")
    print("Metadata, author list, citation and license verified.")


def check_packages():
    lean = Path("lean-toolchain").read_text().strip()
    require(re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+", lean), "expected a stable Lean release")
    lake = tomllib.loads(Path("lakefile.toml").read_text())
    require(set(lake["defaultTargets"]) == {"HighDimPolya", "Solution", "Challenge"}, "Lake targets")
    manifest = load_json("lake-manifest.json")
    require(manifest["name"] == lake["name"] == "HighDimPolya", "Lake package name mismatch")
    packages = manifest["packages"]
    for pkg in packages:
        require(pkg["type"] == "git" and pkg["url"].startswith("https://github.com/")
                and re.fullmatch("[0-9a-f]{40}", pkg["rev"]), f"unlocked package {pkg['name']}")
    mathlib, = [pkg for pkg in packages if pkg["name"] == "mathlib"]
    require(lake["require"] == [{"name": "mathlib", "git": mathlib["url"], "rev": mathlib["rev"]}],
            "Mathlib in lakefile.toml must match lake-manifest.json")
    require(mathlib["url"] == "https://github.com/leanprover-community/mathlib4",
            "check Mathlib upstream")
    pin = Path(".lake/packages/mathlib/lean-toolchain")
    if pin.exists():
        require(lean == pin.read_text().strip(), "Mathlib expects a different toolchain")
    print(f"{lean} with {len(packages)} pinned packages.")


def code_only(text):
    """Remove nested block comments, line comments and strings for simple source checks."""
    tokens = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"')
    delimiters = re.compile(r"/-|-/")
    pos, depth, out = 0, 0, []
    while match := (delimiters if depth else tokens).search(text, pos):
        if depth == 0:
            out.extend((text[pos:match.start()], " "))
        if match[0] == "/-":
            depth += 1
        elif depth and match[0] == "-/":
            depth -= 1
        pos = match.end()
    require(depth == 0, "unterminated comment")
    return "".join(out) + text[pos:]


def signatures(text):
    matches = re.findall(r"^theorem (\w+)(.*?) := by\n", text, flags=re.S | re.M)
    require(["DirichletPolya." + name for name, _ in matches] == TARGETS, "unexpected result names")
    return matches


def check_sources():
    config = load_json("comparator.json")
    require(set(config) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"},
            "unexpected Comparator fields")
    require(config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution",
            "unexpected entry points")
    require(config["theorem_names"] == TARGETS, "Comparator must check all six targets")
    require(set(config["permitted_axioms"]) == AXIOMS, "unexpected permitted axioms")
    imports, sources = {}, {}
    for root, dirs, files in os.walk("."):
        dirs[:] = [d for d in dirs if d not in {".git", ".lake", ".venv", "logs"}]
        for name in files:
            path = Path(root) / name
            if path.suffix != ".lean":
                continue
            require(not path.is_symlink(), f"symlink: {path}")
            raw = path.read_text(encoding="utf-8")
            text = code_only(raw)
            require(re.match(r"\s*module\s", text), f"missing module header: {path}")
            n = len(raw.splitlines())
            require(n <= 10000, f"over 10,000 lines: {path}")
            module = ".".join(path.with_suffix("").parts)
            if module == "Challenge":
                require(n <= 1000 and path.stat().st_size <= 100 * 1024, "Challenge exceeds registry limits")
                require(text.count("sorry") == len(TARGETS), "unexpected statement placeholders")
            else:
                require(not re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|"
                                      r"ofReduceBool|ofReduceNat|trustCompiler)\b", text),
                        f"check proof source: {path}")
            sources[module] = raw
            imports[module] = re.findall(r"^\s*(?:(?:public|meta) )*import ([\w.]+)", text, re.M)
    require(imports["Challenge"] and all(m.startswith("Mathlib.") for m in imports["Challenge"]),
            "the statement must import only Mathlib")
    definitions = sources["HighDimPolya.Statement"].split("end DirichletPolya")[0]
    require(sources["Challenge"].startswith(definitions), "statement definitions have diverged")
    require(signatures(sources["Solution"]) == signatures(sources["Challenge"]), "signatures differ")

    seen, pending = set(), ["Solution"]
    while pending:
        mod = pending.pop()
        if mod in seen or mod.split(".")[0] in {"Lean", "Mathlib"}:
            continue
        require(mod != "Challenge", "Solution depends on Challenge")
        require(mod in imports, f"missing proof module {mod}")
        seen.add(mod)
        pending.extend(imports[mod])
    require(set(sources) - seen == {"Challenge", "verification.Audit"},
            f"check files outside the solution: {sorted(set(sources) - seen)}")
    print(f"{len(sources)} Lean sources checked. Solution reaches {len(seen)} modules.")
    print("Definition text and all six theorem signatures match.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path, help="use a local copy of the pinned v0.4 schema")
    args = parser.parse_args()
    if args.schema:
        args.schema = args.schema.resolve()
    os.chdir(ROOT)
    check_packages()
    check_sources()
    check_metadata(args.schema)
