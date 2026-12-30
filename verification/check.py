"""Check v0.1's local source inventory, coverage links and saved Lean reports."""
from pathlib import Path
import re
import hashlib

root = Path(__file__).resolve().parents[1]
lean = root / "lean"
docs = root / "manuscript"
record = root / "verification"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def text(path):
    return path.read_text(encoding="utf-8")


def imports(path):
    for name in re.findall(r"^(?:(?:public|private) )?import (?:all )?NonlinearEW\.([.\w]+)", text(path), re.M):
        if name not in modules:
            modules.add(name)
            imports(lean / "NonlinearEW" / (name.replace(".", "/") + ".lean"))


modules = set()
imports(lean / "NonlinearEW.lean")
files = sorted((lean / "NonlinearEW").rglob("*.lean"))
require(modules == {".".join(f.relative_to(lean / "NonlinearEW").with_suffix("").parts) for f in files}, "Unreachable or missing library module")
reports = re.findall(r"^'NonlinearEW\.([^']+)' depends on axioms: \[([^\]]*)\]",
                     text(record / "axioms.txt"), re.M)
audit = text(lean / "Audit.lean")
names = re.findall(r"^#print axioms (.+)$", audit, re.M)
require(names and names == [n for n, _ in reports], "Axiom inventory mismatch")
origins = re.findall(r"^SOURCE NonlinearEW\.(\S+) (NonlinearEW\.\S+)$",
                     text(record / "axioms.txt"), re.M)
require(len(set(names)) == len(names) and names == [name for name, _ in origins],
        "Missing or repeated defining modules in the Lean report")
sources = {name: lean / (module.replace(".", "/") + ".lean") for name, module in origins}
for name, module in origins:
    require(module.removeprefix("NonlinearEW.") in modules, "Unknown defining module " + module)
for name, axioms in reports:
    require(set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
            "Unexpected axiom for " + name)
for name in re.findall(r"^#check (.+)$", audit, re.M):
    require(re.search(r"^NonlinearEW\." + re.escape(name) + r"(?:\.|\s)", text(record / "axioms.txt"), re.M),
            "Missing printed theorem " + name)
for path in files + [lean / "NonlinearEW.lean", lean / "Audit.lean", lean / "AllAxioms.lean"]:
    require(not re.search(r"\b(sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*(?:private\s+)?axiom\s",
                          text(path), re.M), "Inspect Lean source " + path.name)
print(len(modules), "library modules and", len(reports), "saved axiom reports")
inventory = text(record / "all-axioms.txt").splitlines()
reported = {k: int(n) for k, n in (line.split("\t") for line in inventory[:-1])}
require(set(reported) == {"NonlinearEW." + n for n in modules} | {"NonlinearEW"},
        "AllAxioms source inventory mismatch")
totals = re.fullmatch(
    r"MODULES (\d+)  DECLARATIONS (\d+)  THEOREMS (\d+)  PRIVATE_THEOREMS (\d+)  "
    r"MODULE_ENTRIES (\d+)  THEOREM_ENTRIES (\d+)  REPEATED_NAMES (\d+)  UNEXPECTED 0",
    inventory[-1],
)
require(totals is not None, "Incomplete all-axioms report")
size, decls, theorems, private, entries, thm_entries, repeated = map(int, totals.groups())
require(size == len(reported) == len(inventory) - 1 and decls >= theorems >= private
        and sum(reported.values()) == thm_entries and entries >= thm_entries
        and 0 <= thm_entries - theorems <= entries - decls
        and 0 <= repeated <= entries - decls and (repeated == 0) == (entries == decls),
        "Inconsistent declaration or module-entry counts")
print(inventory[-1])

# This checks the saved printout. Audit.lean tests the actual Lean types by application.
saved = text(record / "axioms.txt")
for suffix in ("uniform_bridge_power", "bridge_prop", "uniform_bridge_estimate"):
    full = "NonlinearEW.Ordered." + suffix
    blocks = re.findall(r"^" + re.escape(full) + r"(?:\.|\s)[^\n]*(?:\n[ \t]+[^\n]*)*", saved, re.M)
    require(len(blocks) == 1, "Missing or duplicated type for " + full)
    sig = blocks[0]
    tokens = ["∀ᶠ", "α β κ", "{Ω :", "{P :", "{N :", "SatisfiesMecke"]
    if suffix == "uniform_bridge_estimate":
        tokens = ["∃ C c"] + tokens[:2] + ["∃ (A :"] + tokens[2:]
    offsets = [sig.find(token) for token in tokens]
    require(min(offsets) >= 0 and offsets == sorted(offsets),
            "Inspect the order of quantifiers in " + full)
print("Three uniform bridge signatures in the selected report")
origin = lean / "NonlinearEW" / "Source"
orig_files = {}
for line in text(origin / "ORIGIN.sha256").splitlines():
    sha, suffix = line.split("  ")
    f = origin / suffix.removeprefix("LevyIntegration/")
    raw = text(f).removeprefix("-- EW v0.1 local copy from LevyIntegration. Gaussian import paths have been changed.\n")
    raw = raw.replace("import NonlinearEW.Source.Gaussian.", "import LevyIntegration.Gaussian.")
    require(hashlib.sha256(raw.encode()).hexdigest() == sha, "Upstream digest mismatch for " + suffix)
    orig_files[f] = sha
require(set(orig_files) == set(origin.rglob("*.lean")), "Source inventory mismatch")
index = text(record / "COVERAGE.md")
for doc in ("main", "companion"):
    source = text(docs / (doc + ".tex"))
    require((docs / (doc + ".pdf")).stat().st_size > 1000, "Missing PDF for " + doc)
    statements = re.findall(r"\\begin\{(?:theorem|lemma|proposition|corollary)\}", source)
    stamped = re.findall(r"^\\LeanMark\{([^}]+)\}\{[^}]+\}\s*"
                         r"\\begin\{(?:theorem|lemma|proposition|corollary)\}"
                         r"(?:\[[^]]*\])?\\label\{\1\}", source, re.M)
    marks = re.findall(r"^\\LeanMark(?:Display)?\{([^}]+)\}\{([^}]+)\}", source, re.M)
    rows = re.findall(r"^\\LeanRow\{[^}]+\}\{([^}]+)\}", source, re.M)
    displays = re.findall(r"^\\LeanDisplayRow\{([^}]+)\}\{([^}]+)\}", source, re.M)
    require(len(stamped) == len(statements) and stamped == rows, "Unmarked statement in " + doc)
    require(len(marks) == len(dict(marks)) == len(rows) + len(displays), "Duplicate or missing marks")
    require(set(displays) <= set(marks), "Display status mismatch in " + doc)
    entries = re.findall(r"^\| " + doc + r" \| ([^|]+) \| [^|]+ \| ([^|]+) \| (.*) \|$", index, re.M)
    require([(k, s) for k, s, _ in entries] == marks, "Update the index for " + doc)
    for key, status, refs in entries:
        links = re.findall(r"\[([^\]]+)\]\(([^)]+)\)", refs)
        require(bool(links) == (status != "Not covered"), "Inspect " + key)
        for name, path in links:
            target = record / path
            require(target.is_file(), "Missing " + path)
            require(name in sources, "Absent from audit: " + name)
            require(sources[name].resolve() == target.resolve(),
                    f"{name} belongs to {sources[name].name}, not {path}")
            require(re.search(r"\b(?:theorem|lemma|def|structure) (?:\w+\.)*" +
                              re.escape(name.split(".")[-1]) + r"\b", text(target)),
                    "Declaration missing from " + path)
    print(doc, len(statements), "numbered statements and", len(displays), "marked displays")
