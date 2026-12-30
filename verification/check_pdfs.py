"""Check the PDF proof links against COVERAGE.md. Requires pypdf."""
import re
from collections import Counter
from pathlib import Path

from pypdf import PdfReader


HERE = Path(__file__).resolve().parent
PAPERS = HERE.parent / "manuscript"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check(name):
    pdf = PdfReader(PAPERS / (name + ".pdf"))
    source = (PAPERS / (name + ".tex")).read_text(encoding="utf-8")
    coverage = (HERE / "COVERAGE.md").read_text(encoding="utf-8")
    rows = [line.split(" | ") for line in coverage.splitlines()
            if line.startswith("| " + name + " | ")]
    marks = re.findall(r"^\\LeanMark(?:Display)?\{([^}]+)\}\{([^}]+)\}", source, re.M)
    require(marks == [(r[1], r[3]) for r in rows], f"{name}: stale coverage table")
    require(pdf.metadata.author == "Juan Jimenez", f"{name}: incorrect author")
    targets = pdf.named_destinations
    require({f"coverage.{k}" for k, _ in marks} ==
            {k for k in targets if k.startswith("coverage.")},
            f"{name}: appendix destinations differ from the source")
    links = Counter()
    for i, page in enumerate(pdf.pages, 1):
        require("??" not in page.extract_text(), f"{name} p. {i}: unresolved reference")
        for ref in page.get("/Annots", []):
            link = ref.get_object()
            dest = link.get("/A", {}).get("/D")
            if not dest:
                continue
            require(dest in targets, f"{name} p. {i}: missing destination {dest}")
            links[i, dest] += 1
            if dest.startswith("coverage."):
                rect = link["/Rect"]
                require(0 <= rect[0] < rect[2] <= 81,
                        f"{name} p. {i}: {dest} outside the left margin")

    def page_of(dest):
        require(dest in targets, f"{name}: missing destination {dest}")
        return 1 + pdf.get_destination_page_number(targets[dest])

    aux = PAPERS / (name + ".aux")
    if aux.is_file():
        labels = {key: (number, int(page)) for key, number, page in
                  re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{(\d+)\}",
                             aux.read_text(encoding="utf-8"))}
    for row in rows:
        key, result = row[1:3]
        kind, number = result.split()
        entry = "coverage." + key
        anchor = ("equation." if kind == "Display" else "theorem.") + number
        back = "lean." + key if kind == "Display" else anchor
        page = page_of(anchor)
        if aux.is_file():
            require(labels.get(key) == (number, page), f"{name}: stale label {key}")
        require(page_of(back) == page, f"{name}: return link misses {result}")
        require(links[page, entry] == 2, f"{name}: missing margin link for {result}")
        require(links[page_of(entry), back] >= 1, f"{name}: missing return link for {result}")
    print(f"{name}: {len(pdf.pages)} pages, {len(rows)} paired proof links checked")


if __name__ == "__main__":
    for paper in ("main", "companion"):
        check(paper)
