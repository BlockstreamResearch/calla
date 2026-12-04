#!/usr/bin/env python3
"""Map the paper labels that the formalization cites to their numbers in the paper.

    python3 scripts/labels.py path/to/main.aux          rewrite the table in README.md
    python3 scripts/labels.py --check path/to/main.aux  only compare; exit 1 if it is stale

`main.aux` is what LaTeX writes next to the PDF, with cleveref. Exit 2 if a cited label is not in it.
"""
import argparse
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
README = ROOT / "README.md"
BEGIN, END = "<!-- labels:begin -->", "<!-- labels:end -->"

KIND = {
    "theorem": "Theorem", "lemma": "Lemma", "proposition": "Proposition",
    "definition": "Definition", "remark": "Remark", "corollary": "Corollary",
    "equation": "Equation", "figure": "Figure", "table": "Table", "algoproto": "Algorithm",
    "section": "Section", "subsection": "Section", "subsubsection": "Section",
    "appendix": "Appendix",
}


def groups(s):
    """The top-level {...} groups of a string."""
    out, depth, start = [], 0, 0
    for i, c in enumerate(s):
        if c == "{":
            if depth == 0:
                start = i + 1
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                out.append(s[start:i])
    return out


def clean(title):
    """A title as plain text, or "" if it still contains LaTeX after the simple commands."""
    t = re.sub(r"\\scheme\s*\{([^{}]*)\}", r"\1", title)
    t = re.sub(r"\\(?:text|emph|textbf|textit)\s*\{([^{}]*)\}", r"\1", t)
    t = t.replace("--", "–").replace("~", " ").strip()
    return "" if re.search(r"[\\${}]", t) else t


def read_aux(path):
    """label -> (order, kind, number, title)."""
    entry, kind = {}, {}
    for line in path.read_text(errors="replace").splitlines():
        m = re.match(r"\\newlabel\{([^{}]*)\}", line)
        if not m:
            continue
        name, args = m.group(1), groups(line[m.end():])
        if not args:
            continue
        if name.endswith("@cref"):
            k = re.match(r"\{\[([a-z]+)\]", args[0])
            if k:
                kind[name[: -len("@cref")]] = k.group(1)
        else:
            fields = groups(args[0])
            if len(fields) >= 3:
                entry.setdefault(name, (fields[0], fields[2]))
    out = {}
    for i, (name, (number, title)) in enumerate(entry.items()):
        if name in kind:
            out[name] = (i, kind[name], number, title)
    return out


def describe(info):
    _, kind, number, title = info
    word = KIND.get(kind, kind.capitalize())
    if kind in ("section", "subsection", "subsubsection", "appendix"):
        word = "Appendix" if number[:1].isalpha() else "Section"
        t = clean(title)
        return f"{word} {number}" + (f", “{t}”" if t else "")
    return f"{word} {number}" if number else word


def cited(labels):
    """The labels that the sources cite, with the places. The table itself does not count."""
    prefixes = sorted({l.split(":")[0] for l in labels if ":" in l}, key=len, reverse=True)
    pat = re.compile(r"(?<![\w.:/])((?:%s):[A-Za-z][\w-]*)" % "|".join(prefixes))
    uses = {}
    files = sorted(ROOT.glob("*.md")) + sorted(ROOT.glob("CALLA.lean")) + sorted((ROOT / "CALLA").rglob("*.lean"))
    for f in files:
        text = f.read_text()
        if f == README and BEGIN in text and END in text:
            a, b = text.index(BEGIN), text.index(END)
            text = text[:a] + text[b:]
        for i, line in enumerate(text.splitlines(), 1):
            for m in pat.findall(line):
                uses.setdefault(m, []).append(f"{f.relative_to(ROOT)}:{i}")
    return uses


def table(labels, names):
    rows = sorted(names, key=lambda n: labels[n][0])
    return "\n".join(["| Label | In the paper |", "|---|---|"]
                     + [f"| `{n}` | {describe(labels[n])} |" for n in rows])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true", help="only compare the table in README.md")
    ap.add_argument("aux", type=pathlib.Path, help="the main.aux of the built paper")
    args = ap.parse_args()

    labels = read_aux(args.aux)
    if not labels:
        sys.exit(f"labels.py: no labels with cleveref data in {args.aux}")
    uses = cited(labels)
    missing = {n: w for n, w in uses.items() if n not in labels}
    if missing:
        for n, w in sorted(missing.items()):
            print(f"labels.py: not in the paper: {n} ({', '.join(w[:4])})", file=sys.stderr)
        return 2

    text = README.read_text()
    if BEGIN not in text or END not in text:
        sys.exit(f"labels.py: README.md has no {BEGIN} … {END}")
    a, b = text.index(BEGIN) + len(BEGIN), text.index(END)
    new = f"\n{table(labels, uses)}\n"
    if text[a:b] == new:
        print(f"labels.py: the table is up to date ({len(uses)} labels)")
        return 0
    if args.check:
        print("labels.py: the table in README.md is stale; run without --check", file=sys.stderr)
        return 1
    README.write_text(text[:a] + new + text[b:])
    print(f"labels.py: wrote {len(uses)} labels")
    return 0


if __name__ == "__main__":
    sys.exit(main())
