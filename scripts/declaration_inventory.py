"""Inventory of the declarations of the Lean library, in source order.

Usage: python3 scripts/declaration_inventory.py [--write] [--env FILE]
With --write, regenerates AxiomAudit.lean and the list of declarations in the paper from the
sources.  Always compares AxiomAudit.lean, the names annotated in the paper and the sources.  With
--env, FILE is the output of `lake env lean scripts/EnvironmentInventory.lean`, and the names in the
compiled environment are compared with those in AxiomAudit.lean and in the paper.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = "RBoundAndMihlin"
TEX = ROOT / "paper" / "rboundedness_union_geometry_and_dyadic_mihlin.tex"
MODULES = re.findall(rf"^import {LIB}\.(\w+)", (ROOT / f"{LIB}.lean").read_text(), re.M)
DECL = re.compile(r"^(?:noncomputable\s+)?(?:theorem|def|instance)\s+([^\s:({\[]+)", re.M)
BEGIN, END = "% begin declarations\n", "% end declarations"


def main():
    names, table = [], []
    audit = [f"import {LIB}\n"]
    for mod in MODULES:
        short = DECL.findall((ROOT / LIB / f"{mod}.lean").read_text())
        names += [f"{LIB}.{n}" for n in short]
        audit.append(f"\n-- {mod} ({len(short)} declarations)\n")
        audit += [f"#print axioms {LIB}.{n}\n" for n in short]
        table.append(f"\\smallskip\\noindent\\emph{{{mod}}} ({len(short)}): "
                     + ", ".join(f"\\lean{{{n}}}" for n in short) + ".\\par\n")
        print(f"{mod}: {len(short)}")
    if "--write" in sys.argv:
        (ROOT / "AxiomAudit.lean").write_text("".join(audit))
        text = TEX.read_text()
        head, rest = text.split(BEGIN)
        tail = rest[rest.index(END):]
        TEX.write_text(head + BEGIN + "{\\footnotesize\n" + "".join(table) + "}\n" + tail)
    audited = re.findall(r"^#print axioms (\S+)", (ROOT / "AxiomAudit.lean").read_text(), re.M)
    body = TEX.read_text().split("\\begin{document}")[1]
    cited = {f"{LIB}.{n}" for n in re.findall(r"\\lean\{([^}#]+)\}", body)} - {f"{LIB}.{LIB}"}
    print("library:", len(names), "audit:", len(audited), "paper:", len(cited))
    print("not in paper:", sorted(set(names) - cited), "unknown in paper:", sorted(cited - set(names)))
    ok = len(names) == len(set(names)) == len(audited) and set(names) == set(audited) == cited
    if "--env" in sys.argv:
        listing = Path(sys.argv[sys.argv.index("--env") + 1]).read_text()
        env = re.findall(rf"^({LIB}\.\S+)$", listing, re.M)
        print("environment:", len(env), "audit:", len(audited), "paper:", len(cited))
        print("differences:", sorted(set(env) ^ set(audited)), sorted(set(env) ^ cited))
        ok = ok and len(env) == len(set(env)) and set(env) == set(audited) == cited
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
