"""Writes the common definitions (gen/preamble.txt) into every Lean file of the folder above, in
place of the text between `namespace UE05Followup` and the first `end model`, or of the mark @@PREAMBLE@@.
usage: python gen/preamble.py"""
import pathlib
here = pathlib.Path(__file__).resolve().parent
text = (here / "preamble.txt").read_text(encoding="utf-8").strip()
for p in sorted(here.parent.glob("*.lean")):
    t = p.read_text(encoding="utf-8")
    if "@@PREAMBLE@@" in t:
        new = t.replace("@@PREAMBLE@@", text)
    else:
        a, b = t.index("namespace UE05Followup"), t.index("end model") + len("end model")
        new = t[:a] + text + t[b:]
    if new != t:
        p.write_text(new, encoding="utf-8", newline="\n")
        print("written:", p.name)
    else:
        print("unchanged:", p.name)
