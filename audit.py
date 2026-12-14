"""Check all declared theorems against the standard Lean axiom allowlist."""
from pathlib import Path
import re, subprocess, tempfile

sources = [Path("MCSP.lean"), *sorted(Path("MCSP").glob("*.lean"))]
theorems = []
for path in sources:
    stack = []
    for line in path.read_text().splitlines():
        line = line.removeprefix("@[simp] ")
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        if line.startswith("end "):
            assert stack.pop() == line.split()[1]
        if line.startswith("theorem "):
            theorems.append(".".join(stack + [line.split()[1]]))
        if re.search(r"\b(axiom|sorry|admit|partial|unsafe|native_decide|implemented_by|extern)\b",line.split("--")[0]):
            raise SystemExit(f"review required in {path}: {line}")
    assert not stack, path
with tempfile.TemporaryDirectory() as tmp:
    file = Path(tmp) / "Review.lean"
    file.write_text("import MCSP.Trace\n" + "".join("#print axioms " + t + "\n" for t in theorems))
    out = subprocess.check_output(["lake","env","lean","-DwarningAsError=true",str(file)],text=True)
print(out,end="")
for name in theorems:
    line, = [l for l in out.splitlines() if l.startswith("'" + name + "' ")]
    if "does not depend on any axioms" in line:
        continue
    names = set(line.split("[",1)[1].rstrip("]").split(", "))
    if not names <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit(line)
print(len(theorems),"theorems checked")
