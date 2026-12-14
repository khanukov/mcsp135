"""Re-elaborate in one module to avoid collisions of private matcher names in Lean 4.19 replay."""
from pathlib import Path
import os, subprocess, tempfile

def flatten(root):
    seen = set()
    def visit(module):
        if module in seen or module == "Std":
            return
        seen.add(module)
        path = Path(module.replace(".", "/") + ".lean")
        lines = path.read_text().splitlines()
        for line in lines:
            if line.startswith("import "):
                yield from visit(line.split()[1])
        yield "\n".join(l for l in lines if not l.startswith("import "))
    ordered = list(visit(root))
    expected = {"MCSP"} | {"MCSP."+f.stem for f in Path("MCSP").glob("*.lean")}
    if seen != expected:
        raise ValueError(f"Module mismatch {seen ^ expected}")
    return "import Std\n" + "\n".join(ordered) + "\n"

with tempfile.TemporaryDirectory(dir=".") as tmp:
    root = Path(tmp).resolve()
    (root/"Single.lean").write_text(flatten("MCSP.Verified"))
    subprocess.run(["lean","-t","0","-DwarningAsError=true","-o","Single.olean","Single.lean"],
                   cwd=root,check=True)
    env = dict(os.environ, LEAN_PATH=str(root), LEAN_ABORT_ON_PANIC="1")
    subprocess.run(["lean","--run","Replay.lean"],env=env,check=True)
