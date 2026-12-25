"""Build the companion and audit every declaration in the two local libraries."""

from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def verify():
    subprocess.run(["lake", "build", "Rates"], cwd=ROOT, check=True)
    result = subprocess.run(
        ["lake", "env", "lean", "-j4", "Audit.lean"],
        cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    requested = re.findall(
        r"^#print axioms (\S+)$", (ROOT / "Audit.lean").read_text(), re.MULTILINE
    )
    if not requested or len(set(requested)) != len(requested):
        raise ValueError("Expected a nonempty list of distinct declarations")
    checked = []
    for name, deps in re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        result.stdout,
    ):
        extra = {s.strip() for s in deps.split(",") if s.strip()} - ALLOWED
        if extra:
            raise ValueError(f"Unexpected axioms in {name}: {sorted(extra)}")
        checked.append(name)
    if checked != requested:
        raise ValueError("The named audit did not return all expected declarations")
    files = [ROOT / "Rates.lean"]
    for library in ["Rates", "Scalar"]:
        files.extend((ROOT / library).rglob("*.lean"))
    match = re.search(r"Checked (\d+) declarations in (\d+) local modules", result.stdout)
    if not match or int(match[1]) < len(checked) or int(match[2]) != len(files):
        raise ValueError(f"Expected an audit covering all {len(files)} local modules")
    print(f"All {len(checked)} named checks passed.")


if __name__ == "__main__":
    verify()
