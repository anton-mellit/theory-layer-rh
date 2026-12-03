#!/usr/bin/env python3
"""Checks that the result is what it says. Usage (from the repository root, after `lake build`):

    python3 scripts/check.py

1. the book src/Foundations.lean is the frozen one (FROZEN.sha256) and imports nothing;
2. src/Main.lean imports only Foundations and proof modules (Proofs.*);
3. no sorry / admit / axiom / opaque anywhere in src/;
4-5. in Lean (scripts/Check.lean): RH.Foundations.Claims is a structure of type Prop declared in Foundations;
   Main declares exactly one constant, the theorem RH.claims : RH.Foundations.Claims;
6. `#print axioms RH.claims` (scripts/Axioms.lean) reports exactly propext, Classical.choice and Quot.sound.
Exit 0 when everything passes."""
import hashlib, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
IMPORT = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+(\S+)")


def strip_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def header_imports(path):
    out = []
    for line in strip_comments(open(path, encoding="utf-8").read()).split("\n"):
        s = line.strip()
        if not s or s.startswith("prelude") or s == "module":
            continue
        m = IMPORT.match(s)
        if not m:
            break
        out.append(m.group(1))
    return out


errors = []
for line in open(os.path.join(ROOT, "FROZEN.sha256")):
    if line.strip():
        h, path = line.split()
        if hashlib.sha256(open(os.path.join(ROOT, path), "rb").read()).hexdigest() != h:
            errors.append("frozen file changed: %s" % path)
if re.search(r"^\s*import\b", strip_comments(open(os.path.join(SRC, "Foundations.lean"), encoding="utf-8").read()), re.M):
    errors.append("Foundations.lean has an import")
for i in header_imports(os.path.join(SRC, "Main.lean")):
    if not (i == "Foundations" or i.startswith("Proofs.")):
        errors.append("Main.lean imports %s" % i)
n = 0
for dp, _, fs in os.walk(SRC):
    for f in fs:
        if f.endswith(".lean"):
            n += 1
            p = os.path.join(dp, f)
            body = strip_comments(open(p, encoding="utf-8").read())
            rel = os.path.relpath(p, ROOT)
            errors += ["gap: %s contains `%s`" % (rel, kw) for kw in ("sorry", "admit") if re.search(r"\b%s\b" % kw, body)]
            if re.search(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(axiom|opaque)\b", body, re.M):
                errors.append("gap: %s declares an axiom or opaque constant" % rel)
print("checked %d files" % n)
r = subprocess.run(["lake", "env", "lean", "--run", os.path.join(ROOT, "scripts", "Check.lean")],
                   cwd=ROOT, capture_output=True, text=True)
print(r.stdout.strip())
if r.returncode != 0:
    errors.append("Check.lean failed:\n" + (r.stderr.strip() or r.stdout.strip())[:3000])
EXPECTED = "'RH.claims' depends on axioms: [propext, Classical.choice, Quot.sound]"
r = subprocess.run(["lake", "env", "lean", os.path.join(ROOT, "scripts", "Axioms.lean")],
                   cwd=ROOT, capture_output=True, text=True)
out = " ".join(r.stdout.split())
print(out)
if r.returncode != 0 or out != EXPECTED:
    errors.append("#print axioms RH.claims: expected exactly\n  %s" % EXPECTED)
for e in errors:
    print("FAIL", e)
print("OK" if not errors else "%d problem(s)" % len(errors))
sys.exit(1 if errors else 0)
