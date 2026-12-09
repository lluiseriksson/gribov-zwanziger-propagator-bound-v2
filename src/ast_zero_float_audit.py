"""AST-level zero-float audit for src/ and tests/.

Enforces that no Python source file in src/ or tests/ contains:
  - float literals (e.g. 1.0, 1e-5)
  - calls to float()
  - floating-point scientific library imports (numpy, scipy, math, cmath)
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath"}
FORBIDDEN_CALLS = {"float"}


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"{path}:{node.lineno}: forbidden float literal {node.value!r}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden call to {node.func.id}()")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path}:{node.lineno}: forbidden import {alias.name!r}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                violations.append(f"{path}:{node.lineno}: forbidden from-import {node.module!r}")
    return violations


def run_audit(repo_root: pathlib.Path | None = None) -> list[str]:
    root = repo_root or pathlib.Path(__file__).resolve().parents[1]
    violations: list[str] = []
    for sub in ("src", "tests"):
        folder = root / sub
        if not folder.is_dir():
            continue
        for py_file in sorted(folder.rglob("*.py")):
            violations.extend(audit_file(py_file))
    return violations


def main() -> int:
    violations = run_audit()
    if violations:
        for v in violations:
            print(f"FAIL: {v}", file=sys.stderr)
        return 1
    print("AST ZERO-FLOAT AUDIT PASSED: 0 float literals, 0 float() casts, 0 float-library imports.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
