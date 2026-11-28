"""Control local de los archivos fijados de la entrega; ejecutar con python3 comprobar.py."""
import hashlib
import json
import os
import re
from concurrent.futures import ThreadPoolExecutor
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
SIG = json.loads(Path("firmas.json").read_text(encoding="utf-8"))
BASE = Path("base/articulo1")
GOALS = Path("Erdos725Articulo2/Objetivos.lean")
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(r"^(?:noncomputable )?(?:def|abbrev|theorem) (\w+)", re.M)


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def files(top, omit):
    for prefix, dirs, items in os.walk(top):
        dirs[:] = [d for d in dirs if d not in omit]
        for item in items:
            yield Path(prefix) / item


def run(*args, data=None, expected=None):
    p = subprocess.run(args, input=data, encoding="utf-8", stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if expected is None:
        require(p.returncode == 0, " ".join(args) + "\n" + p.stdout)
    else:
        require((p.returncode == 0) == expected, " ".join(args) + "\n" + p.stdout)
    return p.stdout


def public_names(text):
    stack = []
    found = []
    for line in text.splitlines():
        scope = re.match(r"^(namespace|section)(?:\s+([\w.]+))?\s*$", line)
        if scope:
            stack.append(scope[2] if scope[1] == "namespace" else "")
        if re.match(r"^end(?:\s+[\w.]+)?\s*$", line):
            stack.pop()
        decl = re.match(r"^(?:noncomputable )?(def|abbrev|theorem|lemma|structure|inductive) ([\w.]+)", line)
        if decl:
            qualified = ".".join([p for p in stack if p] + [decl[2]])
            prefix = "Erdos725.Articulo2."
            require(qualified.startswith(prefix), qualified)
            found.append(qualified[len(prefix):])
    return found


def check_tree():
    for name, h in SIG["archivos"].items():
        require(sha(Path(name)) == h, "Huella distinta: " + name)
    ledger = Path("base_articulo1.sha256")
    require(sha(ledger) == SIG["sello_base"], "Índice de la dependencia distinto")
    listed = {}
    for row in ledger.read_text(encoding="utf-8").splitlines():
        h, name = row.split(None, 1)
        listed[Path(name.lstrip("*"))] = h
    actual = {p.relative_to(BASE) for p in files(BASE, {".lake", ".git"})}
    require(actual == set(listed), "Inventario de la dependencia")
    require(len(listed) == 275 and all(sha(BASE/p) == h for p, h in listed.items()),
            "Huellas del artículo 1")
    print("Base por ruta: los 275 archivos del índice coinciden.", flush=True)
    own = sorted(p for p in files(Path("."), {"base", ".lake", ".git"}) if p.suffix == ".lean")
    require({p.as_posix() for p in own} == {p for p in SIG["archivos"] if p.endswith(".lean")},
            "Inventario de las fuentes propias")
    denied = r"\b(?:admit|axiom|native_decide|implemented_by|unsafe|unsafeCast|sorryAx)\b"
    names, marks = [], {}
    for p in own:
        txt = p.read_text(encoding="utf-8")
        require(not re.search(denied, txt), f"Construcción no permitida en {p}")
        require(set(re.findall(r"\bset_option\s+([\w.]+)", txt)) <= {"maxHeartbeats", "maxRecDepth"},
                f"Opción no permitida en {p}")
        require(not re.search(r"(?m)^\s*(?:public\s+)?import\s+.*\bObjetivos\b", txt),
                f"Importación de objetivos en {p}")
        names.extend(public_names(txt))
        for i, line in enumerate(txt.splitlines(), 1):
            if re.search(r"\bsorry\b", line):
                match = re.match(r"theorem (\w+).* := by sorry$", line)
                require(p == GOALS and match, f"Objetivo imprevisto en {p}:{i}")
                marks[i] = match[1]
    signatures = re.findall(r"(?m)^theorem ([^\n]+?) :=", GOALS.read_text(encoding="utf-8"))
    require(signatures == SIG["firmas_objetivos"], "Firma o secuencia distinta en Objetivos")
    require(set(marks.values()) == set(SIG["objetivos"]) and len(marks) == len(SIG["objetivos"]),
            "Lista de objetivos")
    require(len(names) == len(set(names)), "Nombre público repetido")
    return own, names, marks


def check_messages(output, marks, severity):
    seen = []
    for line in output.splitlines():
        msg = json.loads(line)
        require(msg.get("severity") == severity and msg.get("data") == "declaration uses 'sorry'",
                line)
        seen.append(msg["pos"]["line"])
    require(sorted(seen) == sorted(marks), "Diagnósticos distintos de los previstos")


def main():
    own, names, marks = check_tree()
    print(run("lean", "--version").strip())
    require("version 4.27.0," in run("lean", "--version"), "Versión de Lean")
    print(run("lake", "--version").strip())
    print(run("lake", "build", "Erdos725Articulo2", "Erdos725Articulo2.Objetivos"), end="")
    def strict_source(p):
        msg = run("lake", "env", "lean", "-DwarningAsError=true", "--json", p.as_posix())
        require(not msg.strip(), msg)
        return p.as_posix()

    workers = min(4, max(1, int(os.environ.get("A2_CHECK_JOBS", "3"))))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for checked in pool.map(strict_source, (p for p in own if p != GOALS)):
            print("Estricto OK", checked, flush=True)
    for strict in [False, True]:
        options = ["-DwarningAsError=true"] if strict else []
        out = run("lake", "env", "lean", *options, "--json", GOALS.as_posix(), expected=not (strict and marks))
        check_messages(out, marks, "error" if strict else "warning")
    print(f"Objetivos: compilación ordinaria correcta; en modo estricto se observan los {len(marks)} avisos previstos.")
    for i, name in sorted(marks.items()):
        print(f"  {GOALS.as_posix()}:{i} {name}")
    ns = "Erdos725.Articulo2."
    queries = "import Erdos725Articulo2\nimport Erdos725Articulo2.Objetivos\n" + "".join("#print axioms " + ns + n + "\n" for n in names)
    out = run("lake", "env", "lean", "-DwarningAsError=true", "--stdin", data=queries)
    matches = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", out)
    require(len(matches) == len(names) and {n for n, _ in matches} == {ns+n for n in names}, "Consultas incompletas")
    for n, s in matches:
        ax = {i.strip() for i in s.split(",") if i.strip()}
        pending = n[len(ns):] in marks.values()
        require(ax <= (ALLOW | ({"sorryAx"} if pending else set())) and (("sorryAx" in ax) == pending), n)
    import sys
    extra = run(sys.executable, "auditar_exportados.py", ".")
    print("INICIO DE EXPORTADOS")
    print(extra.rstrip())
    print("FIN DE EXPORTADOS")
    print("INICIO AXIOMAS")
    print(out.strip())
    print("FIN AXIOMAS")
    proof_names = [
        m for p in own for m in re.findall(r"(?m)^theorem (\w+)", p.read_text(encoding="utf-8"))
        if m not in marks.values()
    ]
    definitions = len(names) - len(proof_names) - len(marks)
    print(f"Control completo: {len(names)} consultas, {definitions} definiciones, "
          f"{len(proof_names)} resultados cerrados y {len(marks)} objetivos pendientes.")


if __name__ == "__main__":
    main()
