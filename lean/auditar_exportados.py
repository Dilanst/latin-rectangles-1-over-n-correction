"""Audita los .olean ya compilados del artículo II. Uso: python3 auditar_exportados.py PROYECTO."""

import json
from pathlib import Path
import subprocess
import sys


PACKAGE = "Erdos725Articulo2"
PREFIX = "Erdos725.Articulo2."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ROW = "AXIOMAS\t"
END = "FIN_ENTORNO\t"

# El prefijo se compara sobre Name, antes de convertir los nombres a texto.
# No se filtra por clase de declaración, nombre de archivo ni cantidad de axiomas.
QUERY = r"""
run_cmd
  let env ← Lean.getEnv
  let names := env.constants.toList.filterMap fun (n, _) =>
    if (`Erdos725.Articulo2).isPrefixOf n && !Lean.isPrivateName n then some n else none
  let names := names.toArray.qsort Lean.Name.quickLt
  for n in names do
    let axioms ← Lean.collectAxioms n
    let row := Lean.toJson (n.toString, (axioms.qsort Lean.Name.quickLt).map Lean.Name.toString)
    IO.println ("AXIOMAS\t" ++ row.compress)
  IO.println ("FIN_ENTORNO\t" ++ toString names.size)
"""


def make_query(project):
    root_module = project / f"{PACKAGE}.lean"
    module_dir = project / PACKAGE
    if not root_module.is_file() or not module_dir.is_dir():
        raise ValueError("Faltan el módulo raíz o el directorio del artículo II")
    sources = [root_module, *sorted(module_dir.rglob("*.lean"))]
    imports = ["import Lean"]
    for source in sources:
        parts = source.relative_to(project).with_suffix("").parts
        if any(any(c in part for c in "«»\r\n") for part in parts):
            raise ValueError(f"Nombre de módulo ilegible para Lean: {source}")
        imports.append("import " + ".".join(f"«{part}»" for part in parts))
    return "\n".join(imports) + "\n" + QUERY, len(sources)


def read_pending(project):
    names = json.loads((project / "firmas.json").read_text(encoding="utf-8-sig"))["objetivos"]
    if not isinstance(names, list) or any(not isinstance(n, str) or not n.isidentifier() for n in names):
        raise ValueError("Lista de objetivos no válida en firmas.json")
    if len(names) != len(set(names)):
        raise ValueError("Objetivos repetidos en firmas.json")
    return {PREFIX + n for n in names}


def audit(project):
    pending = read_pending(project)
    query, module_count = make_query(project)
    print(f"Módulos propios importados: {module_count}. Objetivos permitidos: {sorted(pending)}.", flush=True)
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        input=query, cwd=project, encoding="utf-8",
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    # Se conserva literalmente lo que emitió el proceso Lean, también si falló.
    print(run.stdout, end="", flush=True)
    if run.returncode:
        print(f"FALLO: Lean terminó con código {run.returncode}.")
        return 1
    seen, used_sorry, issues = set(), set(), []
    count = None
    for line in run.stdout.splitlines():
        if line.startswith(ROW):
            name, axioms = json.loads(line[len(ROW):])
            if (not isinstance(name, str) or not name.startswith(PREFIX) or
                    not isinstance(axioms, list) or not all(isinstance(a, str) for a in axioms)):
                raise ValueError(f"Registro de Lean no válido: {line}")
            if count is not None or name in seen:
                raise ValueError(f"Registro repetido o fuera de orden: {name}")
            seen.add(name)
            if "sorryAx" in axioms:
                used_sorry.add(name)
            allowed = STANDARD | ({"sorryAx"} if name in pending else set())
            extra = set(axioms) - allowed
            if extra:
                issues.append(f"{name} depende de {sorted(extra)}")
        elif line.startswith(END) and count is None:
            count = int(line[len(END):])
        elif line.strip():
            raise ValueError(f"Salida inesperada de Lean: {line}")
    if not seen or count != len(seen):
        issues.append(f"Inventario incompleto: Lean anunció {count} y se recibieron {len(seen)}")
    if pending - used_sorry:
        issues.append(f"Objetivos declarados en firmas.json sin sorryAx: {sorted(pending - used_sorry)}")
    if issues:
        for issue in issues:
            print("FALLO: " + issue)
        return 1
    print(f"OK: {len(seen)} declaraciones comprobadas, {len(used_sorry)} objetivos con sorryAx.")
    return 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print("Uso: python3 auditar_exportados.py DIRECTORIO_LAKE_COMPILADO")
        sys.exit(2)
    try:
        sys.exit(audit(Path(sys.argv[1]).resolve()))
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"FALLO: {error}")
        sys.exit(1)
