# The 1/n correction for Latin rectangles with a linear number of rows and a decoupling criterion for Latin squares

Dilan Steven Mejia

This repository contains the paper and the Lean 4 formalisation of its main results.

| Folder | Contents |
|---|---|
| `en/paper/` | The paper: LaTeX sources, which compile with XeLaTeX, the figures with the programs that generate them, and the PDF |
| `lean/` | The Lean 4 project (Lean 4.27.0, Mathlib `a3a10db0`): sources, target theorems, checking scripts and fingerprints |
| `lean/base/articulo1/` | The formalisation of the first paper of the series, which this project imports. Its files are identical to those in the `lean/` folder of [latin-rectangles-linear-rows](https://github.com/Dilanst/latin-rectangles-linear-rows) |

## Verified results

The declarations are in the namespace `Erdos725.Articulo2`.

| Result in the paper | Declaration | Hypotheses | File |
|---|---|---|---|
| Theorem 1.1 | `teoremaAp_final` | None | `lean/Erdos725Articulo2/ApFinal.lean` |
| Theorem 1.2 | `teoremaB_final` | None | `lean/Erdos725Articulo2/BFinal.lean` |
| Theorem 1.3 | `teoremaSp_final` | None | `lean/Erdos725Articulo2/SublinealSinHipotesis.lean` |
| Theorem 1.4 | `equivalencia_de_CM` | `HipCMCentral` | `lean/Erdos725Articulo2/EquivalenciaCentral.lean` |
| Theorem 1.6 | `teoremaD_final` | None | `lean/Erdos725Articulo2/DFinal.lean` |
| Theorem 1.7 | `teoremaE_de_ONeil` | `HipONeilSimpleE` | `lean/Erdos725Articulo2/ExtensionPorONeil.lean` |
| Proposition 8.3 | `proposicion_fina_final` | The two hypotheses of the statement | `lean/Erdos725Articulo2/BFinal.lean` |

`HipCMCentral` is the central case of Canfield and McKay's Theorem 1(b): Δ(n,j)/(An²) → 0 for
j = ⌊n/2⌋. `HipONeilSimpleE` asks that, for each fixed a ≥ 2, the probability of simplicity in the
configuration model be at least some δₐ > 0 for all sufficiently large n; O'Neil's limit
e^(−(a−1)²/2) implies it. Conjectures 1.5 and 1.8 are stated as `ConjeturaC2` and `ConjeturaAB`, and
both remain open.

The statements are in `lean/Erdos725Articulo2/Enunciados.lean`. `HipCMCentral` and `ProposicionFina`
are defined in `lean/Erdos725Articulo2/Cuadrado.lean`, and `HipONeilSimpleE` in
`lean/Erdos725Articulo2/ConfiguracionPuntosE.lean`. For all the proved declarations, `#print axioms`
reports only `propext`, `Classical.choice` and `Quot.sound`. Section 11 of the paper states the scope
of nine auxiliary lemmas whose formal proofs give the estimates used in the main theorems, and lists
the remarks, heuristic and computations that lie outside the verification.

## Checking

With [elan](https://github.com/leanprover/elan) installed, run from `lean/`:

```sh
lake exe cache get
python3 comprobar.py
```

`comprobar.py` compares the sources with the fingerprints in `firmas.json` and the dependency with
`base_articulo1.sha256`, compiles every source with warnings treated as errors, compares the target
theorems in `Objetivos.lean` with their fixed signatures, and queries the axioms of the 1070 public
declarations. `auditar_exportados.py`, which it calls, repeats the axiom check for every compiled
declaration of the namespace. It ends with the line
`Control completo: 1070 consultas, 330 definiciones, 740 resultados cerrados y 0 objetivos pendientes.`
(complete check: 1070 queries, 330 definitions, 740 closed results and no pending targets).

To repeat the kernel check, build the tag `v4.27.0` of
[lean4checker](https://github.com/leanprover/lean4checker) and run, from `lean/`,
`lake env <path>/lean4checker <module>` for each module. A clean rebuild from an empty directory with
the official Mathlib cache reproduced all 1070 axiom reports, and lean4checker accepted the 294
modules of this project and the 269 modules of the dependency.
