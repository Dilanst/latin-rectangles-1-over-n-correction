import Erdos725Articulo2.Cuadrado

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Las columnas y los símbolos llevan las mismas etiquetas en los ejemplos. -/
def diagonalTres : Soporte 3 := fun i => {i}

/-- La familia vacía tiene una realización y deja disponibles las seis permutaciones. -/
theorem soporte_vacio_tres :
    (fun _ : Fin 3 => (∅ : Finset (Fin 3))) ∈ soportesRegulares 0 3 ∧
    realizaSoporte 0 (fun _ : Fin 3 => ∅) = 1 ∧
    evitaSoporte 1 (fun _ : Fin 3 => ∅) = 6 ∧
    ciclosCuatro (fun _ : Fin 3 => ∅) = 0 := by
  refine ⟨mem_filter.mpr ⟨mem_univ _, by decide⟩, ?_⟩
  decide

/-- En la diagonal, la única fila que la realiza es la identidad. -/
theorem soporte_diagonal_tres :
    diagonalTres ∈ soportesRegulares 1 3 ∧
    realizaSoporte 1 diagonalTres = 1 ∧ evitaSoporte 1 diagonalTres = 2 ∧
    ciclosCuatro diagonalTres = 0 := by
  refine ⟨mem_filter.mpr ⟨mem_univ _, by decide⟩, ?_⟩
  decide

/-- Las dos ordenaciones de los desarreglos realizan el mismo complemento. -/
theorem soporte_complementario_tres :
    (fun i => (diagonalTres i)ᶜ) ∈ soportesRegulares 2 3 ∧
    realizaSoporte 2 (fun i => (diagonalTres i)ᶜ) = 2 ∧
    evitaSoporte 1 (fun i => (diagonalTres i)ᶜ) = 1 ∧
    ciclosCuatro (fun i => (diagonalTres i)ᶜ) = 0 := by
  refine ⟨mem_filter.mpr ⟨mem_univ _, by decide⟩, ?_⟩
  decide

/-- La enumeración recorre todas las parejas de filas ordenadas en orden tres. -/
theorem dos_filas_orden_tres : L 2 3 = 12 := by decide

/-- Las nueve elecciones de dos columnas y dos símbolos forman ciclos distintos. -/
theorem cuatro_ciclos_soporte_completo_tres :
    ciclosCuatro (fun _ : Fin 3 => univ) = 9 := by decide

end Erdos725.Articulo2
