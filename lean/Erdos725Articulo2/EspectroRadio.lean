import Erdos725Articulo2.PropagadorRadio
import Erdos725Articulo1.PerturbacionHessiano

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

theorem fila_radio {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, |D i j-U n i j| ≤ radioLineas D :=
  (le_ciSup (Finite.bddAbove_range (fun i => ∑ j, |D i j-U n i j|)) i).trans (le_max_left _ _)

theorem columna_radio {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∑ i, |D i j-U n i j| ≤ radioLineas D :=
  (le_ciSup (Finite.bddAbove_range (fun j => ∑ i, |D i j-U n i j|)) j).trans (le_max_right _ _)

theorem norma_radio {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ) :
    ‖D-U n‖ ≤ radioLineas D :=
  norma_por_filas_columnas _ ((sum_nonneg fun _ _ => abs_nonneg _).trans (fila_radio D ⟨0,hn⟩))
    (fila_radio D) (columna_radio D)

theorem traza_radio {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (hM : 1≤M) (h : ∀ i j, D i j ≤ M/n) :
    ((D-U n)ᵀ * (D-U n)).trace ≤ M*radioLineas D := by
  have hh (i j : Fin n) : |D i j-U n i j| ≤ M/(n:ℝ) := by
    simpa [Propagador.simetrico,U] using Propagador.primera_entrada hn hD hM h (.inl i) (.inr j)
  change (∑ j, ∑ i, (D i j-U n i j)*(D i j-U n i j)) ≤ _
  calc
    _ ≤ ∑ j, ∑ i, (M/(n:ℝ))*|D i j-U n i j| := by
      apply sum_le_sum; intro j _
      apply sum_le_sum; intro i _
      rw [← sq, ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (hh i j) (abs_nonneg _)
    _ ≤ ∑ _j : Fin n, (M/(n:ℝ))*radioLineas D := by
      apply sum_le_sum; intro j _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (columna_radio D j) (div_nonneg (by linarith) (Nat.cast_nonneg _))
    _ = _ := by simp; field_simp

end Erdos725.Articulo2
