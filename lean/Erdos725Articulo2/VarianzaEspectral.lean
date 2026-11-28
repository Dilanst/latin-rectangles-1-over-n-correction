import Erdos725Articulo2.CuartaDesdeVarianza
import Erdos725Articulo2.TrazaCubicaUniforme
import Erdos725Articulo1.FilaLineal

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

/-- Varianza de la traza bajo la ley completa de los prefijos [momentos_f.tex, cor:vareps]. -/
def VarEpsilonFisica : Prop :=
  ∀ c : ℝ, 0<c → c<1 → ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ) ≤ c*n →
    let e := fun R : Fin m → Equiv.Perm (Fin n) => (((Centrada R)ᵀ*Centrada R)^2).trace
    mediaLat m n (fun R => (e R-mediaLat m n e)^2)  ≤  C/((n:ℝ)^2*Real.sqrt n)

theorem tres_cuadrado_le_epsilon_cubo {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ‖A‖<1) :
    let B := Aᵀ*A
    (B^3).trace^2  ≤  (B^2).trace^3 := by
  let H := (gram_semidefinida A).isHermitian
  let x := H.eigenvalues
  let B := Aᵀ*A
  have hlt (i) : x i<1 := (espectro_gram A i).2.trans_lt (by
    nlinarith only [mul_pos (sub_pos.mpr h) (show 0<1+‖A‖ by positivity)])
  have ht (r : ℕ) : (B^r).trace = ∑ i, x i^r := by
    simpa only [pow_zero,mul_one,one_mul] using traza_potencias_resolvente H hlt r 0
  let e := (B^2).trace
  have he : 0 ≤ e := ((gram_semidefinida A).pow 2).trace_nonneg
  have hh (i : Fin n) : x i  ≤  Real.sqrt e := by
    apply (Real.le_sqrt (espectro_gram A i).1 he).mpr
    dsimp only [e]; rw [ht]
    exact single_le_sum (f:=fun j => (x j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hsum : (B^3).trace  ≤  Real.sqrt e * e := by
    rw [ht]; dsimp only [e]; rw [ht, mul_sum]
    exact sum_le_sum fun i _ => (show x i^3=x i*x i^2 by ring).le.trans
      (mul_le_mul_of_nonneg_right (by simpa only [e,ht] using hh i) (sq_nonneg _))
  have hh2 := pow_le_pow_left₀ (((gram_semidefinida A).pow 3).trace_nonneg) hsum 2
  rw [mul_pow,Real.sq_sqrt he] at hh2
  exact hh2.trans_eq (by dsimp only [e,B]; ring)

end Erdos725.Articulo2
