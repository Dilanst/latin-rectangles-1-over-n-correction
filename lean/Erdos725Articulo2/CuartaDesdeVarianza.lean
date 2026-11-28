import Erdos725Articulo2.RestoEspectral

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

/-- Escisión según la traza del cuadrado: suficiente para la media de la traza cuarta. -/
theorem cuarta_por_varianza_fisica {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ‖A‖<1)
    {q T : ℝ} (hT : 2*q ≤ T) :
    let B := Aᵀ*A
    (B^4).trace ≤ Real.sqrt T*(B^3).trace + 4*((B^2).trace-q)^2 := by
  let B := Aᵀ*A
  let H := (gram_semidefinida A).isHermitian
  let x := H.eigenvalues
  have hlt (i) : x i < 1 := (espectro_gram A i).2.trans_lt (by
    nlinarith only [mul_pos (sub_pos.mpr hA) (show 0<1+‖A‖ by positivity)])
  have ht (r : ℕ) : (B^r).trace = ∑ i, x i^r := by
    simpa only [pow_zero,mul_one,one_mul] using traza_potencias_resolvente H hlt r 0
  have hx (i) : 0 ≤ x i := (espectro_gram A i).1
  let eps := (B^2).trace
  have hi (i : Fin n) : (x i)^2 ≤ eps := by
    dsimp only [eps]
    rw [ht]
    exact single_le_sum (f:=fun j => (x j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  have he : 0 ≤ eps := by dsimp only [eps]; rw [ht]; exact sum_nonneg fun i _ => sq_nonneg _
  have t3 : 0 ≤ (B^3).trace := by rw [ht]; exact sum_nonneg fun i _ => pow_nonneg (hx i) _
  change (B^4).trace ≤ Real.sqrt T*(B^3).trace + 4*(eps-q)^2
  by_cases h : eps ≤ T
  · have hs : ∀ i, x i ≤ Real.sqrt T := fun i =>
      (Real.le_sqrt (hx i) (he.trans h)).mpr ((hi i).trans h)
    have hh (i) : x i^4 ≤ Real.sqrt T*x i^3 := by
      rw [show x i^4=x i*x i^3 by ring]
      exact mul_le_mul_of_nonneg_right (hs i) (pow_nonneg (hx i) _)
    rw [ht,ht,mul_sum]
    exact (sum_le_sum fun i _ => hh i).trans (le_add_of_nonneg_right (by positivity))
  · have hh (i) : (x i)^4 ≤ eps*(x i)^2 := by
      rw [show x i^4=x i^2*x i^2 by ring]
      exact mul_le_mul_of_nonneg_right (hi i) (sq_nonneg _)
    have hh' := sum_le_sum (s:=univ) fun i _ => hh i
    rw [← mul_sum,← ht,← ht] at hh'
    have he2 : eps≤2*(eps-q) := by linarith
    have hpow := pow_le_pow_left₀ he he2 2
    apply hh'.trans
    change eps*eps ≤ _
    nlinarith only [hpow,mul_nonneg (Real.sqrt_nonneg T) t3]

end Erdos725.Articulo2
