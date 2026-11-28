import Erdos725Articulo2.ResolventeDosLazos

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.CoefResidual
open scoped Matrix.Norms.L2Operator
open private mixtos diagonal_resolvente eig_lt from Erdos725Articulo1.CoefResidual

namespace Erdos725.Articulo2

theorem diagonal_gram_decreciente {n : ℕ} (b : Mat n) (hr : ‖b‖ < 1) (i : Fin n) :
    ((B b)^2) i i≤B b i i := by
  let H := (gram_semidefinida b).isHermitian
  have hh (p : ℕ) : ((B b)^p) i i=∑ k, H.eigenvectorUnitary.val i k^2*H.eigenvalues k^p := by
    simpa only [pow_zero,mul_one] using diagonal_potencias_resolvente H (eig_lt b hr) p 0 i
  rw [hh 2,←pow_one (B b),hh 1]
  apply sum_le_sum
  intro k _
  simp only [pow_one]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [mul_nonneg (espectro_gram b k).1 (sub_nonneg.mpr (eig_lt b hr k).le)]

/-- El error cruzado usa las dos diagonales constantes, incluso si b está escalada. -/
theorem entrada_correccion_cruzada {n : ℕ} (b : Mat n) (hr : ‖b‖ < 1) {v : ℝ} (hv : 0≤v)
    (hf : ∀ i, (b*bᵀ) i i=v) (hc : ∀ j, B b j j=v) (i j : Fin n) :
    |Q b i j|≤Gamma b*v := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun k => b i k) (fun k => Der b k j)
  have hrow : ∑ k, b i k^2=v := by simpa [Matrix.mul_apply,sq] using hf i
  have hcol : ∑ k, Der b k j^2=((B b)^2*(G b)^2) j j := by
    rw [←(mixtos b hr).1]; simp [Matrix.mul_apply,sq]
  change (Q b i j)^2≤_ at hcs
  rw [hrow,hcol] at hcs
  have hd := ((diagonal_resolvente b hr 2 2 j).2).trans
    (mul_le_mul_of_nonneg_left (diagonal_gram_decreciente b hr j) (sq_nonneg _))
  rw [hc] at hd
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (gamma_pos b hr).le hv)).mp
  rw [sq_abs]
  exact (hcs.trans (mul_le_mul_of_nonneg_left hd hv)).trans_eq (by ring)

end Erdos725.Articulo2
