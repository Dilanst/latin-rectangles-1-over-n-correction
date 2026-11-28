import Erdos725Articulo2.CruceResolventeFisico
import Erdos725Articulo2.PatronesPrincipales
import Erdos725Articulo2.DosLazosFisicos

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas Erdos725.Articulo1.CoefResidual
open scoped Matrix.Norms.L2Operator
open private resolvente mixtos diagonal_resolvente eig_lt izq_trans norm_trans from Erdos725Articulo1.CoefResidual

namespace Erdos725.Articulo2

theorem entrada_cruzada_refinada {n : ℕ} (b : Mat n) (hr : ‖b‖ < 1) (i j : Fin n) :
    |Q b i j|≤Gamma b*Real.sqrt ((b*bᵀ) i i*(((B b)^2) j j)) := by
  let v := (b*bᵀ) i i
  let δ := ((B b)^2) j j
  have hrow : ∑ k, b i k^2=v := by simp [v,Matrix.mul_apply,sq]
  have hcol : ∑ k, Der b k j^2=((B b)^2*(G b)^2) j j := by
    rw [←(mixtos b hr).1]; simp [Matrix.mul_apply,sq]
  have hv : 0≤v := hrow ▸ sum_nonneg (fun k _ => sq_nonneg _)
  have hδ : 0≤δ := by simpa only [pow_zero,mul_one] using (diagonal_resolvente b hr 2 0 j).1
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun k => b i k) (fun k => Der b k j)
  change (Q b i j)^2≤_ at hcs
  rw [hrow,hcol] at hcs
  have hh := hcs.trans (mul_le_mul_of_nonneg_left (diagonal_resolvente b hr 2 2 j).2 hv)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (gamma_pos b hr).le (Real.sqrt_nonneg _))).mp
  change |Q b i j|^2≤(Gamma b*Real.sqrt (v*δ))^2
  rw [sq_abs,mul_pow,Real.sq_sqrt (mul_nonneg hv hδ)]
  exact hh.trans_eq (by dsimp only [δ]; ring)

/-- La parte no diagonal del resolvente se controla por las dos diagonales
de B². El radio espectral sólo entra a través de Γ. -/
theorem entrada_der_menos_gram {n : ℕ} (b : Mat n) (hr : ‖b‖ < 1) (i j : Fin n) :
    |Der b i j-B b i j|≤Gamma b*(((B b)^2) i i+((B b)^2) j j)/2 := by
  let P := B b
  let H := (gram_semidefinida b).isHermitian
  let V := H.eigenvectorUnitary.val
  let w (k : Fin n) := H.eigenvalues k^2*(1-H.eigenvalues k)⁻¹
  have hw (k) : 0≤w k := mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sub_pos.mpr (eig_lt b hr k)).le)
  have he := congrArg (fun M : Mat n => P*M) (resolvente b hr).1
  change P*G b=P*(1+P*G b) at he
  rw [mul_add,mul_one,←Matrix.mul_assoc,←sq] at he
  have hx : Der b i j-B b i j=(P^2*G b) i j := by change (P*G b) i j-P i j=_; rw [he,add_apply,add_sub_cancel_left]
  have hentry (a c : Fin n) : (P^2*G b) a c=∑ k, V a k*V c k*w k := by
    simpa only [pow_one] using entrada_potencias_resolvente H (eig_lt b hr) 2 1 a c
  have hmajor (k : Fin n) : |V i k*V j k*w k|≤(V i k*V i k*w k+V j k*V j k*w k)/2 := by
    rw [abs_mul,abs_of_nonneg (hw k),abs_mul]
    have hh := mul_nonneg (sq_nonneg (|V i k|-|V j k|)) (hw k)
    simp only [sub_sq,sq_abs] at hh
    nlinarith only [hh]
  have hdiag (k : Fin n) : (P^2*G b) k k≤Gamma b*(P^2) k k := by
    simpa only [pow_one] using (diagonal_resolvente b hr 2 1 k).2
  rw [hx,hentry]
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun k _ => hmajor k)).trans _)
  rw [←sum_div,sum_add_distrib,←hentry,←hentry]
  dsimp only [P] at hdiag ⊢
  linarith only [hdiag i,hdiag j]

end Erdos725.Articulo2
