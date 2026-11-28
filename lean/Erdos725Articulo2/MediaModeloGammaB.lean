import Erdos725Articulo2.ComparacionModeloGammaB

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.CoefResidual Erdos725.Articulo1.VarianzaFila
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

private theorem error_diagramas_no_negativo {n : ℕ} (b : Mat n) : 0≤errorDiagramasDos b := by
  obtain ⟨σ,X,Y,hXY,hX,hY,hσ,_⟩ := factorizacion_espectral_polar b
  have ht (k : ℕ) : 0≤((bᵀ*b)^k).trace := by
    rw [traza_potencias_factores _ X Y σ hXY hX hY]
    exact sum_nonneg (fun i _ => pow_nonneg (hσ i).1 _)
  have h3 : 0≤((B b)^3).trace := ht 3
  have h2 : 0≤Eps b := ht 2
  have ho (a : Mat n) : 0≤cubosFueraDiagonal a :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split_ifs <;> positivity))
  dsimp only [errorDiagramasDos]
  exact add_nonneg (add_nonneg (add_nonneg (div_nonneg h3 (Nat.cast_nonneg _)) (div_nonneg h2 (sq_nonneg _))) (ho _)) (ho _)

theorem triangular_media_buena_B {m n : ℕ} {c : ℝ} (f g h : (Fin m→Equiv.Perm (Fin n))→ℝ) :
    mediaLat m n (fun R => if EsBueno c R then |f R-h R| else 0) ≤
    mediaLat m n (fun R => if EsBueno c R then |f R-g R| else 0)+
      mediaLat m n (fun R => if EsBueno c R then |g R-h R| else 0) := by
  simp only [media_subtipo]
  change mediaRect (fun R : Rect m n => if EsBueno c R.val then |f R.val-h R.val| else 0)≤ mediaRect (fun R : Rect m n => if EsBueno c R.val then |f R.val-g R.val| else 0)+mediaRect (fun R : Rect m n => if EsBueno c R.val then |g R.val-h R.val| else 0)
  rw [←mediaRect_sumaF2]
  apply mediaRect_monoF2
  intro R
  split_ifs
  · exact abs_sub_le .. 
  · simp

/-- El funcional estático físico se sustituye en media absoluta por la integral del modelo gamma.
La entrada pendiente en este paso sólo concierne a la clase de tres lazos. -/
theorem media_modelo_gamma_B (hTres : TresLazosVentanaB polTresLazos) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n m : ℕ, N≤n → 1 ≤ m → (m:ℝ)≤c*n →
      mediaLat m n (fun R => if EsBueno c R then |calE (Normalizada R)-logModeloGammaB R| else 0)≤C/(n:ℝ)^((5:ℝ)/2) := by
  obtain ⟨N₁,K,hK,hCal⟩ := media_estatica_gamma_F2 hc0 hc
  obtain ⟨N₂,A₂,C₂,hA₂,hC₂,hDos⟩ := media_dos_lazos_fisicos hc0 hc
  obtain ⟨N₃,A₃,C₃,hA₃,hC₃,hTres⟩ := mayorante_tres_lazos_B hTres variacion_pol_tres_lazos_B hc0 hc
  obtain ⟨N,L,hL,hComp⟩ := comparacion_modelo_gamma_B hc0 hc
  refine ⟨max 1 (max N₁ (max N₂ (max N₃ N))),K+L*(C₂+C₃+2*A₃),by positivity,?_⟩
  intro n m hn hm hmc
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (show c*(n:ℝ)<n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  obtain ⟨hdos,hD⟩ := hDos n m (by omega) hm hmc
  obtain ⟨d,hd0,hD',htres⟩ := hTres n m (by omega) hm hmc
  let d₂ (R : Rect m n) := A₂*errorDiagramasDos (Centrada R.val)
  have hd₂ (R : Rect m n) : 0≤d₂ R := mul_nonneg hA₂ (error_diagramas_no_negativo _)
  let v := 2*(A₃/(n:ℝ)^2)/Real.sqrt n
  have hv : 0≤v := by dsimp [v]; positivity
  have hp (R : Rect m n) : (if EsBueno c R.val then |aproximacionFisicaGamma R.val-logModeloGammaB R.val| else 0) ≤
      L*(d₂ R+d R+v) := by
    by_cases hgood : EsBueno c R.val
    · rw [if_pos hgood]
      have hR := (mem_filter.mp R.property).2
      exact hComp n m (by omega) hmc R.val hR hgood (d₂ R) (d R) (A₃/(n:ℝ)^2) (hd₂ R) (hd0 R)
        (by positivity) (hdos _ hR hgood) (htres R hgood)
    · rw [if_neg hgood]
      exact mul_nonneg hL (add_nonneg (add_nonneg (hd₂ _) (hd0 _)) hv)
  have hh := mediaRect_monoF2 hp
  rw [mediaRect_escalarF2,mediaRect_sumaF2,mediaRect_sumaF2,mediaRect_constF2 hmn.le] at hh
  rw [media_subtipo] at hD
  let w := (n:ℝ)^((5:ℝ)/2)
  have heq : v=2*A₃/w := by
    dsimp only [v,w]
    rw [show (5:ℝ)/2=(2:ℝ)+1/2 by norm_num,Real.rpow_add hn0,←Real.sqrt_eq_rpow,Real.rpow_two]
    ring
  have hmid : mediaLat m n (fun R => if EsBueno c R then |aproximacionFisicaGamma R-logModeloGammaB R| else 0) ≤ L*(C₂+C₃+2*A₃)/w := by
    rw [media_subtipo]; rw [heq] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add hD hD') le_rfl) hL).trans_eq (by dsimp [w]; ring))
  exact (triangular_media_buena_B (fun R => calE (Normalizada R)) aproximacionFisicaGamma logModeloGammaB).trans
    ((add_le_add (hCal n m (by omega) hm hmc) hmid).trans_eq (by dsimp [w]; ring))

end Erdos725.Articulo2

