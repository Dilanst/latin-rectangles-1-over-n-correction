import Erdos725Articulo2.DatosCoefRadio
import Erdos725Articulo2.ColaGammaCubica

open Finset Set MeasureTheory Metric Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator
open private integrable_estatico from Erdos725Articulo1.CierreEstatica

namespace Erdos725.Articulo2

theorem media_fisica_radio {M : ℝ} (hM : 1≤M) :
    ∃ N : ℕ, ∃ C A : ℝ, 0≤C ∧ 0≤A ∧ ∀ n : ℕ, N≤n → ∀ D : Matrix (Fin n) (Fin n) ℝ,
    D∈doublyStochastic ℝ (Fin n) → (∀ i j, D i j≤M/n) →
    1/(n:ℝ)≤radioLineas D → radioLineas D≤1/4 →
    |fe D| ≤ A*radioLineas D ∧
    |mediaGamma n (integrandoEstatico D)-(1+fe D/n)|≤C*radioLineas D/(n:ℝ)^2 := by
  obtain ⟨N,W,hW,hrest⟩ := resto_interpolante_radio hM
  obtain ⟨N',V,hV,hcola⟩ := cola_gamma_cubica (M:=M) (by norm_num : 0<(3/4:ℝ)) (by norm_num)
  let P := cotaPrefactor M (3/4)
  let A := cotaHradio M
  let B := cotaG M
  let C := V+10^10+(P*W+10^14*A+(10^14+8)*B)
  have hM0 : 0≤M := by linarith
  have hP : 0≤P := (Real.exp_pos _).le
  have hA : 0≤A := by dsimp [A,cotaHradio]; positivity
  have hB : 0≤B := mul_nonneg hP (by positivity)
  refine ⟨max 10 (max N N'),C,41*M^2+8*A,by dsimp [C]; positivity,by positivity,?_⟩
  intro n hn D hD hm hlo hρ
  have hn10 : 10≤n := by omega
  have hn0 : 0<n := by omega
  let ρ := radioLineas D
  have hr0 : 0≤ρ := (one_div_nonneg.mpr (Nat.cast_nonneg _)).trans hlo
  have hgap : ‖D-U n‖≤1-3/4 := (norma_radio hn0 D).trans (hρ.trans_eq (by norm_num))
  obtain ⟨σ,U',V',hUV,hU,hV',hs,htr⟩ := factorizacion_espectral_polar (D-U n)
  have hdet := raizEspectral_cuadrado (D-U n) U' V' σ hUV hU hV'
  have hs4 i : 0≤σ i ∧ σ i≤1/4 := ⟨(hs i).1,(hs i).2.trans ((norma_radio hn0 D).trans hρ)⟩
  obtain ⟨hdF,hdG,hbF,hbG,hF0,heT,hfacts⟩ := datos_coef_radio hM hn0 D hD hm hρ σ hs4
    (htr.le.trans (traza_radio hn0 hD hM hm)) hdet
  let H := prefactorVentana σ
  let f := coefFisico D
  let F (z : ℂ) := H z-1
  let G (z : ℂ) := H z*f z
  change fe D=(G 1).re+(coefEnUno F 2).re at heT
  have h1 : H 1=1 := sub_eq_zero.mp hF0
  have hb2 := (resto_ventana_cauchy F (by norm_num : 0<(3/8:ℝ)) (mul_nonneg hA hr0) hdF
    (fun z hz => hbF z (sphere_subset_closedBall hz))).1 2
  constructor
  · rw [heT,show G 1=f 1 by simp [G,h1]]
    apply (abs_add_le ..).trans ((add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)).trans _)
    apply (add_le_add (coeficiente_disco_radio hn0 hD hM hm hρ (by norm_num : ‖(1:ℂ)‖≤3/2)) hb2).trans
    change 41*M^2*ρ+A*ρ/(3/8)^2≤(41*M^2+8*A)*ρ
    norm_num; nlinarith only [mul_nonneg hA hr0]
  · have hmed := combinacion_disco_radio hn10 F G (mul_nonneg hA hr0) (mul_nonneg hB hr0)
        (mul_nonneg (mul_nonneg hP hW) hr0) hdF hdG hbF hbG hF0 (integrandoEstatico D) (integrable_estatico D)
        (fun t ht => by
          let s : ℝ := (n:ℝ)/t
          have hi : |s-1|≤3/16 := ht.2
          have hF' : (f s).im=0 := by rw [show f s=_ from coefFisico_real D s]; exact Complex.ofReal_im _
          change |Real.sqrt _*polinomioMenores _ s-(1+(H s-1).re+(H s*f s).re/n)|≤_
          rw [(hfacts s hi).2,Complex.sub_re,Complex.one_re,Complex.mul_re,hF',mul_zero,sub_zero]
          let w := (interpolantePolar (D-U n) σ s).re
          change |(H s).re*w-(1+((H s).re-1)+(H s).re*(f s).re/n)|≤_
          rw [show (H s).re*w-(1+((H s).re-1)+(H s).re*(f s).re/n)=
              (H s).re*(w-(1+(f s).re/n)) by ring,abs_mul]
          exact (mul_le_mul (hfacts s hi).1 (hrest n (by omega) D hD hm hlo hρ σ hs4 hdet s hi)
            (abs_nonneg _) hP).trans_eq (by dsimp [ρ,P]; ring))
    rw [←heT] at hmed
    have hc := hcola n (by omega) D hD hm hgap
    let I := ∫ t in ventanaFisica n (3/16), integrandoEstatico D t*densidadGamma n t
    have hdel : (3/4:ℝ)/4=3/16 := by norm_num
    rw [hdel] at hc
    change |mediaGamma n (integrandoEstatico D)-I|≤_ at hc
    have hscale (x : ℝ) (h : 0≤x) : x/(n:ℝ)^3≤x*ρ/(n:ℝ)^2 := by
      rw [show x/(n:ℝ)^3=x*(1/n)/(n:ℝ)^2 by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo h) (sq_nonneg _)
    apply (abs_sub_le _ I _).trans ((add_le_add (hc.trans (hscale V hV)) hmed).trans _)
    exact (add_le_add le_rfl (add_le_add (hscale _ (by norm_num)) le_rfl)).trans_eq (by dsimp [C,ρ]; ring)

end Erdos725.Articulo2
