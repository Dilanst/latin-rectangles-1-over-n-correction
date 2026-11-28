import Erdos725Articulo2.MomentosGammaSeis
import Erdos725Articulo1.MediaTaylorGamma

open Finset Set MeasureTheory Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Integra un Taylor de grado cinco en la ventana y lo compara con los
momentos completos. La cola del polinomio se absorbe con el sexto momento,
sin extender el peso exponencial fuera de la ventana. -/
theorem media_taylor_seis {K : ℕ} (hK : 10≤K) (f : ℝ→ℝ) (hf : Measurable f)
    (a : ℕ→ℝ) {A δ : ℝ} (hA : 0≤A) (hδ : 0<δ) (ha : ∀i<6, |a i|≤A)
    (hin : ∀u, |u|≤δ → |f u-∑ i ∈ range 6, a i*u^i|≤A*u^6) :
    |mediaGamma K (fun t => if |(K:ℝ)/t-1|≤δ then f ((K:ℝ)/t-1) else 0) -
       ∑ i ∈ range 6, a i * mediaGamma K (fun t => ((K:ℝ)/t-1)^i)| ≤
       3000*(A+6*A*(1+1/δ)^6)/(K:ℝ)^3 := by
  let u (t : ℝ) := (K:ℝ)/t-1
  let F (t : ℝ) := if |u t|≤δ then f (u t) else 0
  let P (t : ℝ) := ∑ i ∈ range 6, a i*u t^i
  let B := A+6*A*(1+1/δ)^6
  have hb : 0≤B := by dsimp [B]; positivity
  have hin' (t : ℝ) : |F t-P t|≤B*(u t)^6 := by
    by_cases hi : |u t|≤δ
    · simpa only [F,if_pos hi] using (hin (u t) hi).trans (mul_le_mul_of_nonneg_right
        (show A≤B by apply le_add_of_nonneg_right; positivity) (by positivity))
    · have hgr : δ≤|u t| := le_of_not_ge hi
      have h1 : 1≤1+|u t| := by linarith [abs_nonneg (u t)]
      have h2 : 1+|u t| ≤ (1+1/δ)*|u t| := by
        have hh := (one_le_div hδ).mpr hgr
        rw [add_mul,one_mul,show 1/δ*|u t|=|u t|/δ by ring]; linarith only [hh]
      simp only [F,if_neg hi,zero_sub,abs_neg]
      calc
        _ ≤ ∑ i ∈ range 6, |a i*u t^i| := abs_sum_le_sum_abs .. 
        _ ≤ ∑ _i ∈ range 6, A*((1+1/δ)*|u t|)^6 := sum_le_sum (fun i hi' => by
          have hlt := mem_range.mp hi'
          rw [abs_mul,abs_pow]
          apply mul_le_mul (ha i hlt) _ (by positivity) hA
          exact ((pow_le_pow_left₀ (abs_nonneg _) (by linarith : |u t|≤1+|u t|) i).trans
            (pow_le_pow_right₀ h1 (by omega : i≤6))).trans (pow_le_pow_left₀ (by positivity) h2 6))
        _ ≤ B*(u t)^6 := by
          simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,mul_pow,Even.pow_abs (show Even 6 by decide)]
          dsimp only [B]
          nlinarith only [mul_nonneg hA (pow_nonneg (sq_nonneg (u t)) 3)]
  have hmu : Measurable u := (measurable_const.div measurable_id).sub measurable_const
  have hF : Measurable F := Measurable.ite (measurableSet_le hmu.abs measurable_const) (hf.comp hmu) measurable_const
  have hP : Measurable P := Finset.measurable_sum _ (fun i _ => measurable_const.mul (hmu.pow_const i))
  have hd : Measurable (densidadGamma K) := by unfold densidadGamma; fun_prop
  let D (t : ℝ) := (F t-P t)*densidadGamma K t
  have hD : Measurable D := (hF.sub hP).mul hd
  have hDen (t : ℝ) (ht : 0<t) : 0≤densidadGamma K t := by dsimp [densidadGamma]; positivity
  have hpoint (t : ℝ) (ht : 0<t) : |D t| ≤ B*((u t)^6*densidadGamma K t) := by
    dsimp only [D]
    rw [abs_mul,abs_of_nonneg (hDen t ht),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hin' t) (hDen t ht)
  have hI : IntegrableOn (fun t => (u t)^6*densidadGamma K t) (Set.Ioi 0) :=
    integrable_gamma_centrada (show 6≤K by omega)
  have hiD : IntegrableOn D (Set.Ioi 0) := by
    apply (hI.const_mul B).mono' hD.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hpoint t ht
  have hiP : IntegrableGamma K P := by
    unfold IntegrableGamma P
    simp only [sum_mul,mul_assoc]
    exact integrable_finset_sum _ (fun i hi => (integrable_gamma_centrada (K:=K) (j:=i)
      (by have := mem_range.mp hi; omega)).const_mul _)
  have hiF : IntegrableGamma K F := by
    have heq : (fun t => F t*densidadGamma K t) = D+(fun t => P t*densidadGamma K t) := by
      ext t
      dsimp only [D,Pi.add_apply]; ring
    unfold IntegrableGamma; rw [heq]; exact hiD.add hiP
  have hpoly := mediaGamma_polinomio_centrado (K:=K) (range 6) a (fun i hi => by have := mem_range.mp hi; omega)
  change |mediaGamma K F - _| ≤ _
  rw [← hpoly]
  change |(∫ t in Set.Ioi 0, F t*densidadGamma K t)-(∫ t in Set.Ioi 0, P t*densidadGamma K t)|≤_
  rw [←integral_sub hiF hiP]
  have hfun : (fun t => F t*densidadGamma K t-P t*densidadGamma K t) = D := by ext t; dsimp [D]; ring
  rw [hfun]
  apply abs_integral_le_integral_abs.trans
  apply (setIntegral_mono_on hiD.abs (hI.const_mul B) measurableSet_Ioi hpoint).trans
  rw [integral_const_mul]
  have h6 := (le_add_of_nonneg_left (abs_nonneg _)).trans (cotas_gamma_cinco_seis hK)
  exact (mul_le_mul_of_nonneg_left h6 hb).trans_eq (by dsimp [B]; ring)

end Erdos725.Articulo2
