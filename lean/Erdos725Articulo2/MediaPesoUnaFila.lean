import Erdos725Articulo2.PesoTruncadoArbol

open MeasureTheory Set Erdos725.Articulo1
namespace Erdos725.Articulo2

private theorem gamma_integrable_acotadaE {n : ℕ} (f : ℝ→ℝ) (hf : Measurable f) (A : ℝ)
    (h : ∀t, 0<t → |f t|≤A) : IntegrableGamma n f := by
  have hm : Measurable (fun t => f t*densidadGamma n t) := by unfold densidadGamma; fun_prop
  apply ((densidad_fisica_integrable n).const_mul A).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0<t at ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤densidadGamma n t by unfold densidadGamma; positivity)]
  exact mul_le_mul_of_nonneg_right (h _ ht) (by unfold densidadGamma; positivity)

theorem media_peso_una_filaE {a n : ℕ} (ha : 2≤a) (hn : 128*a≤n) :
    let w (t : ℝ) := pesoTruncadoE a n ((n:ℝ)/t)
    Real.exp (-(8*(a:ℝ)))/2 ≤ mediaGamma n w ∧
    |mediaGamma n (fun t => w t*((n:ℝ)/t)^4)-mediaGamma n w|≤
      (2*(100+24*(a:ℝ)))/(n:ℝ) := by
  let N := (n:ℝ)
  let s (t : ℝ) := N/t
  let u (t : ℝ) := s t-1
  let w (t : ℝ) := pesoTruncadoE a n (s t)
  let d := densidadGamma n
  let Z := Ioi (0:ℝ)
  let E := Real.exp (-(8*(a:ℝ)))
  let C := 100+24*(a:ℝ)
  have hE : 0<E := Real.exp_pos _
  have hC : 0≤C := by dsimp [C]; positivity
  have hN : 256≤N := by dsimp [N]; exact_mod_cast (show 256≤n by omega)
  have hN0 : 0<N := by linarith
  have hs t (ht : 0<t) : 0≤s t := div_nonneg hN0.le ht.le
  have hden t (ht : 0<t) : 0≤d t := by unfold d densidadGamma; positivity
  have hsm : Measurable s := by dsimp [s]; fun_prop
  have hwm : Measurable w := (medible_peso_truncadoE ha hn).comp hsm
  have hw t := peso_truncado_intervalo ha hn (s t)
  have hwi : IntegrableGamma n w := gamma_integrable_acotadaE w hwm 1 (fun t _ => by
    rw [abs_of_nonneg (hw t).1]; exact (hw t).2)
  have hw4i : IntegrableGamma n (fun t => w t*(s t)^4) := by
    apply gamma_integrable_acotadaE _ (hwm.mul (hsm.pow_const _)) (8^4)
    intro t ht
    by_cases h : s t≤8
    · rw [abs_of_nonneg (mul_nonneg (hw t).1 (pow_nonneg (hs t ht) 4))]
      exact (mul_le_of_le_one_left (by positivity) (hw t).2).trans (pow_le_pow_left₀ (hs t ht) h 4)
    · simp [w,pesoTruncadoE,h]
  have hI := densidad_fisica_integrable n
  have hI1 : IntegrableOn (fun t => u t*d t) Z := by
    simpa only [pow_one] using integrable_gamma_centrada (K:=n) (j:=1) (by omega)
  have hI2 : IntegrableOn (fun t => (u t)^2*d t) Z := integrable_gamma_centrada (K:=n) (j:=2) (by omega)
  have hm0 : (∫ t in Z, d t)=1 := by
    simpa [Z,d,densidadGamma,mediaGamma,Nat.factorial_ne_zero] using momento_gamma n 0 (Nat.zero_le _)
  obtain ⟨hm1,hm2,_,_⟩ := momentos_gamma_centrados n (by omega)
  change (∫ t in Z,u t*d t)=0 at hm1
  change (∫ t in Z,(u t)^2*d t)=1/(N-1) at hm2
  have hQ t (ht : 0<t) := cota_peso_truncadoE ha hn (hs t ht)
  have hl := setIntegral_mono_on (hI.const_mul E) (hwi.add (hI2.const_mul (9*E))) measurableSet_Ioi
    (fun t ht => show E*d t ≤ w t*d t+9*E*((u t)^2*d t) by
      have h := mul_le_mul_of_nonneg_right (hQ t ht).1 (hden t ht)
      change (E*d t)≤(w t+9*E*(u t)^2)*d t at h
      linarith only [h])
  change (∫ t in Z,E*d t)≤∫ t in Z,w t*d t+9*E*((u t)^2*d t) at hl
  rw [integral_const_mul,integral_add hwi (hI2.const_mul _),integral_const_mul,hm0,hm2] at hl
  have hcoef : 9*E*(1/(N-1))≤E/2 := by
    rw [show 9*E*(1/(N-1))=(9*E)/(N-1) by ring]
    exact (div_le_iff₀ (by linarith)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hN hE.le,hE.le])
  constructor
  · change E/2≤∫ t in Z,w t*d t
    linarith
  · let v := 4*pesoTruncadoE a n 1
    let g (t : ℝ) := w t*(s t)^4*d t-w t*d t-v*(u t*d t)
    have hi : IntegrableOn g Z := (hw4i.sub hwi).sub (hI1.const_mul v)
    have hG : (∫ t in Z,g t)=mediaGamma n (fun t => w t*(s t)^4)-mediaGamma n w := by
      unfold g
      have hi0 : IntegrableOn (fun t => w t*(s t)^4*d t-w t*d t) Z := hw4i.sub hwi
      rw [integral_sub hi0 (hI1.const_mul v),integral_const_mul,hm1,mul_zero,sub_zero]
      exact integral_sub hw4i hwi
    change |mediaGamma n (fun t => w t*(s t)^4)-mediaGamma n w|≤2*C/N
    rw [←hG]
    apply abs_integral_le_integral_abs.trans
    apply (setIntegral_mono_on hi.abs (hI2.const_mul C) measurableSet_Ioi _).trans
    · rw [integral_const_mul,hm2]
      rw [show C*(1/(N-1))=C/(N-1) by ring]
      exact (div_le_div_iff₀ (by linarith) hN0).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hN hC,hC])
    · intro t ht
      change |g t|≤C*((u t)^2*d t)
      have h := mul_le_mul_of_nonneg_right (hQ t ht).2 (hden t ht)
      change |w t*((s t)^4-1)-v*u t| * d t ≤ _ at h
      have he : g t=(w t*((s t)^4-1)-v*u t)*d t := by dsimp [g]; ring
      rw [he,abs_mul,abs_of_nonneg (hden t ht)]
      exact h.trans_eq (by dsimp [C,u,s,N]; ring)

end Erdos725.Articulo2
