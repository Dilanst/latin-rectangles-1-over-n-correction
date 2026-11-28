import Erdos725Articulo2.IntegralDiscoRadio
import Erdos725Articulo1.CierreEstatica

open Set Metric MeasureTheory Erdos725.Articulo1
namespace Erdos725.Articulo2

theorem combinacion_disco_radio {n : ℕ} (hn : 10≤n) (F G : ℂ→ℂ) {A B X : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hX : 0≤X)
    (dF : DifferentiableOn ℂ F (closedBall 1 (3/8))) (dG : DifferentiableOn ℂ G (closedBall 1 (3/8)))
    (bF : ∀ z∈closedBall (1:ℂ) (3/8), ‖F z‖≤A) (bG : ∀ z∈closedBall (1:ℂ) (3/8), ‖G z‖≤B)
    (f0 : F 1=0) (T : ℝ→ℝ) (hT : IntegrableGamma n T)
    (ht : ∀ t∈ventanaFisica n (3/16), let z : ℂ := (((n:ℝ)/t:ℝ):ℂ)
      |T t-(1+(F z).re+(G z).re/n)| ≤ X/(n:ℝ)^2) :
    |(∫ t in ventanaFisica n (3/16), T t*densidadGamma n t)-
      (1+((G 1).re+(coefEnUno F 2).re)/n)| ≤
      (10^10:ℝ)/(n:ℝ)^3 + (X+10^14*A+(10^14+8)*B)/(n:ℝ)^2 := by
  let Z := ventanaFisica n (3/16)
  let d := densidadGamma n
  let z (t : ℝ) : ℂ := (((n:ℝ)/t:ℝ):ℂ)
  let f (t : ℝ) := (F (z t)).re*d t
  let g (t : ℝ) := (G (z t)).re*d t
  let t0 := ∫ t in Z, T t*d t
  let m0 := mediaDiscoRadio n (fun _ => 1)
  let mF := mediaDiscoRadio n F
  let mG := mediaDiscoRadio n G
  have hz := ventana_fisica_medible n (3/16)
  have hsub : Z ⊆ Ioi (0:ℝ) := fun _ ht => ht.1
  have hI := (densidad_fisica_integrable n).mono_set hsub
  have hf : IntegrableOn f Z := integrable_disco_radio n F dF.continuousOn bF
  have hg : IntegrableOn g Z := integrable_disco_radio n G dG.continuousOn bG
  have hN : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  have hm0 : m0=∫ t in Z,d t := by simpa only [m0,Complex.one_re,one_mul] using integral_disco_radio n (fun _ => 1)
  have hmf : mF=∫ t in Z,f t := integral_disco_radio n F
  have hmg : mG=∫ t in Z,g t := integral_disco_radio n G
  have hmass : (∫ t in Z,d t)≤1 := by
    have he : (∫ t in Ioi (0:ℝ), d t)=1 := by
      simpa [d,densidadGamma,mediaGamma,Nat.factorial_ne_zero] using momento_gamma n 0 (Nat.zero_le _)
    rw [←he]
    apply setIntegral_mono_set (densidad_fisica_integrable n) _ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0<t at ht; dsimp [d,densidadGamma]; positivity
  have hx : |t0-(m0+mF+(n:ℝ)⁻¹*mG)| ≤ X/(n:ℝ)^2 := by
    rw [hm0,hmf,hmg,←integral_const_mul,←integral_add hI hf]
    change |t0-((∫ t in Z,(d+f) t)+(∫ t in Z,(n:ℝ)⁻¹*g t))| ≤ _
    rw [←integral_add (hI.add hf) (hg.const_mul ((n:ℝ)⁻¹))]
    have hT' : IntegrableOn (fun t => T t*d t) Z := hT.mono_set hsub
    have hS' : IntegrableOn (fun t => (d+f) t+(n:ℝ)⁻¹*g t) Z := (hI.add hf).add (hg.const_mul _)
    change |(∫ t in Z, T t*d t)-(∫ t in Z,(d+f) t+(n:ℝ)⁻¹*g t)|≤_
    rw [←integral_sub hT' hS']
    apply abs_integral_le_integral_abs.trans
    apply (setIntegral_mono_on (((hT.mono_set hsub).sub ((hI.add hf).add (hg.const_mul _))).abs)
      (hI.const_mul (X/(n:ℝ)^2)) hz _).trans
    · rw [integral_const_mul]
      exact mul_le_of_le_one_right (by positivity) hmass
    · intro t htZ
      have ht0' : 0<t := htZ.1
      have hd : 0≤d t := by dsimp [d,densidadGamma]; positivity
      change |T t*d t-(d t+f t+(n:ℝ)⁻¹*g t)| ≤ _
      rw [show T t*d t-(d t+f t+(n:ℝ)⁻¹*g t)=(T t-(1+(F (z t)).re+(G (z t)).re/n))*d t by dsimp [f,g]; ring,
        abs_mul,abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (ht t htZ) hd
  have h0 := masa_disco_radio hn
  let a := (coefEnUno F 2).re
  let b := (coefEnUno G 2).re
  have hF := media_disco_radio hn F hA dF (fun z hz => bF z (sphere_subset_closedBall hz))
  rw [f0,Complex.zero_re,sub_zero] at hF
  have hG := media_disco_radio hn G hB dG (fun z hz => bG z (sphere_subset_closedBall hz))
  have hb : |b| ≤ 8*B := by
    apply (Complex.abs_re_le_norm _).trans (((resto_ventana_cauchy G (by norm_num : 0<(3/8:ℝ)) hB dG
      (fun z hz => bG z (sphere_subset_closedBall hz))).1 2).trans _)
    norm_num; linarith
  have hG' : |mG-(G 1).re|≤(10^14+8)*B/(n:ℝ) := by
    rw [show mG-(G 1).re=(mG-(G 1).re-b/n)+b/n by ring]
    apply (abs_add_le ..).trans
    rw [abs_div,abs_of_pos hn0]
    exact (add_le_add (hG.trans (div_le_div_of_nonneg_left (by positivity) hn0 (by nlinarith [sq_nonneg ((n:ℝ)-1)])))
      (div_le_div_of_nonneg_right hb hn0.le)).trans_eq (by ring)
  change |t0-(1+((G 1).re+a)/n)| ≤ _
  rw [show t0-(1+((G 1).re+a)/n)=(t0-(m0+mF+(n:ℝ)⁻¹*mG))+(m0-1)+(mF-a/n)+(mG-(G 1).re)/n by ring]
  apply ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)) le_rfl)).trans
  rw [abs_div,abs_of_pos hn0]
  exact (add_le_add (add_le_add (add_le_add hx h0) hF)
    (div_le_div_of_nonneg_right hG' hn0.le)).trans_eq (by ring)

end Erdos725.Articulo2
