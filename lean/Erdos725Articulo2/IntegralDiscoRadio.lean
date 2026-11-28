import Erdos725Articulo2.MediaDiscoRadio
import Erdos725Articulo2.MasaVentanaFisica

open Finset Set Metric MeasureTheory Erdos725.Articulo1
namespace Erdos725.Articulo2

theorem masa_disco_radio {n : ℕ} (hn : 10≤n) :
    |mediaDiscoRadio n (fun _ => 1)-1| ≤ (10^10:ℝ)/(n:ℝ)^3 := by
  let a (i : ℕ) : ℝ := if i=0 then 1 else 0
  have hp (u : ℝ) : (∑ i∈range 6, a i*u^i)=1 := by simp [a]
  have h := media_taylor_seis hn (fun _ => 1) measurable_const a (by norm_num : (0:ℝ)≤1)
    (by norm_num : 0<(3/16:ℝ)) (fun i _ => by by_cases hi : i=0 <;> simp [a,hi])
    (fun u _ => by rw [hp]; simp only [sub_self,abs_zero,one_mul]; positivity)
  have hm : mediaGamma n (fun _ => 1)=1 := by
    simpa [Nat.factorial_ne_zero] using momento_gamma n 0 (Nat.zero_le _)
  simp [a,hm] at h
  exact h.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem integral_disco_radio (n : ℕ) (F : ℂ→ℂ) :
    mediaDiscoRadio n F = ∫ t in ventanaFisica n (3/16), (F (((n:ℝ)/t:ℝ):ℂ)).re*densidadGamma n t := by
  let S := {t : ℝ | |(n:ℝ)/t-1|≤3/16}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  let g (t : ℝ) := (F (((n:ℝ)/t:ℝ):ℂ)).re*densidadGamma n t
  have he : (fun t : ℝ => (if t∈S then (F (((n:ℝ)/t:ℝ):ℂ)).re else 0)*densidadGamma n t) =
      S.indicator g := by funext t; by_cases ht : t∈S <;> simp [ht,g]
  change ∫ t in Set.Ioi (0:ℝ), (if t∈S then _ else 0)*densidadGamma n t = _
  rw [he,integral_indicator hS,Measure.restrict_restrict hS]
  rw [Set.inter_comm]
  rfl

theorem integrable_disco_radio (n : ℕ) (F : ℂ→ℂ) {A : ℝ}
    (hd : ContinuousOn F (closedBall 1 (3/8)))
    (hb : ∀ z∈closedBall (1:ℂ) (3/8), ‖F z‖≤A) :
    IntegrableOn (fun t : ℝ => (F (((n:ℝ)/t:ℝ):ℂ)).re*densidadGamma n t)
      (ventanaFisica n (3/16)) := by
  let Z := ventanaFisica n (3/16)
  have hz := ventana_fisica_medible n (3/16)
  have hsub : Z⊆Ioi (0:ℝ) := fun t ht => ht.1
  have hmap : Set.MapsTo (fun t : ℝ => (((n:ℝ)/t:ℝ):ℂ)) Z (closedBall 1 (3/8)) := by
    intro t ht
    rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact ht.2.trans (by norm_num)
  have hcont : ContinuousOn (fun t : ℝ => (((n:ℝ)/t:ℝ):ℂ)) Z :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div continuousOn_id fun t ht => (hsub ht).ne')
  have hF := Complex.continuous_re.comp_continuousOn (hd.comp hcont hmap)
  have hDen : Continuous (densidadGamma n) := by unfold densidadGamma; fun_prop
  apply ((densidad_fisica_integrable n).mono_set hsub).const_mul A |>.mono' ((hF.mul hDen.continuousOn).aestronglyMeasurable hz)
  filter_upwards [ae_restrict_mem hz] with t ht
  have ht0 : 0<t := ht.1
  have hp : 0≤densidadGamma n t := by dsimp [densidadGamma]; positivity
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hb _ (hmap ht))) hp

end Erdos725.Articulo2
