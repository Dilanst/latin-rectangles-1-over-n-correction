import Erdos725Articulo2.GammaBaseNoPerturbada
import Erdos725Articulo2.LogPrefactorRadio

open Finset Set Metric MeasureTheory Erdos725.Articulo1

namespace Erdos725.Articulo2

noncomputable def mediaDiscoRadio (n : ℕ) (F : ℂ→ℂ) : ℝ :=
  mediaGamma n (fun t => if |(n:ℝ)/t-1|≤3/16 then (F (((n:ℝ)/t:ℝ):ℂ)).re else 0)

/-- Cauchy en el disco fijo y los seis momentos de la medida gamma.
El factor A controla también el resto a orden dos. -/
theorem media_disco_radio {n : ℕ} (hn : 10≤n) (F : ℂ→ℂ) {A : ℝ} (hA : 0≤A)
    (hd : DifferentiableOn ℂ F (closedBall 1 (3/8))) (hb : ∀ z∈sphere (1:ℂ) (3/8), ‖F z‖≤A) :
    |mediaDiscoRadio n F-(F 1).re-(coefEnUno F 2).re/n| ≤ (10^14:ℝ)*A/(n:ℝ)^2 := by
  let clip (u : ℝ) := max (-(3/16:ℝ)) (min (3/16:ℝ) u)
  let g (u : ℝ) : ℂ := ((1+clip u:ℝ):ℂ)
  let a (i : ℕ) := if i<6 then (coefEnUno F i).re else 0
  have hc1 : Continuous clip := by dsimp [clip]; fun_prop
  have hc2 : Continuous g := Complex.continuous_ofReal.comp (continuous_const.add hc1)
  have hgr (u) : g u∈closedBall (1:ℂ) (3/8) := by
    rw [mem_closedBall,dist_eq_norm]
    change ‖((1+clip u:ℝ):ℂ)-1‖ ≤ _
    push_cast; rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · exact (by norm_num : -(3/8:ℝ)≤ -(3/16:ℝ)).trans (le_max_left _ _)
    · exact (max_le (by norm_num) (min_le_left _ _)).trans (by norm_num : (3/16:ℝ)≤3/8)
  have hmeas : Measurable (fun u : ℝ => (F (g u)).re) :=
    (Complex.continuous_re.comp (hd.continuousOn.comp_continuous hc2 hgr)).measurable
  have hclip {u : ℝ} (h : |u|≤3/16) : clip u=u :=
    (congrArg (max (-(3/16:ℝ))) (min_eq_right (abs_le.mp h).2)).trans (max_eq_right (abs_le.mp h).1)
  have hcauchy := (resto_ventana_cauchy F (by norm_num : 0<(3/8:ℝ)) hA hd hb).1
  have ha (i : ℕ) : |a i|≤1000*A := by
    dsimp only [a]; split
    · rename_i hi
      apply (Complex.abs_re_le_norm _).trans ((hcauchy i).trans _)
      interval_cases i <;> norm_num <;> linarith
    · simpa only [abs_zero] using (show 0≤1000*A by positivity)
  have hT := media_taylor_seis hn (fun u => (F (g u)).re) hmeas a (show 0≤1000*A by positivity)
    (by norm_num : 0<(3/16:ℝ)) (fun i _ => ha i) (fun u hu => by
      have ht := resto_ventana_real F (by norm_num : 0<(3/8:ℝ)) hA hd hb (1+u) 6 (by
        rw [add_sub_cancel_left]; linarith)
      dsimp only [g]; rw [hclip hu]
      simp only [add_sub_cancel_left,Even.pow_abs (show Even 6 by decide)] at ht
      have hp : (∑ i∈range 6, a i*u^i)=∑ i∈range 6, (coefEnUno F i).re*u^i :=
        sum_congr rfl fun i hi => by simp [a,mem_range.mp hi]
      rw [hp]
      exact ht.trans (mul_le_mul_of_nonneg_right (by norm_num; linarith) (by positivity)))
  have hEq : (fun t : ℝ => if |(n:ℝ)/t-1|≤3/16 then (F (g ((n:ℝ)/t-1))).re else 0) =
      (fun t : ℝ => if |(n:ℝ)/t-1|≤3/16 then (F (((n:ℝ)/t:ℝ):ℂ)).re else 0) := by
    funext t; split
    · rename_i h; dsimp [g]; rw [hclip h]; ring_nf
    · rfl
  rw [hEq] at hT
  have hP := media_polinomio_gamma_cinco hn a ha
  let b := a 2+4*a 3+3*a 4
  have hB : |b|≤8000*A := by
    apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
    rw [abs_mul,abs_mul]; norm_num
    linarith only [ha 2,ha 3,ha 4]
  let Y := mediaDiscoRadio n F
  let S := ∑ i∈range 6, a i*mediaGamma n (fun t => ((n:ℝ)/t-1)^i)
  change |Y-S| ≤ _ at hT
  change |S-a 0-a 2/n-b/(n:ℝ)^2| ≤ _ at hP
  have h0 : a 0=(F 1).re := by simp [a,coefEnUno]
  have h2 : a 2=(coefEnUno F 2).re := by simp [a]
  rw [← h0,← h2]
  change |Y-a 0-a 2/n| ≤ _
  rw [show Y-a 0-a 2/n=(Y-S)+(S-a 0-a 2/n-b/(n:ℝ)^2)+b/(n:ℝ)^2 by ring]
  apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
  rw [abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  have hN : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hpow : (n:ℝ)^2≤(n:ℝ)^3 := by simpa only [pow_succ] using le_mul_of_one_le_right (sq_nonneg (n:ℝ)) hN
  have hden : 0<(n:ℝ)^2 := by positivity [lt_of_lt_of_le zero_lt_one hN]
  apply (add_le_add (add_le_add (hT.trans (div_le_div_of_nonneg_left (by positivity) hden hpow))
    (hP.trans (div_le_div_of_nonneg_left (by positivity) hden hpow)))
    (div_le_div_of_nonneg_right hB hden.le)).trans
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ hden.le
  norm_num; linarith

end Erdos725.Articulo2
