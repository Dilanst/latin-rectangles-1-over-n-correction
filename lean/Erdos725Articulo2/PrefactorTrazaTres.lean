import Erdos725Articulo2.GammaSinRestoInterior

open Finset Set Erdos725.Articulo1

namespace Erdos725.Articulo2

private noncomputable def restoEspectral (x : ℝ) := Real.log (1-x)+x+x^2/2

private theorem segmento_espectral {γ z s : ℝ} (hγ : 0<γ) (hγ' : γ≤1)
    (hz : 0≤z) (hz' : z≤1-γ) (hs : |s-1|≤γ/4) :
    let q := min (2*z^2) (1-γ/2)
    z^2 ∈ Set.Icc 0 q ∧ s^2*z^2 ∈ Set.Icc 0 q := by
  have hh := abs_le.mp hs
  have hsp : 0<s := by linarith
  have hsup : s≤5/4 := by linarith
  have hz1 : z≤1 := by linarith
  have hp : s*z≤1-γ/2 := (mul_le_mul (show s≤1+γ/4 by linarith) hz' hz (by linarith)).trans
    (by nlinarith [sq_nonneg γ])
  have hp0 := mul_nonneg hsp.le hz
  have hp1 : s*z≤1 := by linarith
  have hsq : s^2≤2 := by
    have h := pow_le_pow_left₀ hsp.le hsup 2
    nlinarith
  constructor
  · exact ⟨sq_nonneg _,le_min (by nlinarith [sq_nonneg z]) (by nlinarith [mul_nonneg hz (sub_nonneg.mpr hz1)])⟩
  · refine ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _),le_min (by gcongr) ?_⟩
    rw [←mul_pow]
    nlinarith only [hp,mul_nonneg hp0 (sub_nonneg.mpr hp1)]

private theorem variacion_resto_espectral {γ z s : ℝ} (hγ : 0<γ) (hγ' : γ≤1)
    (hz : 0≤z) (hz' : z≤1-γ) (hs : |s-1|≤γ/4) :
    |restoEspectral (z^2)-restoEspectral (s^2*z^2)| ≤ 24/γ * |s-1| * z^6 := by
  let q := min (2*z^2) (1-γ/2)
  have hseg := segmento_espectral hγ hγ' hz hz' hs
  have hd (x : ℝ) (hx : x∈Set.Icc 0 q) : HasDerivAt restoEspectral (-(x^2)/(1-x)) x := by
    have hcut := hx.2.trans (min_le_right (2*z^2) (1-γ/2))
    have h1 : 0<1-x := by linarith
    convert (((((hasDerivAt_id x).const_sub 1).log h1.ne').add (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const 2)) using 1
    dsimp only [id_eq]; field_simp; ring
  have hb (x : ℝ) (hx : x∈Set.Icc 0 q) : ‖-(x^2)/(1-x)‖≤8*z^4/γ := by
    have hcut := hx.2.trans (min_le_right (2*z^2) (1-γ/2))
    have hmax := hx.2.trans (min_le_left (2*z^2) (1-γ/2))
    have h1 : 0<1-x := by linarith
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos h1]
    calc
      _ ≤ (2*z^2)^2/(γ/2) := div_le_div₀ (by positivity) (pow_le_pow_left₀ hx.1 hmax 2)
        (by positivity) (by linarith)
      _ = _ := by ring
  have hh := (convex_Icc (0:ℝ) q).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) hb hseg.2 hseg.1
  have he : |z^2-s^2*z^2| = |s-1| * (s+1)*z^2 := by
    rw [show z^2-s^2*z^2= -((s-1)*(s+1)*z^2) by ring,abs_neg,abs_mul,abs_mul,
      abs_of_nonneg (sq_nonneg z),abs_of_nonneg (by have := abs_le.mp hs; linarith : 0≤s+1)]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,he] at hh
  apply hh.trans
  have h3 : s+1≤3 := by have := abs_le.mp hs; linarith
  calc
    _ ≤ (8*z^4/γ)*(|s-1| * 3*z^2) := by gcongr
    _ = _ := by ring

/-- El resto de la normalización espectral tiene una cota con la traza cúbica,
uniforme en s. Los cuadrados de los valores singulares son los autovalores de B. -/
theorem prefactor_hasta_traza_dos {K : ℕ} {γ s : ℝ} (hγ : 0<γ) (hg : γ≤1)
    (σ : Fin K→ℝ) (hσ : ∀i, 0≤σ i ∧ σ i≤1-γ) (hs : |s-1|≤γ/4) :
    0<(prefactorVentana σ s).re ∧
    |Real.log (prefactorVentana σ s).re -
      ((s^2-1)/2)*(∑ i, (σ i)^2) - ((s^4-1)/4)*(∑ i, (σ i)^4)| ≤
      (12/γ) * |s-1| * (∑ i, (σ i)^6) := by
  have hx1 (i) : (σ i)^2<1 :=
    ((segmento_espectral hγ hg (hσ i).1 (hσ i).2 hs).1.2.trans (min_le_right _ _)).trans_lt (by linarith)
  have hxs (i) : s^2*(σ i)^2<1 :=
    ((segmento_espectral hγ hg (hσ i).1 (hσ i).2 hs).2.2.trans (min_le_right _ _)).trans_lt (by linarith)
  let p (t : ℝ) := ∏ i, Real.sqrt (1-t^2*(σ i)^2)
  have hpos (t : ℝ) (hh : ∀i, t^2*(σ i)^2<1) (i) : 0<Real.sqrt (1-t^2*(σ i)^2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (hh i))
  have hh1 (i) : (1:ℝ)^2*(σ i)^2<1 := by simpa using hx1 i
  have hp1 : 0<p 1 := prod_pos fun i _ => hpos 1 hh1 i
  have hps : 0<p s := prod_pos fun i _ => hpos s hxs i
  have hF : (prefactorVentana σ s).re=p 1/p s := by
    unfold prefactorVentana
    rw [show (1:ℂ)=((1:ℝ):ℂ) by simp,raiz_real_producto σ 1 hh1,raiz_real_producto σ s hxs,←Complex.ofReal_div,Complex.ofReal_re]
  rw [hF]
  refine ⟨div_pos hp1 hps,?_⟩
  have hlog (t : ℝ) (hh : ∀i, t^2*(σ i)^2<1) :
      Real.log (p t) = ∑ i, Real.log (1-t^2*(σ i)^2)/2 := by
    dsimp only [p]
    rw [Real.log_prod (fun i _ => (hpos t hh i).ne')]
    exact sum_congr rfl (fun i _ => Real.log_sqrt (sub_nonneg.mpr (hh i).le))
  rw [Real.log_div hp1.ne' hps.ne',hlog 1 hh1,hlog s hxs]
  simp only [one_pow,one_mul]
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
  have he (i : Fin K) : Real.log (1-(σ i)^2)/2-Real.log (1-s^2*(σ i)^2)/2-
      (s^2-1)/2*(σ i)^2-(s^4-1)/4*(σ i)^4 =
        (restoEspectral ((σ i)^2)-restoEspectral (s^2*(σ i)^2))/2 := by
    unfold restoEspectral; ring
  simp only [he]
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right (variacion_resto_espectral hγ hg (hσ i).1 (hσ i).2 hs)
    (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end Erdos725.Articulo2
