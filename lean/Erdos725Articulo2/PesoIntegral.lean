import Erdos725Articulo2.Cuadrado
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Set Filter MeasureTheory
open scoped Topology

namespace Erdos725.Articulo2

private noncomputable def cambioPeso (x : ℝ) := x+2+x⁻¹

private theorem raiz_de_cambio {x : ℝ} (hx : 1 ≤ x) : raizCiclo (cambioPeso x) = x := by
  have h0 := lt_of_lt_of_le zero_lt_one hx
  have hi : x⁻¹ ≤ x := (inv_le_one_of_one_le₀ hx).trans hx
  have he : (cambioPeso x-2)^2-4 = (x-x⁻¹)^2 := by dsimp [cambioPeso]; field_simp; ring
  rw [raizCiclo,he,Real.sqrt_sq (sub_nonneg.mpr hi)]
  dsimp [cambioPeso]
  ring

private theorem cambio_de_raiz {t : ℝ} (ht : 4 ≤ t) :
    1 ≤ raizCiclo t ∧ cambioPeso (raizCiclo t) = t := by
  have hd : 0 ≤ (t-2)^2-4 := by nlinarith [sq_nonneg (t-4)]
  have hs := Real.sq_sqrt hd
  have hroot : 1 ≤ raizCiclo t := by unfold raizCiclo; linarith [Real.sqrt_nonneg ((t-2)^2-4)]
  refine ⟨hroot,?_⟩
  have h : (raizCiclo t)^2+1 = (t-2)*raizCiclo t := by unfold raizCiclo; nlinarith
  have hp : 0 < raizCiclo t := by linarith
  unfold cambioPeso
  field_simp
  nlinarith

/-- Integral auxiliar I_m de la prueba del lema del peso [apoyo.tex, 35–36]. -/
noncomputable def integralAuxPeso (m : ℕ) : ℝ :=
  ∫ x in Ioi (1:ℝ), Real.exp (-x-x⁻¹)*x^m

private noncomputable def nucleoPeso (m : ℕ) (x : ℝ) := Real.exp (-x-x⁻¹)*x^m

private theorem integrable_nucleo (m : ℕ) : IntegrableOn (nucleoPeso m) (Ioi 1) := by
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^m) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (show (0:ℝ) < m+1 by positivity)
  refine (hg.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))).mono' ?_ ?_
  · unfold nucleoPeso; fun_prop
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [nucleoPeso]; positivity : 0 ≤ nucleoPeso m x)]
    unfold nucleoPeso
    gcongr
    linarith [inv_pos.mpr hx0]

theorem integralAuxPeso_no_neg (m : ℕ) : 0 ≤ integralAuxPeso m :=
  setIntegral_nonneg measurableSet_Ioi (fun x hx => by
    have : 0 < x := lt_trans zero_lt_one hx
    positivity)

/-- Sustitución t = x+2+1/x en la integral original. -/
theorem pesoCiclos_cambio (m : ℕ) :
    pesoCiclos (m+2) = Real.exp (-2)*(integralAuxPeso (m+2)-integralAuxPeso m) := by
  have hd (x : ℝ) (hx : x ∈ Ici (1:ℝ)) :
      HasDerivWithinAt cambioPeso (1-x⁻¹^2) (Ici 1) x := by
    have h0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hx)
    apply HasDerivAt.hasDerivWithinAt
    convert ((hasDerivAt_id x).add_const 2).add ((hasDerivAt_id x).inv h0) using 1
    simp [div_eq_mul_inv,sub_eq_add_neg]
  have hset : cambioPeso '' Ici 1 = Ici 4 := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      have h0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
      change 4 ≤ x+2+x⁻¹
      apply (mul_le_mul_iff_of_pos_right h0).mp
      field_simp
      nlinarith [sq_nonneg (x-1)]
    · intro ht
      exact ⟨raizCiclo t,(cambio_de_raiz ht).1,(cambio_de_raiz ht).2⟩
  have hinj : InjOn cambioPeso (Ici 1) := by
    intro x hx y hy he
    exact (raiz_de_cambio hx).symm.trans ((congrArg raizCiclo he).trans (raiz_de_cambio hy))
  rw [pesoCiclos, ← hset, integral_image_eq_integral_abs_deriv_smul measurableSet_Ici hd hinj,
    integral_Ici_eq_integral_Ioi]
  change _ = Real.exp (-2)*((∫ x in Ioi (1:ℝ), nucleoPeso (m+2) x) -
    (∫ x in Ioi (1:ℝ), nucleoPeso m x))
  rw [← integral_sub (integrable_nucleo (m+2)) (integrable_nucleo m), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have h0 : 0 < x := lt_trans zero_lt_one hx
  have hi : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.le
  have hder : 0 ≤ 1-x⁻¹^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (by positivity : 0 ≤ 1+x⁻¹)]
  dsimp only
  rw [abs_of_nonneg hder, raiz_de_cambio hx.le, smul_eq_mul,
    show -cambioPeso x = -2+(-x-x⁻¹) by dsimp [cambioPeso]; ring, Real.exp_add, pow_add]
  dsimp [nucleoPeso]
  field_simp
  ring

private theorem deriv_nucleo (m : ℕ) {x : ℝ} (hx : x ∈ Ici 1) :
    HasDerivAt (nucleoPeso (m+2))
      (((m:ℝ)+2)*nucleoPeso (m+1) x + nucleoPeso m x - nucleoPeso (m+2) x) x := by
  have h0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  convert (((hasDerivAt_id x).neg.sub ((hasDerivAt_id x).inv h0.ne')).exp.mul
    ((hasDerivAt_id x).pow (m+2))) using 1
  dsimp [nucleoPeso]
  push_cast
  simp only [pow_succ, sub_eq_add_neg]
  field_simp
  ring

/-- Integración por partes en [1,∞). El término de borde es exp(−2). -/
theorem integralAuxPeso_recurrencia (m : ℕ) :
    integralAuxPeso (m+2) = ((m:ℝ)+2)*integralAuxPeso (m+1) + integralAuxPeso m + Real.exp (-2) := by
  have hlim : Tendsto (nucleoPeso (m+2)) atTop (𝓝 0) := by
    change Tendsto (fun x : ℝ => Real.exp (-x-x⁻¹)*x^(m+2)) atTop (𝓝 0)
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m+2)).mul
      (Real.continuous_exp.continuousAt.tendsto.comp tendsto_inv_atTop_zero.neg)
    simpa [sub_eq_add_neg,Real.exp_add,mul_comm,mul_left_comm,mul_assoc] using h
  have hint := (((integrable_nucleo (m+1)).const_mul ((m:ℝ)+2)).add (integrable_nucleo m)).sub
    (integrable_nucleo (m+2))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x hx => deriv_nucleo m hx) hint hlim
  have hmul : IntegrableOn (fun x => ((m:ℝ)+2)*nucleoPeso (m+1) x) (Ioi 1) :=
    (integrable_nucleo (m+1)).const_mul _
  have hadd : IntegrableOn (fun x => ((m:ℝ)+2)*nucleoPeso (m+1) x+nucleoPeso m x) (Ioi 1) :=
    hmul.add (integrable_nucleo m)
  rw [integral_sub hadd (integrable_nucleo (m+2)), integral_add hmul (integrable_nucleo m),
    integral_const_mul] at h
  change _ * integralAuxPeso (m+1) + integralAuxPeso m - integralAuxPeso (m+2) = _ at h
  norm_num [nucleoPeso] at h
  linarith

theorem pesoCiclos_de_integralAux (m : ℕ) :
    pesoCiclos (m+2) = Real.exp (-2)*(((m:ℝ)+2)*integralAuxPeso (m+1)+Real.exp (-2)) := by
  rw [pesoCiclos_cambio, integralAuxPeso_recurrencia]; ring

end Erdos725.Articulo2
