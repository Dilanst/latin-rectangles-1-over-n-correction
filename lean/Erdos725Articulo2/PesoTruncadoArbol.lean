import Erdos725Articulo2.SeriePesoArbol
import Erdos725Articulo2.MasaVentanaFisica

open MeasureTheory Set Erdos725.Articulo1
open private cotas_termino_arbol from Erdos725Articulo2.SeriePesoArbol
namespace Erdos725.Articulo2

noncomputable def pesoTruncadoE (a n : ℕ) (s : ℝ) :=
  if 0≤s ∧ s≤8 then Real.exp (-accionArbolE a n s) else 0

theorem medible_peso_truncadoE {a n : ℕ} (ha : 2≤a) (hn : 128*a≤n) : Measurable (pesoTruncadoE a n) := by
  let clip (s : ℝ) := max 0 (min 8 s)
  have hc : Continuous clip := by dsimp [clip]; fun_prop
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr : 0≤8*(4*(a:ℝ))/(n:ℝ) := by positivity
  have hl : 8*(4*(a:ℝ))/(n:ℝ)<1 := by
    apply (div_lt_iff₀ hN).mpr
    have he : 128*(a:ℝ)≤n := by exact_mod_cast hn
    linarith [show 0<(a:ℝ) by exact_mod_cast (show 0<a by omega)]
  let f (k : ℕ) (s : ℝ) := ∑ q∈Finset.range k, terminoArbolE a n (clip s) q
  have hlim (s : ℝ) : Summable (terminoArbolE a n (clip s)) := by
    have hh (q) := cotas_termino_arbol (a:=a) (show 0<n by omega) (le_max_left _ _ : 0≤clip s)
      (max_le (by norm_num) (min_le_left _ _) : clip s≤8) q
    exact Summable.of_nonneg_of_le (fun q => (hh q).1) (fun q => (hh q).2.1)
      ((hasSum_geometric_of_lt_one hr hl).mul_left _).summable
  have hmeas : Measurable (fun s => ∑' q, terminoArbolE a n (clip s) q) :=
    measurable_of_tendsto_metrizable (f:=f) (fun k => by dsimp [f,terminoArbolE]; fun_prop)
      (tendsto_pi_nhds.mpr fun s => (hlim s).hasSum.tendsto_sum_nat)
  have hm : Measurable (fun s => if 0≤s ∧ s≤8 then Real.exp (-accionArbolE a n (clip s)) else 0) :=
    Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)) (Real.continuous_exp.measurable.comp
      ((hmeas.const_mul (n:ℝ)).neg)) measurable_const
  convert hm using 1
  funext s; unfold pesoTruncadoE
  by_cases hs : 0≤s ∧ s≤8
  · simp [hs,clip]
  · simp [hs]

private theorem diferencia_exponencial_negativa {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    |Real.exp (-x)-Real.exp (-y)|≤|x-y| := by
  have h {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
      Real.exp (-a)-Real.exp (-b)≤b-a := by
    have he := Real.add_one_le_exp (a-b)
    have hh := mul_le_mul_of_nonneg_left he (Real.exp_pos (-a)).le
    rw [←Real.exp_add,show -a+(a-b)=-b by ring] at hh
    have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    nlinarith only [hh,mul_le_of_le_one_left (sub_nonneg.mpr hab) h1]
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hxy))),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith only [h hx hxy]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hyx))),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith only [h hy hyx]

theorem peso_truncado_intervalo {a n : ℕ} (ha : 2≤a) (hn : 128*a≤n) (s : ℝ) :
    0≤pesoTruncadoE a n s ∧ pesoTruncadoE a n s≤1 := by
  by_cases hs : 0≤s ∧ s≤8
  · rw [pesoTruncadoE,if_pos hs]
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cota_accion_arbolE ha hn hs.1 hs.2).1)⟩
  · simp [pesoTruncadoE,hs]

theorem cota_peso_truncadoE {a n : ℕ} (ha : 2≤a) (hn : 128*a≤n) {s : ℝ} (h0 : 0≤s) :
    Real.exp (-(8*(a:ℝ))) ≤ pesoTruncadoE a n s+9*Real.exp (-(8*(a:ℝ)))*(s-1)^2 ∧
    |pesoTruncadoE a n s*(s^4-1)-4*pesoTruncadoE a n 1*(s-1)|≤
      (100+24*(a:ℝ))*(s-1)^2 := by
  let w := pesoTruncadoE a n
  have hw := peso_truncado_intervalo ha hn s
  have hw1 := peso_truncado_intervalo ha hn 1
  constructor
  · by_cases h : |s-1|≤1/3
    · have h4 : s≤4/3 := by linarith only [(abs_le.mp h).2]
      have h8 : s≤8 := by linarith
      have ha0 : 0≤(a:ℝ) := Nat.cast_nonneg _
      have hb := (cota_accion_arbolE ha hn h0 h8).2.1
      have hL : accionArbolE a n s≤8*(a:ℝ) := by nlinarith only [hb,mul_le_mul_of_nonneg_left h4 ha0,ha0]
      apply (Real.exp_le_exp.mpr (neg_le_neg hL)).trans
      rw [pesoTruncadoE,if_pos ⟨h0,h8⟩]
      exact le_add_of_nonneg_right (by positivity)
    · have hc : 1/3 < |s-1| := lt_of_not_ge h
      have hsq := pow_le_pow_left₀ (by norm_num : 0≤(1/3:ℝ)) hc.le 2
      rw [sq_abs] at hsq
      nlinarith only [hw.1,mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-(8*(a:ℝ)))).le]
  · by_cases h8 : s≤8
    · have hL : |w s-w 1|≤(16/3:ℝ)*a*|s-1| := by
        dsimp [w,pesoTruncadoE]; rw [if_pos ⟨h0,h8⟩,if_pos (by norm_num)]
        exact (diferencia_exponencial_negativa (cota_accion_arbolE ha hn h0 h8).1
          (cota_accion_arbolE ha hn (s:=1) (by norm_num) (by norm_num)).1).trans (cota_accion_arbolE ha hn h0 h8).2.2
      change |w s*(s^4-1)-4*w 1*(s-1)|≤_
      rw [show w s*(s^4-1)-4*w 1*(s-1)=w s*((s-1)^2*(s^2+2*s+3))+4*(w s-w 1)*(s-1) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_nonneg hw.1,abs_of_nonneg (show 0≤(s-1)^2*(s^2+2*s+3) by positivity),
        abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
      have hs2 := pow_le_pow_left₀ h0 h8 2
      have hpoly : s^2+2*s+3≤83 := by linarith
      have hfirst := mul_le_of_le_one_left (show 0≤(s-1)^2*(s^2+2*s+3) by positivity) hw.2
      have hs := mul_le_mul_of_nonneg_right hL (abs_nonneg (s-1))
      nlinarith only [hfirst,mul_le_mul_of_nonneg_left hpoly (sq_nonneg (s-1)),hs,sq_abs (s-1),
        sq_nonneg (s-1),mul_nonneg (Nat.cast_nonneg a) (sq_nonneg (s-1))]
    · have hs : 1≤s-1 := by linarith
      rw [pesoTruncadoE,if_neg (by simp [h8]),zero_mul,zero_sub,abs_neg,abs_mul,abs_mul,
        abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_of_nonneg hw1.1,abs_of_nonneg (by linarith : 0≤s-1)]
      nlinarith only [mul_le_mul_of_nonneg_right hw1.2 (show 0≤s-1 by linarith),
        mul_le_mul_of_nonneg_right hs (show 0≤s-1 by linarith),sq_nonneg (s-1),
        mul_nonneg (Nat.cast_nonneg a) (sq_nonneg (s-1))]

end Erdos725.Articulo2
