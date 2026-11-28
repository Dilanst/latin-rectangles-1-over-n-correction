import Erdos725Articulo1.Lestrella
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Finset Filter Topology Erdos725.Articulo1

namespace Erdos725.Articulo2

theorem limite_cociente_altura_fija (a : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun n : ℕ => (L a n:ℝ)/Atilde a n) atTop (𝓝 1) := by
  obtain ⟨N,C,h⟩ := teoremaS_final.1
  let z := fun n : ℕ => Real.log ((L a n:ℝ)/Atilde a n)
  have hz : Tendsto z atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat
      (|C| *((a:ℝ)+a^3)+(a:ℝ)^2))
    filter_upwards [eventually_ge_atTop (max N (4*a))] with n hn
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
    have hn0 : 0 < (n:ℝ) := by linarith
    have hr := (h n a (by omega) ha (by omega)).2
    let u := (a:ℝ)*((a:ℝ)-1)/(12*(n:ℝ)^2)
    have haR : (1:ℝ)≤a := by exact_mod_cast ha
    have hu : 0 ≤ u := by dsimp [u]; positivity [sub_nonneg.mpr haR]
    have hna : (n:ℝ)≤(n:ℝ)^2 := by nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn1)]
    have hna3 : (n:ℝ)≤(n:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_left hna hn0.le]
    have hu' : u ≤ (a:ℝ)^2/n := by
      dsimp only [u]
      apply (div_le_div_of_nonneg_right (show (a:ℝ)*(a-1)≤(a:ℝ)^2 by nlinarith [Nat.cast_nonneg (α:=ℝ) a]) (by positivity)).trans
      exact div_le_div_of_nonneg_left (sq_nonneg _) hn0 (by nlinarith)
    have hr' : |z n+u| ≤ |C| *(((a:ℝ)+a^3)/n) := by
      exact hr.trans (mul_le_mul (le_abs_self _) (by rw [add_div]; gcongr) (by positivity) (abs_nonneg _))
    rw [Real.norm_eq_abs,add_div,mul_div_assoc]
    have ht := abs_sub (z n+u) u
    rw [add_sub_cancel_right,abs_of_nonneg hu] at ht
    linarith
  have he := Real.continuous_exp.continuousAt.tendsto.comp hz
  rw [Real.exp_zero] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop (max 2 a)] with n hn
  exact Real.exp_log (div_pos (by exact_mod_cast L_pos _ _ (by omega : a≤n)) (Atilde_pos _ _ (by omega) (by omega)))

theorem limite_normalizacion_altura_fija (a : ℕ) :
    Tendsto (fun n : ℕ => Atilde a n/(n.factorial:ℝ)^a) atTop
      (𝓝 (∏ m ∈ range a, Real.exp (-(m:ℝ)))) := by
  have hrow (m : ℕ) : Tendsto (fun n : ℕ => (1-(m:ℝ)/n)^n *
      Real.exp ((m:ℝ)/((n:ℝ)-m)/2)) atTop (𝓝 (Real.exp (-(m:ℝ)))) := by
    have h1 := Real.tendsto_one_add_div_pow_exp (-(m:ℝ))
    have htop : Tendsto (fun n : ℕ => (n:ℝ)-(m:ℝ)) atTop atTop := by
      apply tendsto_atTop.2
      intro u
      filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ)) (u + (m:ℝ)))] with n hn
      linarith
    have h2 := ((tendsto_const_nhds (x:=(m:ℝ))).div_atTop htop).div_const 2
    have h3 := h1.mul (Real.continuous_exp.continuousAt.tendsto.comp h2)
    simpa [neg_div,sub_eq_add_neg,Function.comp_def] using h3
  have h := tendsto_finset_prod (range a) (fun m _ => hrow m)
  apply h.congr'
  filter_upwards [eventually_ge_atTop a] with n hn
  have hp : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [Atilde_eq_prod a n hn]
  simp only [mul_assoc,prod_mul_distrib,prod_const,card_range]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hp)]

/-- Positividad límite del modelo de a permutaciones uniformes, a fijo [apoyo_b.tex, §E]. -/
theorem erdos_kaplansky_fijo (a : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun n : ℕ => (L a n:ℝ)/(n.factorial:ℝ)^a) atTop
      (𝓝 (Real.exp (-(a:ℝ)*((a:ℝ)-1)/2))) := by
  have h := (limite_cociente_altura_fija a ha).mul (limite_normalizacion_altura_fija a)
  have hs : (∑ m ∈ range a,(m:ℝ))=(a:ℝ)*((a:ℝ)-1)/2 := by
    clear h ha
    induction a with
    | zero => norm_num
    | succ a ih => rw [sum_range_succ,ih]; push_cast; ring
  rw [one_mul,← Real.exp_sum,sum_neg_distrib,hs] at h
  rw [show -(a:ℝ)*((a:ℝ)-1)/2 = -((a:ℝ)*((a:ℝ)-1)/2) by ring]
  apply h.congr'
  filter_upwards [eventually_ge_atTop (max a 2)] with n hn
  have hA := (Atilde_pos a n (by omega) (by omega)).ne'
  field_simp

end Erdos725.Articulo2
