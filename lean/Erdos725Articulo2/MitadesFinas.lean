import Erdos725Articulo2.Enunciados
import Erdos725Articulo2.Fidelidad

open Filter Topology Erdos725.Articulo1

namespace Erdos725.Articulo2

private theorem residuo_escalado_de_B (hB : TeoremaB) (k : ℕ → ℕ)
    (hk : ∀ n : ℕ, 3 ≤ n → 1 ≤ k n ∧ 3*k n ≤ 2*n) :
    Tendsto (fun n : ℕ => (n:ℝ)*residuoRectangular (k n) n) atTop (𝓝 0) := by
  obtain ⟨N,C,hC,h⟩ := hB (2/3) (by norm_num) (by norm_num)
  have hp : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => C*(n:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa using hp.const_mul C
  apply squeeze_zero_norm' _ hb
  filter_upwards [eventually_ge_atTop (max N 3)] with n hn
  obtain ⟨hk1,hk2⟩ := hk n (by omega)
  have hkn : k n ≤ n := by omega
  have hk' : 3*(k n:ℝ) ≤ 2*n := by exact_mod_cast hk2
  have hN : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨e,he,hL⟩ := (h n (k n) (by omega) hk1 (by linarith)).2
  have hR := Rprima_pos (k n) n hkn (by omega)
  have hid : residuoRectangular (k n) n = e := by
    rw [residuoRectangular,hL,Real.log_mul hR.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [Real.norm_eq_abs,hid,abs_mul,abs_of_pos hN,Real.rpow_neg hN.le]
  have he' := he.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show (k n:ℝ) ≤ n by exact_mod_cast hkn) hC)
    (Real.rpow_nonneg hN.le _))
  apply (mul_le_mul_of_nonneg_left he' hN.le).trans_eq
  rw [show (5:ℝ)/2 = 2 + 1/2 by norm_num,Real.rpow_add hN,Real.rpow_two]
  field_simp [hN.ne', (Real.rpow_pos_of_pos hN (1/2:ℝ)).ne']

/-- O(n^{-3/2}) en cada mitad, tras retirar el término k/(12(n−1)) [cuadrado.tex, 82]. -/
theorem limites_mitades_de_B (hB : TeoremaB) :
    Tendsto (fun n : ℕ => (n:ℝ)*residuoRectangular (n-mitad n) n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*residuoRectangular (mitad n) n) atTop (𝓝 0) := by
  constructor <;> apply residuo_escalado_de_B hB <;> intro n hn <;> dsimp [mitad] <;> omega

/-- La condición sobre Q−1 implica la misma estimación para log Q [cuadrado.tex, 75–83]. -/
theorem limite_log_qCentral_fino (h : CorteCentralFino) :
    Tendsto (fun n : ℕ => (n:ℝ)*Real.log (qCentral n)) atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ => |(n:ℝ)*(qCentral n-1)|) atTop (𝓝 0) := by
    simpa using (show Tendsto (fun n : ℕ => (n:ℝ)*(qCentral n-1)) atTop (𝓝 0) from h).abs
  have hlim : Tendsto (fun n : ℕ => 2*|(n:ℝ)*(qCentral n-1)|) atTop (𝓝 0) := by
    simpa using ha.const_mul 2
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop 1, ha.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn he
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at he
  have hq : |qCentral n-1| < 1/2 := lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hN) he
  have hq' : |1-qCentral n| < 1/2 := by rwa [abs_sub_comm]
  have hh := Real.abs_log_sub_add_sum_range_le (x:=1-qCentral n) (by linarith : |1-qCentral n|<1) 0
  simp only [Finset.sum_range_zero,zero_add,pow_one,sub_sub_cancel] at hh
  have hden : 0 < 1-|qCentral n-1| := by linarith
  have hl : |Real.log (qCentral n)| ≤ 2*|qCentral n-1| := by
    apply hh.trans
    rw [← abs_sub_comm (qCentral n) 1,div_le_iff₀ hden]
    nlinarith only [mul_nonneg (abs_nonneg (qCentral n-1)) (show 0 ≤ 1-2*|qCentral n-1| by linarith)]
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)]

end Erdos725.Articulo2
