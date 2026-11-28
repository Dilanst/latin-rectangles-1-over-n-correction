import Erdos725Articulo2.LimitesCentrales
import Erdos725Articulo2.Leyes

open Filter Topology Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Ambas alturas centrales entran en el mismo compacto, para cualquiera de las dos paridades. -/
theorem residuo_central_de_HM (hA : CorolarioHM_a) (k : ℕ → ℕ)
    (h : ∀ n ≥ 3, 1 ≤ k n ∧ 3*k n ≤ 2*n) :
    Tendsto (fun n => residuoRectangular (k n) n) atTop (𝓝 0) := by
  obtain ⟨N,C,hC⟩ := hA (2/3) (by norm_num) (by norm_num)
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => |C| * (n:ℝ)^(-(1/2:ℝ))+1/(n:ℝ)) atTop (𝓝 0) := by
    simpa using (hpow.const_mul |C|).add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (max N 3)] with n hn
  have hn3 := (le_max_right _ _).trans hn
  obtain ⟨hk,hk3⟩ := h n hn3
  have hkn : k n < n := by omega
  have h₁ : (2:ℝ) ≤ n := by exact_mod_cast (show 2≤n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hk' : (k n:ℝ) ≤ n := by exact_mod_cast hkn.le
  have hk0 : 0 ≤ (k n:ℝ) := by positivity
  have hm := hC n (k n) ((le_max_left _ _).trans hn) hk (by
    have : 3*(k n:ℝ) ≤ 2*n := by exact_mod_cast hk3
    linarith)
  have hr : (n:ℝ)^((3:ℝ)/2) = n*(n:ℝ)^((1:ℝ)/2) := by
    rw [show (3:ℝ)/2=1+1/2 by norm_num, Real.rpow_add hn0, Real.rpow_one]
  have hmain : C*(k n:ℝ)/(n:ℝ)^((3:ℝ)/2) ≤ |C| * (n:ℝ)^(-(1/2:ℝ)) := by
    rw [Real.rpow_neg hn0.le, hr, div_le_iff₀ (mul_pos hn0 (Real.rpow_pos_of_pos hn0 _))]
    have hpos := (Real.rpow_pos_of_pos hn0 ((1:ℝ)/2)).ne'
    calc
      _ ≤ |C| * (k n:ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) hk0
      _ ≤ |C| * n := mul_le_mul_of_nonneg_left hk' (abs_nonneg _)
      _ = _ := by field_simp
  have hshift : |(k n:ℝ)/(12*n) - (k n:ℝ)/(12*((n:ℝ)-1))| ≤ 1/(n:ℝ) := by
    have hid : (k n:ℝ)/(12*n) - (k n:ℝ)/(12*((n:ℝ)-1)) =
        -((k n:ℝ)/(12*((n:ℝ)-1)*n)) := by field_simp; ring
    rw [hid, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hn0]
    nlinarith [mul_le_mul_of_nonneg_right hk' hn0.le, mul_nonneg hn0.le (show 0 ≤ (n:ℝ)-2 by linarith)]
  rw [Real.norm_eq_abs, residuoRectangular_eq_log (by omega) hkn]
  calc
    _ = |(Real.log ((L (k n) n:ℝ)/Rprima (k n) n)-(k n:ℝ)/(12*n))+
        ((k n:ℝ)/(12*n)-(k n:ℝ)/(12*((n:ℝ)-1)))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (hm.trans hmain) hshift

theorem mitades_de_HM (hA : CorolarioHM_a) :
    Tendsto (fun n => residuoRectangular (n-mitad n) n) atTop (𝓝 0) ∧
    Tendsto (fun n => residuoRectangular (mitad n) n) atTop (𝓝 0) := by
  constructor <;> apply residuo_central_de_HM hA <;> intro n hn <;> dsimp [mitad] <;>
    constructor <;> omega

end Erdos725.Articulo2
