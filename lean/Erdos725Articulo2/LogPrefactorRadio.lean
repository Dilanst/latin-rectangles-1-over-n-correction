import Erdos725Articulo2.CoeficienteRadio
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Finset Matrix Erdos725.Articulo1
namespace Erdos725.Articulo2

noncomputable def logPrefRadio {n : ℕ} (σ : Fin n → ℝ) (z : ℂ) : ℂ :=
  -(∑ i, Complex.log (1-z^2*(σ i:ℂ)^2))/2

private theorem producto_chico {n : ℕ} {σ : Fin n → ℝ} (hs : ∀ i, |σ i| ≤ 1/4)
    {z : ℂ} (hz : ‖z‖ ≤ 3/2) (i : Fin n) : ‖z^2*(σ i:ℂ)^2‖ ≤ 1/2 := by
  rw [norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ (3/2:ℝ)^2*(1/4:ℝ)^2 := mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) hz _) (pow_le_pow_left₀ (abs_nonneg _) (hs i) _)
      (sq_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

theorem log_prefactor_radio_cota {n : ℕ} {σ : Fin n → ℝ} (hs : ∀ i, |σ i| ≤ 1/4)
    {z : ℂ} (hz : ‖z‖ ≤ 3/2) : ‖logPrefRadio σ z‖ ≤ 2*∑ i, (σ i)^2 := by
  have he (i : Fin n) : ‖Complex.log (1-z^2*(σ i:ℂ)^2)‖ ≤ 4*(σ i)^2 := by
    have hh := Complex.norm_log_one_add_half_le_self (z:=-z^2*(σ i:ℂ)^2)
      (by rw [neg_mul,norm_neg]; exact producto_chico hs hz i)
    rw [neg_mul,← sub_eq_add_neg,norm_neg,norm_mul,norm_pow,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
    apply hh.trans
    have hz2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    nlinarith only [mul_le_mul_of_nonneg_right hz2 (sq_nonneg (σ i)),sq_nonneg (σ i)]
  unfold logPrefRadio
  rw [norm_div,norm_neg,Complex.norm_ofNat]
  have ht := (norm_sum_le (univ : Finset (Fin n)) _).trans (sum_le_sum (fun i _ => he i))
  rw [← mul_sum] at ht
  linarith

theorem prefactor_exp_radio {n : ℕ} {σ : Fin n → ℝ} (hs : ∀ i, |σ i| ≤ 1/4)
    {z : ℂ} (hz : ‖z‖ ≤ 3/2) :
    prefactorVentana σ z = Complex.exp (logPrefRadio σ z-logPrefRadio σ 1) := by
  have hr (w : ℂ) (hw : ‖w‖≤3/2) : raizEspectral σ w = Complex.exp (-(logPrefRadio σ w)) := by
    have h1 (i : Fin n) : 1-w^2*(σ i:ℂ)^2 ≠ 0 := by
      intro hi
      have he : w^2*(σ i:ℂ)^2 = 1 := (sub_eq_zero.mp hi).symm
      have hh := producto_chico hs hw i
      rw [he,norm_one] at hh; norm_num at hh
    unfold raizEspectral logPrefRadio
    simp_rw [Complex.cpow_def_of_ne_zero (h1 _)]
    rw [← Complex.exp_sum,← sum_mul]; congr 1; push_cast; ring
  rw [prefactorVentana,hr 1 (by norm_num),hr z hz,← Complex.exp_sub]
  congr 1; ring

theorem prefactor_disco_radio {n : ℕ} {σ : Fin n → ℝ} (hs : ∀ i, |σ i| ≤ 1/4)
    {M ρ : ℝ} (hM : 0≤M) (_hρ : 0≤ρ) (hr : ρ≤1/4) (ht : ∑ i, (σ i)^2 ≤ M*ρ)
    {z : ℂ} (hz : ‖z‖ ≤ 3/2) :
    ‖prefactorVentana σ z-1‖ ≤ 4*(2+Real.exp M)*M*ρ := by
  let v := logPrefRadio σ z-logPrefRadio σ 1
  have hz1 : ‖(1:ℂ)‖ ≤ 3/2 := by norm_num
  have hv : ‖v‖ ≤ 4*M*ρ := (norm_sub_le ..).trans (by
    linarith only [log_prefactor_radio_cota hs hz, log_prefactor_radio_cota hs hz1, ht])
  have hvM : ‖v‖≤M := hv.trans (by nlinarith [mul_nonneg hM (sub_nonneg.mpr hr)])
  rw [prefactor_exp_radio hs hz]
  change ‖Complex.exp v-1‖ ≤ _
  have h : ‖Complex.exp v-1‖ ≤ (2+Real.exp M)*‖v‖ := by
    by_cases hsmall : ‖v‖≤1
    · exact (Complex.norm_exp_sub_one_le hsmall).trans (by nlinarith [mul_nonneg (Real.exp_pos M).le (norm_nonneg v)])
    · have he := Complex.norm_exp_le_exp_norm v
      apply (norm_sub_le ..).trans
      rw [norm_one]
      nlinarith only [he,Real.exp_le_exp.mpr hvM,Real.exp_pos M,
        mul_nonneg (Real.exp_pos M).le (sub_nonneg.mpr (le_of_not_ge hsmall)),(le_of_not_ge hsmall)]
  exact h.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring))

end Erdos725.Articulo2
