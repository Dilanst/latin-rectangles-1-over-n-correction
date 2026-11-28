import Erdos725Articulo2.Enunciados
import Erdos725Articulo2.Fidelidad
import Erdos725Articulo1.Riemann
import Erdos725Articulo1.SumaSublineal

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Suma de restos con un único umbral para todas las alturas [fila_b.tex:31–38]. -/
theorem suma_de_error_filas (s : ℝ) (f : ℕ → ℕ → ℝ) {c C : ℝ} {N : ℕ} (hc : c<1)
    (h : ∀ n m : ℕ, N ≤ n → 2 ≤ n → (m:ℝ) ≤ c*n →
      |Real.log (mediaLat m n (fun R => Real.exp (Yfila R))) - f n m| ≤ C/(n:ℝ)^s)
    {n k : ℕ} (hN : N≤n) (hn : 2≤n) (hk : (k:ℝ)≤c*n) :
    |Real.log ((L k n:ℝ)/Atilde k n) - ∑ i ∈ range k, f n i| ≤ C*k/(n:ℝ)^s := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hkn : k ≤ n := by exact_mod_cast hk.trans (show c*n ≤ (n:ℝ) by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  rw [log_L_div_Atilde_eq_suma_log_media k n hn hkn, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range k, C/(n:ℝ)^s := sum_le_sum fun i hi =>
      h n i hN hn ((by exact_mod_cast (mem_range.mp hi).le : (i:ℝ)≤k).trans hk)
    _ = _ := by simp; ring

private theorem segunda_de_primera
    (h : ∀ c : ℝ, 0<c → c<1 → ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n k : ℕ, N≤n → 1≤k →
      (k:ℝ)≤c*n → |Real.log ((L k n:ℝ)/Atilde k n) - sumaPsi n k| ≤ C*k/(n:ℝ)^2) : TeoremaAp := by
  intro c hc0 hc
  obtain ⟨N,C,hC,H⟩ := h c hc0 hc
  obtain ⟨D,hD,H'⟩ := suma_psi_menos_phi c hc0.le hc
  refine ⟨max N 1,C+D,by positivity,?_⟩
  intro n k hn hk hkc
  have e := H n k ((le_max_left _ _).trans hn) hk hkc
  have e' := H' n k ((le_max_right _ _).trans hn) hkc
  rw [← (sumas_fila_reescritas n k).1] at e'
  exact ⟨e.trans (by gcongr; linarith),
    (abs_sub_le _ (sumaPsi n k) _).trans ((add_le_add e e').trans_eq (by ring))⟩

theorem Ap_de_filas
    (h : ∀ c : ℝ, 0<c → c<1 → ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n m : ℕ, N ≤ n → 2 ≤ n → (m:ℝ)≤c*n →
      |Real.log (mediaLat m n (fun R => Real.exp (Yfila R))) - psi ((m:ℝ)/n)/n| ≤ C/(n:ℝ)^2) :
    TeoremaAp := by
  apply segunda_de_primera
  intro c hc0 hc
  obtain ⟨N,C,hC,H⟩ := h c hc0 hc
  refine ⟨max N 2,C,hC,?_⟩
  intro n k hn _ hk
  have he (n m : ℕ) (hs : N≤n) (hn' : 2≤n) (hm : (m:ℝ)≤c*n) := H n m hs hn' hm
  simpa only [sumaPsi,Real.rpow_two] using
    suma_de_error_filas (2:ℝ) (fun n m => psi ((m:ℝ)/n)/n) hc (by simpa using he)
      ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) hk

theorem Ap_de_B (hB : TeoremaB) : TeoremaAp := by
  apply segunda_de_primera
  intro c hc0 hc
  obtain ⟨N,C,hC,H⟩ := hB c hc0 hc
  have hcont : ContinuousOn psiUno (Set.Icc 0 c) := by
    have hg : ContinuousOn gg (Set.Icc 0 c) := continuousOn_id.div
      (continuousOn_const.sub continuousOn_id) (fun t ht => (sub_pos.mpr (ht.2.trans_lt hc)).ne')
    exact ((hg.pow 3).sub (continuousOn_const.mul hg)).div_const 12
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hD0 := (norm_nonneg _).trans (hD 0 ⟨le_rfl,hc0.le⟩)
  refine ⟨max N 2,C+D,by positivity,?_⟩
  intro n k hn hk hkc
  have hn2 := (le_max_right _ _).trans hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have e := (H n k ((le_max_left _ _).trans hn) hk hkc).1
  have hpow : (n:ℝ)^2 ≤ (n:ℝ)^((5:ℝ)/2) := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have e' := e.trans (div_le_div_of_nonneg_left (mul_nonneg hC (Nat.cast_nonneg k)) (by positivity) hpow)
  have hsum : |∑ i ∈ range k, psiUno ((i:ℝ)/n)| ≤ k*D := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ range k, D := by
        apply sum_le_sum
        intro i hi
        have hik : (i:ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
        exact hD _ ⟨by positivity,(div_le_iff₀ hn0).mpr (hik.trans hkc)⟩
      _ = _ := by simp
  have ef : |sumaFilaDos n k - sumaPsi n k| ≤ k*D/(n:ℝ)^2 := by
    rw [(sumas_fila_reescritas n k).2,add_sub_cancel_left,abs_div,abs_of_pos (sq_pos_of_pos hn0)]
    gcongr
  exact (abs_sub_le _ (sumaFilaDos n k) _).trans ((add_le_add e' ef).trans_eq (by ring))

end Erdos725.Articulo2
