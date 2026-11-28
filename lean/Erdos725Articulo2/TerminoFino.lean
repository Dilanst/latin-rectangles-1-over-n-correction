import Erdos725Articulo2.MitadesFinas
import Erdos725Articulo2.CuadradoFino
import Erdos725Articulo2.LimitesCentrales

open Filter Topology Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Una Δ acotada aporta O(1/n) al residuo ya multiplicado por n. -/
theorem limite_delta_central_fino (h : DeltaCentralAcotada) :
    Tendsto (fun n : ℕ => (n:ℝ) * (deltaCM n (mitad n) /
      (densidadCM n (mitad n) * (n:ℝ)^2))) atTop (𝓝 0) := by
  obtain ⟨K,hK,N,hΔ⟩ := h
  apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (12*K))
  filter_upwards [eventually_ge_atTop (max N 3)] with n hn
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hl : (n:ℝ) ≤ 3*(mitad n:ℝ) := by exact_mod_cast (show n ≤ 3*mitad n by unfold mitad; omega)
  have hu : 2*(mitad n:ℝ) ≤ n := by exact_mod_cast (show 2*mitad n ≤ n by unfold mitad; omega)
  let p := (mitad n:ℝ)/n
  have hp : 1/3 ≤ p := (le_div_iff₀ hN).mpr (by linarith)
  have hq : 1/2 ≤ 1-p := by
    have he : p ≤ 1/2 := (div_le_iff₀ hN).mpr (by linarith)
    linarith
  have hA : 1/12 ≤ densidadCM n (mitad n) := by
    change 1/12 ≤ p * (1-p) / 2
    linarith [mul_le_mul hp hq (by norm_num : (0:ℝ)≤1/2) (show 0 ≤ p by linarith)]
  have hA0 : 0 < densidadCM n (mitad n) := lt_of_lt_of_le (by norm_num) hA
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hN,abs_of_pos (mul_pos hA0 (sq_pos_of_pos hN))]
  calc
    _ ≤ (n:ℝ)*(K/(densidadCM n (mitad n)*(n:ℝ)^2)) := by
      gcongr
      exact hΔ n (by omega)
    _ = K/(densidadCM n (mitad n)*(n:ℝ)) := by field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (mul_pos hA0 hN) hN]
      nlinarith only [mul_nonneg (mul_nonneg hK hN.le) (show 0 ≤ 12*densidadCM n (mitad n)-1 by linarith)]

/-- Forma de la proposición fina con el teorema B como entrada [cuadrado.tex, 75–83]. -/
theorem proposicionFina_de_B (hB : TeoremaB) : ProposicionFina := by
  intro hQ hΔ
  obtain ⟨hR,hJ⟩ := limites_mitades_de_B hB
  have h := ((((limite_log_qCentral_fino hQ).add hR).add hJ).sub
    (limite_delta_central_fino hΔ)).add limite_corchete_fino
  simp only [add_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hpos : 0 < mitad n := by unfold mitad; omega
  have hlt : mitad n < n := by unfold mitad; omega
  have hN : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [residuoCuadrado_descomposicion hpos hlt]
  dsimp [qCentral,corcheteCuadrado]
  field_simp [hN]
  ring

end Erdos725.Articulo2
