import Erdos725Articulo2.Enunciados
import Erdos725Articulo2.Fidelidad
import Erdos725Articulo1.LinealHM

open Finset Filter Topology Erdos725.Articulo1

namespace Erdos725.Articulo2

private theorem log_orden_tres {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1/2) :
    |Real.log (1-x)+x+x^2/2| ≤ 2*x^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg h0]; linarith) 2
  norm_num [sum_range_succ, abs_of_nonneg h0] at h
  have h' : x^3/(1-x) ≤ 2*x^3 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-x)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ x^3 by positivity) (show 0 ≤ 1-2*x by linarith)]
  convert h.trans h' using 2
  ring

/-- El término del corchete de cuadrado.tex:51–54 después de multiplicar por n. -/
theorem corchete_central_fino {N : ℝ} (hn : 2 ≤ N) :
    |N*(1/(12*(N-1))-(N-1)/2*Real.log (1-1/N)-1/2)+1/6| ≤ 2/N := by
  have hN : 0 < N := by linarith
  have hD : 0 < N-1 := by linarith
  let r := Real.log (1-1/N)+1/N+(1/N)^2/2
  have hr : |r| ≤ 2*(1/N)^3 := log_orden_tres (by positivity) ((div_le_iff₀ hN).mpr (by linarith))
  have eqn : N*(1/(12*(N-1))-(N-1)/2*Real.log (1-1/N)-1/2)+1/6 =
      (1/(12*(N-1))-1/(4*N)) - N*(N-1)/2*r := by dsimp [r]; field_simp; ring
  have h1 : 1/(12*(N-1)) ≤ 1/(4*N) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  rw [eqn]
  apply (abs_sub _ _).trans
  rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_mul, abs_of_pos (by positivity : 0 < N*(N-1)/2)]
  calc
    _ ≤ -(1/(12*(N-1))-1/(4*N)) + (N*(N-1)/2)*(2*(1/N)^3) := by gcongr
    _ ≤ 2/N := by field_simp; nlinarith [sq_nonneg (N-1)]

/-- Comparación de las dos expresiones del cuadrado en cuadrado.tex:66–69. -/
theorem diferencia_escalas_cuadrado {N : ℝ} (hn : 2 ≤ N) :
    |(N-1)^2/2*Real.log (1-1/N) - (-N/2+3/4)| ≤ 2/N := by
  have hN : 0 < N := by linarith
  let r := Real.log (1-1/N)+1/N+(1/N)^2/2
  have hr : |r| ≤ 2*(1/N)^3 := log_orden_tres (by positivity) ((div_le_iff₀ hN).mpr (by linarith))
  have eqn : (N-1)^2/2*Real.log (1-1/N) - (-N/2+3/4) =
      (N-1)^2/2*r-1/(4*N^2) := by dsimp [r]; field_simp; ring
  rw [eqn]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N-1)^2/2),
    abs_of_pos (by positivity : 0 < 1/(4*N^2))]
  calc
    _ ≤ (N-1)^2/2*(2*(1/N)^3)+1/(4*N^2) := by gcongr
    _ ≤ 2/N := by field_simp; nlinarith [sq_nonneg (N-1)]

theorem limite_corchete_fino :
    Tendsto (fun n : ℕ => (n:ℝ)*(1/(12*((n:ℝ)-1))-((n:ℝ)-1)/2*Real.log (1-1/(n:ℝ))-1/2)+1/6)
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat 2)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact corchete_central_fino (by exact_mod_cast hn)

theorem limite_log_escalas :
    Tendsto (fun n : ℕ => ((n:ℝ)-1)^2/2*Real.log (1-1/(n:ℝ))-(-(n:ℝ)/2+3/4))
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat 2)
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact diferencia_escalas_cuadrado (by exact_mod_cast hn)

end Erdos725.Articulo2
