import Erdos725Articulo1.StirlingPreciso
import Erdos725Articulo2.CuadradoFino
import Erdos725Articulo2.LimitesCentrales

open Filter Topology Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Normalización de Timashov para los cuadrados etiquetados [cuadrado_b.tex, lem:tim]. -/
noncomputable def normalizacionTimashov (n : ℕ) : ℝ :=
  (n.factorial:ℝ)*((n-1).factorial:ℝ)/2 *
    (2*Real.pi)^((3:ℝ)*n/2) * Real.exp (-2*(n:ℝ)^2+3*n/2-1) *
    (n:ℝ)^((n:ℝ)^2-n/2-1)

private theorem timashov_pos {n : ℕ} (hn : 0<n) : 0<normalizacionTimashov n := by
  unfold normalizacionTimashov
  positivity

private theorem stirling_timashov {n : ℕ} (hn : 0<n) :
    Real.log (n.factorial:ℝ) = n*Real.log n-n+(Real.log (2*Real.pi)+Real.log n)/2+
      1/(12*(n:ℝ))+restoStirlingTorre n := by
  have h : 0<(n:ℝ) := by exact_mod_cast hn
  unfold restoStirlingTorre normalizadorOrden
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity : 2*Real.pi≠0) h.ne']
  ring

private theorem log_timashov {n : ℕ} (hn : 0<n) :
    Real.log (normalizacionTimashov n)=2*Real.log (n.factorial:ℝ)-Real.log n-Real.log 2+
      (3*(n:ℝ)/2)*Real.log (2*Real.pi)+(-2*(n:ℝ)^2+3*n/2-1)+
      ((n:ℝ)^2-n/2-1)*Real.log n := by
  have h : 0<(n:ℝ) := by exact_mod_cast hn
  have hf : Real.log (n.factorial:ℝ)=Real.log n+Real.log ((n-1).factorial:ℝ) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.add_one_sub_one]
    exact Real.log_mul h.ne' (by positivity)
  unfold normalizacionTimashov
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity : 0<2*Real.pi),
    Real.log_rpow h,Real.log_exp]
  linarith only [hf]

private theorem constante_timashov :
    25/12-Real.log (Real.pi*Real.sqrt (2*Real.pi)) =
      25/12-3*Real.log (2*Real.pi)/2+Real.log 2 := by
  rw [Real.log_mul Real.pi_pos.ne' (by positivity),Real.log_sqrt (by positivity),
    Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_pos.ne']
  ring

/-- Identidad a orden finito que exhibe las dos contribuciones del resto de Stirling. -/
private theorem identidad_timashov {n : ℕ} (hn : 2≤n) :
    Real.log (Real.exp (1/12)*Rprima (n-1) n/normalizacionTimashov n) =
      (25/12-Real.log (Real.pi*Real.sqrt (2*Real.pi)))+
      (((n:ℝ)-1)^2/2*Real.log (1-1/(n:ℝ))-(-(n:ℝ)/2+3/4))+
      (3*(n:ℝ)-2)*restoStirlingTorre n-restoStirlingTorre (n^2)-
      1/(6*(n:ℝ))-1/(12*(n:ℝ)^2) := by
  have hn' : 0<n := by omega
  have hn1 : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  have hp : 0<1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one hn0).mpr hn1)
  rw [Real.log_div (mul_pos (Real.exp_pos _) (Rprima_pos _ _ (Nat.sub_le ..) hn)).ne' (timashov_pos hn').ne',
    Real.log_mul (Real.exp_pos _).ne' (Rprima_pos _ _ (Nat.sub_le ..) hn).ne',Real.log_exp,
    Rprima_penultima hn,Real.log_mul (by positivity) (Real.rpow_pos_of_pos hp _).ne',
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_rpow hp,log_timashov hn',
    stirling_timashov hn',stirling_timashov (pow_pos hn' 2),constante_timashov]
  push_cast
  rw [Real.log_pow]
  field_simp
  ring

private theorem limites_resto_timashov :
    Tendsto (fun n : ℕ => (n:ℝ)*restoStirlingTorre n) atTop (𝓝 0) ∧
    Tendsto restoStirlingTorre atTop (𝓝 0) := by
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹^2/360) atTop (𝓝 0) := by
    simpa using (hinv.pow 2).div_const 360
  have hnr : Tendsto (fun n : ℕ => (n:ℝ)*restoStirlingTorre n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0<n := by omega
    have h : 0<(n:ℝ) := by exact_mod_cast hp
    obtain ⟨ha,hb⟩ := resto_stirling_torre hp
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos h,abs_of_nonpos hb]
    calc
      _ ≤ (n:ℝ)*(1/(360*(n:ℝ)^3)) := mul_le_mul_of_nonneg_left (by linarith) h.le
      _ = _ := by field_simp
  refine ⟨hnr,?_⟩
  have h := hnr.mul hinv
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  change (n:ℝ)*restoStirlingTorre n*(n:ℝ)⁻¹=_
  field_simp

/-- Comparación de las normalizaciones en escala logarítmica [cuadrado_b.tex:53–64]. -/
theorem limite_log_timashov :
    Tendsto (fun n : ℕ => Real.log (Real.exp (1/12)*Rprima (n-1) n/normalizacionTimashov n))
      atTop (𝓝 (25/12-Real.log (Real.pi*Real.sqrt (2*Real.pi)))) := by
  obtain ⟨hnr,hr⟩ := limites_resto_timashov
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsquare : Tendsto (fun n : ℕ => n^2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro k
    exact ⟨k,fun n hn => hn.trans (by nlinarith [Nat.zero_le (n-1)])⟩
  have hh := (((((tendsto_const_nhds (x:=25/12-Real.log (Real.pi*Real.sqrt (2*Real.pi)))).add
    limite_log_escalas).add ((hnr.const_mul 3).sub (hr.const_mul 2))).sub (hr.comp hsquare)).sub
    (hinv.div_const 6)).sub ((hinv.pow 2).div_const 12)
  simp only [add_zero,mul_zero,sub_zero,zero_pow (by decide : 2≠0),zero_div] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [identidad_timashov hn]
  change _+_+(3*((n:ℝ)*restoStirlingTorre n)-2*restoStirlingTorre n)-restoStirlingTorre (n^2)-
    (n:ℝ)⁻¹/6-((n:ℝ)⁻¹)^2/12=_
  ring

/-- El cociente ordinario converge al factor exp(25/12)/(π√(2π)). -/
theorem limite_cociente_timashov :
    Tendsto (fun n : ℕ => Real.exp (1/12)*Rprima (n-1) n/normalizacionTimashov n)
      atTop (𝓝 (Real.exp (25/12)/(Real.pi*Real.sqrt (2*Real.pi)))) := by
  have hh := (Real.continuous_exp.tendsto _).comp limite_log_timashov
  rw [Real.exp_sub,Real.exp_log (by positivity)] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact Real.exp_log (div_pos (mul_pos (Real.exp_pos _) (Rprima_pos _ _ (Nat.sub_le ..) hn))
    (timashov_pos (by omega)))

end Erdos725.Articulo2
