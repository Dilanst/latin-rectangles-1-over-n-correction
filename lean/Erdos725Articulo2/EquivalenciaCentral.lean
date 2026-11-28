import Erdos725Articulo2.CuadradoFino
import Erdos725Articulo2.MediasCentrales
import Erdos725Articulo1.ResultadosFinales

open Filter Topology Erdos725.Articulo1

namespace Erdos725.Articulo2

private theorem log_cero_iff {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 < u n) :
    Tendsto (fun n => Real.log (u n)) atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 1) := by
  constructor
  · intro h
    have hh := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at hh
    exact hh.congr' (hu.mono fun n hn => Real.exp_log hn)
  · intro h
    simpa using (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp h

private theorem residuo_y_Q (hA : CorolarioHM_a) (hCM : HipCMCentral) :
    Tendsto (fun n => residuoCuadrado n - Real.log (qCentral n)) atTop (𝓝 0) := by
  obtain ⟨h₁,h₂⟩ := mitades_de_HM hA
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Tendsto corcheteCuadrado atTop (𝓝 0) := by
    have hraw := (limite_corchete_fino.sub_const (1/6:ℝ)).mul hinv
    rw [mul_zero] at hraw
    apply hraw.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    change (_-1/6)*(n:ℝ)⁻¹ = corcheteCuadrado n
    unfold corcheteCuadrado
    field_simp
    ring
  have htot := (((h₁.add h₂).sub hCM).add hc)
  simp only [add_zero, sub_zero] at htot
  apply htot.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h0 : 0 < mitad n := by dsimp [mitad]; omega
  have hlt : mitad n < n := by dsimp [mitad]; omega
  rw [residuoCuadrado_descomposicion h0 hlt]
  change _ = (Real.log (qCentral n)+_+_-_+_) - Real.log (qCentral n)
  ring

private theorem normalizaciones_equivalentes
    (h : Tendsto residuoCuadrado atTop (𝓝 0)) : Sq := by
  let u (n : ℕ) := (L n n : ℝ)/(Real.exp (1/12)*Rprima (n-1) n)
  let v (n : ℕ) := (L n n : ℝ) / (((n.factorial:ℝ)^(3*n)/((n^2).factorial:ℝ))*
    Real.exp (-(n:ℝ)/2+5/6))
  have hL (n : ℕ) : 0 < (L n n:ℝ) := by exact_mod_cast L_pos n n le_rfl
  have hF (n : ℕ) : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hu : Tendsto (fun n => Real.log (u n)) atTop (𝓝 0) := h.congr' (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact residuoCuadrado_eq_log hn)
  have huv := hu.add limite_log_escalas
  rw [add_zero] at huv
  have hv : Tendsto (fun n => Real.log (v n)) atTop (𝓝 0) := by
    apply huv.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hb : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hn')
    have ht : 0 < (n.factorial:ℝ)^(3*n)/((n^2).factorial:ℝ) := by positivity
    change Real.log (u n) + _ = Real.log (v n)
    dsimp [u,v]
    rw [Rprima_penultima hn, Real.log_div (hL n).ne' (by positivity),
      Real.log_div (hL n).ne' (by positivity), Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_mul ht.ne' (Real.rpow_pos_of_pos hb _).ne', Real.log_mul ht.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, Real.log_rpow hb]
    ring
  refine ⟨(log_cero_iff ?_).mp hu,(log_cero_iff ?_).mp hv⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_pos (hL n) (mul_pos (Real.exp_pos _) (Rprima_pos _ _ (Nat.sub_le ..) hn))
  · exact Filter.Eventually.of_forall (fun n => div_pos (hL n) (mul_pos (div_pos (pow_pos (hF n) _) (hF _)) (Real.exp_pos _)))

theorem equivalencia_central : ObjetivoC := by
  intro hA hCM
  have hd := residuo_y_Q hA hCM
  have hp : ∀ᶠ n in atTop, 0 < qCentral n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    unfold qCentral
    rw [identidades_corte.2.2 (mitad n) n (by dsimp [mitad]; omega)]
    have hL (k : ℕ) (hk : k≤n) : 0 < (L k n:ℝ) := by exact_mod_cast L_pos _ _ hk
    have hm : mitad n ≤ n := by dsimp [mitad]; omega
    have hs : 0 < (numeroSoportes (mitad n) n:ℝ) := by exact_mod_cast numeroSoportes_pos hm
    exact div_pos (mul_pos (hL _ le_rfl) hs) (mul_pos (hL _ (Nat.sub_le ..)) (hL _ hm))
  constructor
  · intro h
    have hsum := hd.add ((log_cero_iff hp).mpr h)
    simp only [add_zero] at hsum
    exact normalizaciones_equivalentes (hsum.congr (fun n => sub_add_cancel _ _))
  · intro h
    let u (n : ℕ) := (L n n : ℝ)/(Real.exp (1/12)*Rprima (n-1) n)
    have hu : Tendsto u atTop (𝓝 1) := h.1
    have hlog : Tendsto (fun n => Real.log (u n)) atTop (𝓝 0) := by
      simpa using (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hu
    have hr : Tendsto residuoCuadrado atTop (𝓝 0) := hlog.congr' (by
      filter_upwards [eventually_ge_atTop 2] with n hn
      exact (residuoCuadrado_eq_log hn).symm)
    apply (log_cero_iff hp).mp
    have hsub := hr.sub hd
    rw [sub_zero] at hsub
    exact hsub.congr (fun n => sub_sub_cancel _ _)

theorem equivalencia_de_CM (h : HipCMCentral) : TeoremaC :=
  equivalencia_central corolarioHM_final.1 h

end Erdos725.Articulo2
