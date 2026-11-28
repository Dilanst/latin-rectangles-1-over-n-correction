import Erdos725Articulo2.BloquesGreenBorradoF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

variable {m n : ℕ}

noncomputable def radioWardF2 : ℝ := (2:ℝ)^(-(4:ℝ)⁻¹)
noncomputable def gammaWardF2 : ℝ := (1-radioWardF2^2)⁻¹

theorem radioWard_rangoF2 : 0 ≤ radioWardF2 ∧ radioWardF2 < 1 :=
  ⟨Real.rpow_nonneg (by norm_num) _, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)⟩

theorem control_green_borradoF2 {c : ℝ} (hc : c<1) (hN : 40/(1-c)^2 ≤ n) (hm : m<n)
    (hmn : (m:ℝ)+1 ≤ c*n) (R : Rect (m+1) n) (hR : EsBueno c R.val) (r : Fin (m+1)) :
    let b := Centrada (borrar r R)
    MascaraRegularClase (Residual (borrar r R)) (n-m) (1/(1-c)) (1-radioWardF2) ∧
      ‖b‖<1 ∧ 0 ≤ CoefResidual.Gamma b ∧ CoefResidual.Gamma b ≤ gammaWardF2 := by
  intro b
  obtain ⟨hr0,hr⟩ := radioWard_rangoF2
  have hcl := clase_buena_quitar_fila hc hN hmn (mem_filter.mp R.property).2 hR r
  have hb : ‖b‖ ≤ radioWardF2 := hcl.2.1
  have hlat : EsLatino (borrar r R) := ((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1
  have hd : 0<(n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hm)
  have hΓ : 0<1-radioWardF2^2 := by nlinarith [mul_pos (sub_pos.mpr hr) (show 0<1+radioWardF2 by linarith)]
  refine ⟨⟨residual_fila hlat,residual_columna hlat,?_,?_⟩,hb.trans_lt hr,(CoefResidual.gamma_pos _ (hb.trans_lt hr)).le,?_⟩
  · rw [Nat.cast_sub hm.le]
    exact (div_le_div_iff₀ hd (sub_pos.mpr hc)).mpr (by linarith)
  · rw [Nat.cast_sub hm.le,sub_sub_cancel]; exact hb
  · exact inv_anti₀ hΓ (by linarith [pow_le_pow_left₀ (norm_nonneg _) hb 2])

noncomputable def indicadorBuenoF2 (c : ℝ) (R : Rect m n) : ℝ := if EsBueno c R.val then 1 else 0

/-- Energías agregadas de los tres bloques de Green en el suceso bueno del rectángulo completo. -/
theorem energias_bloques_greenF2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n → ∀ r : Fin (m+1),
    let b (R : Rect (m+1) n) := Centrada (borrar r R)
    let E (x : Rect (m+1) n → Matrix (Fin n) (Fin n) ℝ) :=
      mediaRect (fun R => indicadorBuenoF2 c R * ∑ i, ∑ j, (x R i j)^2)
    E (fun R => CoefResidual.Izq (b R)) ≤ C/(n:ℝ) ∧
    E (fun R => CoefResidual.Der (b R)) ≤ C/(n:ℝ) ∧
    E (fun R => CoefResidual.Q (b R)) ≤ C/(n:ℝ)^2 := by
  obtain ⟨N,T,hT,ht⟩ := traza_cubica_borradaF2 hc0 hc
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (40/(1-c)^2)
  let M := 1/(1-c)
  have hM : 0 ≤ M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  let K := M^2+10*M^4
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨N+N₀+1,gammaWardF2^2*(K+T),by positivity,?_⟩
  intro n m hn hm hmc r b E
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ht' := hN₀.trans (show (N₀:ℝ) ≤ n by exact_mod_cast (show N₀≤n by omega))
  have hcn : c*(n:ℝ) < n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hmn : m<n := by exact_mod_cast (show (m:ℝ)<n by linarith)
  let eps (R : Rect (m+1) n) := CoefResidual.Eps (b R)
  let tr3 (R : Rect (m+1) n) := ((CoefResidual.B (b R))^3).trace
  have hnn (R) : 0≤eps R := ((gram_semidefinida (b R)).pow 2).trace_nonneg
  have htn (R) : 0≤tr3 R := ((gram_semidefinida (b R)).pow 3).trace_nonneg
  have h2 : mediaRect eps ≤ K/n := epsilon_borradaF2 hc0 hc hm hmc r
  have h3 : mediaRect tr3 ≤ T/(n:ℝ)^2 := (le_abs_self _).trans (ht n m (by omega) hm hmc r)
  have aux (x : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      (v : Rect (m+1) n → ℝ) (hv : ∀ R,0≤v R)
      (hx : ∀ R, ‖b R‖<1 → (∑ i, ∑ j,(x (b R) i j)^2) ≤ (CoefResidual.Gamma (b R))^2 * v R) :
      E (fun R => x (b R)) ≤ gammaWardF2^2*mediaRect v := by
    rw [← mediaRect_escalarF2]
    apply mediaRect_monoF2
    intro R
    by_cases hb : EsBueno c R.val
    · simp only [indicadorBuenoF2,hb,if_true,one_mul]
      obtain ⟨_,hr,hg,hG⟩ := control_green_borradoF2 hc ht' hmn hmc R hb r
      exact (hx R hr).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg hG 2) (hv R))
    · simp only [indicadorBuenoF2,hb,if_false,zero_mul]
      exact mul_nonneg (sq_nonneg _) (hv R)
  have u := aux CoefResidual.Izq eps hnn (fun R => frob_izq_le_F2 (b R))
  have v := aux CoefResidual.Der eps hnn (fun R => CoefResidual.suma_Der_cuadrado (b R))
  have w := aux CoefResidual.Q tr3 htn (fun R hr => by
    simpa only [Fintype.sum_prod_type] using norma_Q_traza_cubicaF2 (b R) hr)
  have he : gammaWardF2^2*mediaRect eps ≤ gammaWardF2^2*(K+T)/n := by
    rw [mul_div_assoc]; gcongr; exact h2.trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
  have ht3 : gammaWardF2^2*mediaRect tr3 ≤ gammaWardF2^2*(K+T)/(n:ℝ)^2 := by
    rw [mul_div_assoc]; gcongr; exact h3.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  exact ⟨u.trans he,v.trans he,w.trans ht3⟩

end Erdos725.Articulo2
