import Erdos725Articulo1.AplicacionesLi

open Finset MeasureTheory Set Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2

variable {S : Type*} [Fintype S]

private noncomputable def integrandoUmbral (w z : ℝ) : ℝ → ℝ :=
  (Ioc 0 |z|).indicator (fun t => (6 * w) * t ^ 5)

private theorem integrable_umbral (w z : ℝ) : Integrable (integrandoUmbral w z) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact (show Continuous (fun t : ℝ => (6 * w) * t ^ 5) by fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

private theorem integral_umbral (w z : ℝ) :
    ∫ t in Ioi 0, integrandoUmbral w z t = w * z ^ 6 := by
  unfold integrandoUmbral
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (fun _ h => h.1),
    ← intervalIntegral.integral_of_le (abs_nonneg z), intervalIntegral.integral_const_mul,
    integral_pow]
  norm_num [Even.pow_abs (by decide : Even 6)]
  ring

private theorem sexto_como_suma_integral (p Z : S → ℝ) :
    (∑ x, p x * Z x ^ 6) = ∫ t in Ioi 0, ∑ x, integrandoUmbral (p x) (Z x) t := by
  rw [integral_finset_sum univ (fun x _ => (integrable_umbral (p x) (Z x)).integrableOn)]
  simp only [integral_umbral]

private theorem suma_integrandos (p Z : S → ℝ) (t : ℝ) (ht : 0 < t) :
    (∑ x, integrandoUmbral (p x) (Z x) t) = 6 * t ^ 5 * ∑ x, if t ≤ |Z x| then p x else 0 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : t ≤ |Z x|
  · simp [integrandoUmbral, Set.indicator, ht, h]
    ring
  · simp [integrandoUmbral, Set.indicator, h]

/-- Identidad exacta del sexto momento en términos de las probabilidades de cola. -/
theorem sexto_como_integral (p Z : S → ℝ) :
    (∑ x, p x * Z x ^ 6) = ∫ t in Ioi 0, 6 * t ^ 5 * ∑ x, if t ≤ |Z x| then p x else 0 := by
  rw [sexto_como_suma_integral]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => suma_integrandos p Z t ht)

/-- Integración de una cota bilateral gaussiana en una ley finita [Proposición 4.3(a)]. -/
theorem sexto_de_cola (p Z : S → ℝ) (a : ℝ) (ha : 0 < a)
    (hc : ∀ t : ℝ, 0 ≤ t → (∑ x, if t ≤ |Z x| then p x else 0) ≤ 2 * Real.exp (-a * t ^ 2)) :
    (∑ x, p x * Z x ^ 6) ≤ 12 / a ^ 3 := by
  have hpoly (x : ℝ) : x ^ (5 : ℝ) = x ^ (5 : ℕ) := by exact_mod_cast Real.rpow_natCast x 5
  have hint : IntegrableOn (fun t : ℝ => 12 * (t ^ 5 * Real.exp (-a * t ^ 2))) (Ioi 0) := by
    apply Integrable.const_mul
    simpa only [hpoly] using integrableOn_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 5)
  have hgauss : (∫ t in Ioi 0, 12 * (t ^ 5 * Real.exp (-a * t ^ 2))) = 12 / a ^ 3 := by
    rw [integral_const_mul]
    have h := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (-1 : ℝ) < 5) ha
    norm_num [hpoly, Real.rpow_two, Real.rpow_neg ha.le, Real.Gamma_nat_eq_factorial] at h
    simp only [neg_mul, h]
    ring
  rw [sexto_como_suma_integral, ← hgauss]
  apply setIntegral_mono_on (integrable_finset_sum _ (fun x _ =>
    (integrable_umbral (p x) (Z x)).integrableOn)) hint measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  rw [suma_integrandos p Z t ht]
  have h := mul_le_mul_of_nonneg_left (hc t ht.le) (show 0 ≤ 6 * t ^ 5 by positivity)
  linarith only [h]


theorem sexto_codigo_uniforme {m n : ℕ} (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hn : m<n) :
    mediaLat m n (fun R => ((Codigo R i j : ℝ)-m*((m:ℝ)-1)/((n:ℝ)-1))^6) ≤
      12*(n:ℝ)^3 := by
  let z := fun R : ↥(Lat m n) => (Codigo R.val i j : ℝ)-m*((m:ℝ)-1)/((n:ℝ)-1)
  let p := fun _ : ↥(Lat m n) => 1/(L m n:ℝ)
  have hM : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hD : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hn)
  have hN : 0 < (n:ℝ)-1 := by linarith
  let a := ((n:ℝ)-1)/(m*((n:ℝ)-m))
  have ha : 0<a := div_pos hN (mul_pos (by linarith) hD)
  have h := sexto_de_cola p z a ha (by
    intro t ht
    have h0 := cola_codigo_uniforme i j hij hm hn t ht
    rw [media_subtipo, sum_div] at h0
    calc
      _ = _ := Finset.sum_congr rfl (fun R _ => (show (if t ≤ |z R| then p R else 0) =
          (if t ≤ |z R| then (1:ℝ) else 0)/L m n by split <;> simp [p]))
      _ ≤ _ := h0
      _ = _ := by dsimp [a]; ring_nf)
  rw [media_subtipo,sum_div]
  have id1 : (∑ x, p x*(z x)^6) = ∑ R : ↥(Lat m n), (z R)^6/L m n := by
    apply sum_congr rfl; intro R _; dsimp [p]; ring
  rw [id1] at h
  apply h.trans
  dsimp only [a]
  have hh : (m:ℝ)*((n:ℝ)-m)/((n:ℝ)-1) ≤ n := by
    apply (div_le_iff₀ hN).mpr
    exact mul_le_mul (by linarith) (by linarith) hD.le (Nat.cast_nonneg _)
  rw [show 12 / (((n:ℝ)-1)/(m*((n:ℝ)-m)))^3 =
    12*(m*((n:ℝ)-m)/((n:ℝ)-1))^3 by simp only [div_pow,div_div_eq_mul_div]; ring]
  gcongr

end Erdos725.Articulo2
