import Erdos725Articulo2.RadioResidual
import Erdos725Articulo2.Enunciados
import Erdos725Articulo1.Sublineal

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

private theorem integra_desplazamiento {m n : ℕ} (hmn : m ≤ n) (Y E : ↥(Lat m n) → ℝ) (a r : ℝ)
    (h : ∀ x, |Y x-a| ≤ 1/2 ∧ |Y x-a| ≤ E x+r) :
    |Real.log ((∑ x, Real.exp (Y x))/(L m n : ℝ)) - a| ≤
      2*((∑ x, E x)/(L m n : ℝ)+r) := by
  let w := 1/(L m n : ℝ)
  have hn : (0 : ℝ) < L m n := by exact_mod_cast L_pos _ _ hmn
  have hw : 0 < w := by dsimp [w]; positivity
  have hc : ∑ _x : ↥(Lat m n), w = 1 := by
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    change (L m n : ℝ) * (1/L m n) = 1
    field_simp
  have hlog := log_media_exp_acotada (fun _ => w) (fun x => Y x-a) (fun _ => hw.le) hc (fun x => (h x).1)
  have hY : 0 < (∑ x : ↥(Lat m n), Real.exp (Y x))/(L m n : ℝ) := by
    haveI : Nonempty ↥(Lat m n) := (Lat m n).card_pos.mp (L_pos _ _ hmn) |>.to_subtype
    positivity
  have hleft : (∑ x, w * Real.exp (Y x-a)) = ((∑ x, Real.exp (Y x))/(L m n : ℝ)) / Real.exp a := by
    simp only [Real.exp_sub, ← mul_sum, ← sum_div]
    dsimp [w]; ring
  rw [hleft, Real.log_div hY.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  apply hlog.trans
  gcongr 2 * ?_
  calc
    _ ≤ ∑ x, w * (E x + r) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x).2 hw.le
    _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hc, one_mul, ← mul_sum]; dsimp [w]; ring

private theorem suma_sublineal_fina {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n m : ℕ, N ≤ n → 4*m ≤ n → 0 < n →
      |Real.log (mediaLat m n (fun σ => Real.exp (Yfila σ))) - f0 ((m : ℝ)/n)/n| ≤
      C*(m : ℝ)^2/(n : ℝ)^3) : TeoremaSp := by
  have hu (n k : ℕ) (hn : max N 2 ≤ n) (_hk : 1 ≤ k) (h4 : 4*k ≤ n) :
      |Real.log ((L k n : ℝ)/Atilde k n)+(k:ℝ)*(k-1:ℝ)/(12*(n:ℝ)^2)| ≤
      (C+1)*(k:ℝ)^3/(n:ℝ)^3 := by
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    let r := Real.log ((L k n : ℝ)/Atilde k n)
    have hsum : |r-PhiN n k| ≤ C*(k:ℝ)^3/(n:ℝ)^3 := by
      dsimp [r]
      rw [log_L_div_Atilde_eq_suma_log_media k n hn2 (by omega), PhiN, sum_div, ← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _i ∈ range k, C*(k:ℝ)^2/(n:ℝ)^3 := by
          apply sum_le_sum
          intro i hi
          have hik := (mem_range.mp hi).le
          apply (h n i ((le_max_left _ _).trans hn) (by omega) (by omega)).trans
          have hik' : (i:ℝ) ≤ k := by exact_mod_cast hik
          gcongr
        _ = _ := by simp; ring
    calc
      _ = |(r-PhiN n k)+(PhiN n k+(k:ℝ)*(k-1:ℝ)/(12*(n:ℝ)^2))| := by dsimp [r]; ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ C*(k:ℝ)^3/(n:ℝ)^3+(k:ℝ)^3/(n:ℝ)^3 := add_le_add hsum (error_PhiN (by omega) h4)
      _ = _ := by ring
  refine ⟨⟨max N 2, C+1, by positivity, hu⟩, ?_⟩
  intro k hk
  refine ⟨max (max N 2) (4*k), (C+1)*(k:ℝ)^3, by positivity, ?_⟩
  intro n hn
  exact hu n k ((le_max_left _ _).trans hn) (by omega) ((le_max_right _ _).trans hn)

set_option maxHeartbeats 800000 in
private theorem filas_con_radio (hL : HipLestrellaCero) {D : ℝ} (_hD : 0 ≤ D)
    (hcoef : ∀ {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)}, EsLatino σ → 1 ≤ m → 4*m ≤ n →
      |fe (Normalizada σ)-f0 ((m:ℝ)/n)| ≤ D*(((Centrada σ)ᵀ*Centrada σ)^2).trace) : TeoremaSp := by
  obtain ⟨n0,C,hC0,hC⟩ := resto_estatico_residual hL
  obtain ⟨q,hq⟩ := exists_nat_ge (max (2*D) (4*|C|)+2)
  apply suma_sublineal_fina (N := max n0 q) (C := 48+2*|C|) (by positivity)
  intro n m hN hm4 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hqn : q ≤ n := le_trans (le_max_right _ _) hN
  have hqn' : (q:ℝ) ≤ n := by exact_mod_cast hqn
  have hC4 : 4*|C| ≤ n := by linarith [le_max_right (2*D) (4*|C|)]
  have hD2 : 2*D ≤ n := by linarith [le_max_left (2*D) (4*|C|)]
  have hmn : m < n := by omega
  by_cases hm : m = 0
  · subst m
    simp [media_exp_Yfila (show 0 < n from hn), L_cero, L_uno, factorD, f0, Nat.factorial_ne_zero]
  have hm' : 1 ≤ m := by omega
  let ε (x : ↥(Lat m n)) := (((Centrada x.val)ᵀ * Centrada x.val)^2).trace
  let a := f0 ((m:ℝ)/n)/n
  have h4 : 4*(m:ℝ) ≤ n := by exact_mod_cast hm4
  have hg : Razon m n ≤ 1/3 := by
    unfold Razon
    apply (div_le_iff₀ (sub_pos.mpr (show (m:ℝ) < n by exact_mod_cast hmn))).mpr
    linarith
  have hrow (x : ↥(Lat m n)) : |Yfila x.val-a| ≤ 1/2 ∧ |Yfila x.val-a| ≤ ε x + |C| *m/(n:ℝ)^3 := by
    have hx := (mem_filter.mp x.property).2
    have hb := (norma_centrada_le_razon hx hmn).trans hg
    have hw := cotas_W_traza hx hmn (by linarith : ‖Centrada x.val‖ < 1)
    change ε x/4 ≤ Wfila x.val ∧ Wfila x.val ≤ (1-‖Centrada x.val‖^2)⁻¹*ε x/4 ∧
      (Razon m n)^2/n ≤ ε x ∧ ε x ≤ ‖Centrada x.val‖^2*Razon m n at hw
    have he0 : 0 ≤ ε x := (by positivity : 0 ≤ (Razon m n)^2/n).trans hw.2.2.1
    have hb2 : ‖Centrada x.val‖^2 ≤ (1/3:ℝ)^2 := by gcongr
    have hinv : (1-‖Centrada x.val‖^2)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ (by nlinarith)]
      nlinarith
    have hW : |Wfila x.val| ≤ ε x/2 := by
      rw [abs_of_nonneg (by linarith [hw.1])]
      linarith [hw.2.1, mul_le_mul_of_nonneg_right hinv he0]
    have heTop : ε x ≤ 1/27 := calc
      _ ≤ _ := hw.2.2.2
      _ ≤ (1/3:ℝ)^2*(1/3) := mul_le_mul hb2 hg (div_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr (by exact_mod_cast hmn.le))) (by positivity)
      _ = _ := by norm_num
    let r := calE (Normalizada x.val)-fe (Normalizada x.val)/n
    have hr : |r| ≤ C*m/(n:ℝ)^3 := hC n m ((le_max_left _ _).trans hN) hm' hm4 x.val hx
    have heq : Yfila x.val = Wfila x.val + fe (Normalizada x.val)/n+r := by
      rw [Yfila_eq_W_calE hx hmn]; dsimp [r]; ring
    have hfc : |(fe (Normalizada x.val)-f0 ((m:ℝ)/n))/n| ≤ ε x/2 := by
      rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
      linarith [hcoef hx hm' hm4, mul_le_mul_of_nonneg_right hD2 he0]
    have ht : |Yfila x.val-a| ≤ ε x + |C| *m/(n:ℝ)^3 := calc
      _ = |(Wfila x.val + (fe (Normalizada x.val)-f0 ((m:ℝ)/n))/n)+r| := by rw [heq]; dsimp [a]; congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (|Wfila x.val| + |(fe (Normalizada x.val)-f0 ((m:ℝ)/n))/n|)+|r| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg hC0]; linarith
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hc : |C|/(n:ℝ)^2 ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg hn'.le (show 0 ≤ (n:ℝ)-1 by linarith)])
    have hcn : |C| *m/(n:ℝ)^3 ≤ |C|/(n:ℝ)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmle : (m:ℝ) ≤ n := by exact_mod_cast hmn.le
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmle (abs_nonneg C)) (sq_nonneg (n:ℝ))]
    exact ⟨ht.trans (by linarith), ht⟩
  have h := integra_desplazamiento hmn.le (fun x => Yfila x.val) ε a (|C| *m/(n:ℝ)^3) hrow
  dsimp only at h
  rw [← media_subtipo (m := m) (n := n) (fun σ => Real.exp (Yfila σ))] at h
  have he := media_epsilon_uniforme hm' hmn (by omega)
  rw [media_subtipo] at he
  change _ ≤ 24*(m:ℝ)^2/(n:ℝ)^3 at he
  change |Real.log _ - a| ≤ _ 
  apply h.trans
  change (∑ x, ε x)/(L m n : ℝ) ≤ _ at he
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
  calc
    _ ≤ 2*(24*(m:ℝ)^2/(n:ℝ)^3 + |C| *m/(n:ℝ)^3) := by gcongr
    _ ≤ _ := by
      rw [← add_div, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_nonneg (abs_nonneg C) (show 0 ≤ (m:ℝ)^2-m by nlinarith [mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hm1)])]

theorem sublineal_fina_condicional (hL : HipLestrellaCero) : TeoremaSp := by
  let c := (1/4 : ℝ)
  let r := (1/3 : ℝ)
  let g := c/(1-c)
  let D := CoefResidual.majC3 r g (g^2+2*g^3/(1-c))
  apply filas_con_radio hL (abs_nonneg D)
  intro m n σ hσ _ hm4
  have hm : m < n := by omega
  have hfour : 4*(m:ℝ) ≤ n := by exact_mod_cast hm4
  have hmc : (m:ℝ) ≤ c*n := by dsimp [c]; linarith
  have hg : Razon m n ≤ r := by
    unfold Razon
    apply (div_le_iff₀ (sub_pos.mpr (show (m:ℝ)<n by exact_mod_cast hm))).mpr
    dsimp [r]
    linarith
  have hn := (norma_centrada_le_razon hσ hm).trans hg
  have hr : ‖Centrada σ‖ < 1 := lt_of_le_of_lt hn (by norm_num [r])
  have hC := CoefResidual.cota_uniforme_C3 hm (c:=c) (r:=r) (by norm_num [c]) hmc (by norm_num [r]) hn
  have hε : 0 ≤ CoefResidual.Eps (Centrada σ) :=
    (div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)).trans (cotas_W_traza hσ hm hr).2.2.1
  exact (CoefResidual.cota_coeficiente hσ hm hr).trans
    (mul_le_mul_of_nonneg_right (hC.trans (le_abs_self D)) hε)

end Erdos725.Articulo2
