import Erdos725Articulo2.ApFinal
import Erdos725Articulo2.SublinealSinHipotesis

open Finset Erdos725.Articulo1
namespace Erdos725.Articulo2

private theorem suma_uno_lineal (k : ℕ) : (∑ m∈range k,(m:ℝ))=k*((k:ℝ)-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

private theorem resto_suma_psi_cuarto {k n : ℕ} (hn : 0<n) (hk : 4*k≤n) :
    |sumaPsi n k+(k:ℝ)*((k:ℝ)-1)/(12*(n:ℝ)^2)|≤(k:ℝ)^4/(n:ℝ)^4 := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  let x (m : ℕ) := (m:ℝ)/n
  let q (m : ℕ) := (psi (x m)+x m/6)/n
  have hsum : (∑ m∈range k,q m)=sumaPsi n k+(k:ℝ)*((k:ℝ)-1)/(12*(n:ℝ)^2) := by
    have hdiv (m : ℕ) : q m=psi (x m)/n+((m:ℝ)/(6*(n:ℝ)^2)) := by dsimp [q,x]; ring
    simp only [hdiv,sum_add_distrib]
    change sumaPsi n k + _ = sumaPsi n k + _
    congr 1
    rw [←sum_div,suma_uno_lineal]; ring
  have hpt (m : ℕ) (hm : m∈range k) : |q m|≤(k:ℝ)^3/(n:ℝ)^4 := by
    have hmk : (m:ℝ)≤k := by exact_mod_cast (mem_range.mp hm).le
    have hK : 4*(k:ℝ)≤n := by exact_mod_cast hk
    have h0 : 0≤x m := by dsimp [x]; positivity
    have h1 : x m≤1/4 := (div_le_iff₀ hn0).mpr (by linarith)
    have hd : 0<1-x m := by linarith
    have hp : psi (x m)+x m/6=(x m)^3/(6*(1-x m)^2) := by
      dsimp only [psi,f0,gg]; field_simp; ring
    have he : (x m)^3/(6*(1-x m)^2)≤(x m)^3 := by
      rw [div_le_iff₀ (by positivity)]
      apply le_mul_of_one_le_right (by positivity)
      nlinarith [mul_nonneg (show 0≤1/4-x m by linarith) (show 0≤7/4-x m by linarith)]
    have hmn : (x m)^3≤((k:ℝ)/n)^3 :=
      pow_le_pow_left₀ h0 (div_le_div_of_nonneg_right hmk hn0.le) _
    dsimp only [q]; rw [hp,abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (he.trans hmn) hn0.le).trans_eq (by ring)
  rw [←hsum]
  exact ((abs_sum_le_sum_abs ..).trans (sum_le_sum hpt)).trans_eq (by simp; ring)

theorem cota_unificada : ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n k : ℕ, N≤n → 1≤k → 4*k≤n →
    |Real.log ((L k n:ℝ)/Atilde k n)-sumaPsi n k| ≤ C*min ((k:ℝ)/n^2) ((k:ℝ)^3/(n:ℝ)^3) := by
  obtain ⟨NA,A,hA,H⟩ := teoremaAp_final (1/4) (by norm_num) (by norm_num)
  obtain ⟨NB,B,hB,J⟩ := teoremaSp_final.1
  let C := max A (B+1)
  have hC : 0≤C := hA.trans (le_max_left ..)
  refine ⟨max NA NB,C,hC,?_⟩
  intro n k hn hk hkn
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hkn' : 4*(k:ℝ)≤n := by exact_mod_cast hkn
  have ht := (H n k (by omega) hk (by linarith)).1
  have hj := J n k (by omega) hk hkn
  have hq := resto_suma_psi_cuarto (by omega : 0<n) hkn
  let T := (k:ℝ)*((k:ℝ)-1)/(12*(n:ℝ)^2)
  have hO : (k:ℝ)^4/(n:ℝ)^4 ≤ (k:ℝ)^3/(n:ℝ)^3 := by
    rw [←div_pow,←div_pow]
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one hN).mpr (by linarith)) (by decide)
  have hdiff := abs_sub_le (Real.log ((L k n:ℝ)/Atilde k n)) (-T) (sumaPsi n k)
  rw [sub_neg_eq_add,abs_sub_comm (-T),sub_neg_eq_add] at hdiff
  rw [mul_min_of_nonneg _ _ hC]
  refine le_min (ht.trans ?_) ((hdiff.trans (add_le_add hj (hq.trans hO))).trans ?_)
  · calc _ = A*((k:ℝ)/n^2) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  · calc _ = (B+1)*((k:ℝ)^3/(n:ℝ)^3) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end Erdos725.Articulo2
