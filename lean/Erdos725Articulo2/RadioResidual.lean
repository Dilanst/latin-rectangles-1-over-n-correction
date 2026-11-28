import Erdos725Articulo2.Lineal
import Erdos725Articulo1.ReduccionSublineal
import Erdos725Articulo1.Lestrella

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

theorem radio_residual_exacto {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)}
    (hσ : EsLatino σ) (hm : m < n) : radioLineas (Normalizada σ) = 2*(m:ℝ)/n := by
  have hn : 0 < n := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hm)
  have hg : 0 ≤ Razon m n := div_nonneg (by positivity) hd.le
  have entry (i j : Fin n) : |Normalizada σ i j - U n i j| =
      Razon m n/n + (1/(n:ℝ)-Razon m n/n)*Ocupada σ i j := by
    change |Centrada σ i j| = _
    rw [centrada_entrada hm]
    by_cases h : j ∈ Simbolos σ i
    · simp [Ocupada, h, abs_div, abs_of_pos hn']
    · simp [Ocupada, h, abs_of_nonneg (div_nonneg hg hn'.le)]
  have alg : (n:ℝ)*(Razon m n/n)+(1/(n:ℝ)-Razon m n/n)*m = 2*m/n := by
    unfold Razon
    field_simp
    ring
  unfold radioLineas
  simp_rw [entry, sum_add_distrib, ← mul_sum, suma_ocupada_fila hσ, suma_ocupada_columna hσ]
  simpa using alg

theorem resto_estatico_residual (hL : HipLestrellaCero) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → 4*m ≤ n →
    ∀ σ : Fin m → Equiv.Perm (Fin n), EsLatino σ →
      |calE (Normalizada σ) - fe (Normalizada σ)/n| ≤ C*m/(n:ℝ)^3 := by
  obtain ⟨N,D,hD,hsmall⟩ := hL (4/3) (by norm_num)
  obtain ⟨N',C,hlarge⟩ := lestrella (4/3) (2/3) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max N N', 2*D+8*|C|, by positivity, ?_⟩
  intro n m hn hm h4 σ hσ
  have hmn : m < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h4' : 4*(m:ℝ) ≤ n := by exact_mod_cast h4
  have hentry (i j : Fin n) : Normalizada σ i j ≤ (4/3)/n := by
    convert normalizada_cota_entrada (σ:=σ) (c:=1/4) (by norm_num) (by linarith) hmn i j using 1; norm_num
  have hds := normalizada_biestocastica hσ hmn
  by_cases h8 : 8*m ≤ n
  · have h8' : 8*(m:ℝ) ≤ n := by exact_mod_cast h8
    have hrad := radio_residual_exacto hσ hmn
    have h := hsmall n ((le_max_left _ _).trans hn) _ hds hentry
      (by rw [hrad]; gcongr; linarith)
      (by rw [hrad]; apply (div_le_iff₀ hn').mpr; linarith)
    rw [hrad] at h
    apply h.trans
    apply (le_div_iff₀ (by positivity)).mpr
    field_simp
    nlinarith [mul_nonneg (abs_nonneg C) (Nat.cast_nonneg m)]
  · have h8' : (n:ℝ) ≤ 8*m := by exact_mod_cast (show n ≤ 8*m by omega)
    have hg : Razon m n ≤ 1/3 := by
      unfold Razon
      apply (div_le_iff₀ (sub_pos.mpr (show (m:ℝ)<n by exact_mod_cast hmn))).mpr
      linarith
    have hopp : ‖Normalizada σ-U n‖ ≤ 1-(2:ℝ)/3 := by
      change ‖Centrada σ‖ ≤ _
      linarith [(norma_centrada_le_razon hσ hmn).trans hg]
    have h := hlarge n ((le_max_right _ _).trans hn) _ hds hentry hopp
    apply h.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : C*(n:ℝ) ≤ (2*D+8*|C|)*m := calc
      _ ≤ |C| *n := by gcongr; exact le_abs_self C
      _ ≤ |C| *(8*m) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hD (Nat.cast_nonneg m)]
    nlinarith [mul_le_mul_of_nonneg_right hmul (sq_nonneg (n:ℝ))]

end Erdos725.Articulo2
