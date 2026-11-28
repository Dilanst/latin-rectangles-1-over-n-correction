import Erdos725Articulo2.NormalizacionFina

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

theorem escala_dos_ordenes {c : ℝ} (hc : c<1) :
    ∃ C : ℝ, 0≤C ∧ ∀ n k : ℕ, 2 ≤ n → (k:ℝ) ≤ c*n →
      |Real.log (Atilde k n/Rprima k n)+sumaFilaDos n k -
        (k:ℝ)/(12*(n:ℝ))-(k:ℝ)/(12*(n:ℝ)^2)| ≤ C*k/(n:ℝ)^3 := by
  let M := max 1 (1/(1-c))
  have hM : 1≤M := le_max_left _ _
  have hM0 : 0≤M := by linarith
  have hMb : 1≤M*(1-c) := (div_le_iff₀ (sub_pos.mpr hc)).mp (le_max_right _ _)
  let C := 2*M^4+M^3+M^2+2
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n k hn hk
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hkc : k<n := by exact_mod_cast hk.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0] : c*n < (n:ℝ))
  rw [escala_suma_exacta n k hn hkc.le]
  unfold sumaFilaDos
  let f := fun i : ℕ => aporteEscala n i + (psi ((i:ℝ)/n)/n+psiUno ((i:ℝ)/n)/(n:ℝ)^2) -
    1/(12*(n:ℝ)) - 1/(12*(n:ℝ)^2)
  have heq : (∑ i ∈ range k, f i) =
      (∑ i ∈ range k, aporteEscala n i) +
      (∑ i ∈ range k, (psi ((i:ℝ)/n)/n+psiUno ((i:ℝ)/n)/(n:ℝ)^2)) - k/(12*(n:ℝ)) - k/(12*(n:ℝ)^2) := by
    simp [f,sum_sub_distrib,sum_add_distrib]; ring
  rw [← heq]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i ∈ range k, C/(n:ℝ)^3 := by
      apply sum_le_sum
      intro i hi
      have hil := mem_range.mp hi
      have hi' : (i:ℝ) ≤ k := by exact_mod_cast hil.le
      have hg : (i:ℝ)/n<1 := (div_lt_one hn0).mpr (by exact_mod_cast (show i<n by omega))
      have hd : (1-c)*n ≤ (n:ℝ)-i := by linarith
      have hcond : (n:ℝ) ≤ M*((n:ℝ)-i) := by
        nlinarith only [mul_le_mul_of_nonneg_left hd hM0,mul_le_mul_of_nonneg_right hMb hn0.le]
      have h0 := alpha_add_psi hg
      have h1 := alphaUno_add_psiUno hg
      have hrep : f i = aporteEscala n i-alpha ((i:ℝ)/n)/n-alphaUno ((i:ℝ)/n)/(n:ℝ)^2 := by
        dsimp [f]
        rw [show psi ((i:ℝ)/n) = 1/12-alpha ((i:ℝ)/n) by linarith,
          show psiUno ((i:ℝ)/n)=1/12-alphaUno ((i:ℝ)/n) by linarith]
        ring
      rw [hrep]
      exact escala_error_fila n i hn (by omega) hM hcond
    _ = _ := by simp; ring

/-- Las dos conclusiones de B a partir del mismo control uniforme por fila [fila_b.tex:25–39]. -/
theorem B_de_cota_fila
    (h : ∀ c : ℝ, 0<c → c<1 → ∃ N : ℕ, ∃ A : ℝ, 0≤A ∧ ∀ n m : ℕ,
      N ≤ n → 2 ≤ n → (m:ℝ) ≤ c*n →
      |Real.log (mediaLat m n (fun R => Real.exp (Yfila R))) -
        (psi ((m:ℝ)/n)/n+psiUno ((m:ℝ)/n)/(n:ℝ)^2)| ≤ A/(n:ℝ)^((5:ℝ)/2)) : TeoremaB := by
  intro c hc0 hc
  obtain ⟨N,A,hA,hh⟩ := h c hc0 hc
  obtain ⟨T,hT,hscale⟩ := escala_dos_ordenes hc
  refine ⟨max 2 N,A+T+1,by positivity,?_⟩
  intro n k hn _ hk
  have hn2 := (le_max_left _ _).trans hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn2
  have hd : 0<(n:ℝ)-1 := by linarith
  have hkn : k≤n := by exact_mod_cast hk.trans (by nlinarith [mul_pos (sub_pos.mpr hc) hn0] : c*n ≤ (n:ℝ))
  have hpow : (n:ℝ)^((5:ℝ)/2) ≤ (n:ℝ)^3 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  let s := sumaFilaDos n k
  have hS : |Real.log ((L k n:ℝ)/Atilde k n)-s| ≤ A*k/(n:ℝ)^((5:ℝ)/2) :=
    suma_de_error_filas ((5:ℝ)/2) _ hc hh ((le_max_right _ _).trans hn) hn2 hk
  have hs := hscale n k hn2 hk
  have hfix : |(k:ℝ)/(12*n)+k/(12*(n:ℝ)^2)-k/(12*((n:ℝ)-1))| ≤ k/(n:ℝ)^3 := by
    rw [show (k:ℝ)/(12*n)+k/(12*(n:ℝ)^2)-k/(12*((n:ℝ)-1)) = -(k/(12*(n:ℝ)^2*((n:ℝ)-1))) by
      field_simp; ring,abs_neg,abs_of_nonneg (by positivity)]
    gcongr
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (show 0≤11*(n:ℝ)-12 by linarith)]
  have hl : 0 < (L k n:ℝ) := by exact_mod_cast L_pos k n hkn
  have ha := Atilde_pos k n hkn hn2
  have hr := Rprima_pos k n hkn hn2
  let e := Real.log ((L k n:ℝ)/Rprima k n)-k/(12*((n:ℝ)-1))
  have he : |e| ≤ (A+T+1)*k/(n:ℝ)^((5:ℝ)/2) := by
    have id1 : e = (Real.log ((L k n:ℝ)/Atilde k n)-s) +
        (Real.log (Atilde k n/Rprima k n)+s-k/(12*n)-k/(12*(n:ℝ)^2))+
        (k/(12*n)+k/(12*(n:ℝ)^2)-k/(12*((n:ℝ)-1))) := by
      dsimp only [e]
      rw [Real.log_div hl.ne' hr.ne',Real.log_div hl.ne' ha.ne',Real.log_div ha.ne' hr.ne']
      ring
    rw [id1]
    apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
    have ht := div_le_div_of_nonneg_left (mul_nonneg hT (Nat.cast_nonneg k))
      (Real.rpow_pos_of_pos hn0 _) hpow
    have hu := div_le_div_of_nonneg_left (Nat.cast_nonneg k) (Real.rpow_pos_of_pos hn0 _) hpow
    exact (add_le_add (add_le_add hS (hs.trans ht)) (hfix.trans hu)).trans_eq (by ring)
  refine ⟨hS.trans (by gcongr; linarith),e,he,?_⟩
  rw [show k/(12*((n:ℝ)-1))+e=Real.log ((L k n:ℝ)/Rprima k n) by dsimp [e]; ring,
    Real.exp_log (div_pos hl hr)]
  field_simp

end Erdos725.Articulo2
