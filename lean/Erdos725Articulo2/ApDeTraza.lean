import Erdos725Articulo2.MediaFilaCuarto
import Erdos725Articulo2.SumasLineales

open Finset Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Media del corolario de ε a primer orden con el resto mejorado [momentos_d.tex:107–111]. -/
def MediaEpsilonOrdenDos : Prop :=
  ∀ c : ℝ, 0<c → c<1 → ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)≤c*n →
    |mediaLat m n (fun R => (((Centrada R)ᵀ*Centrada R)^2).trace) -
      2*(Razon m n)^2/n| ≤ C/(n:ℝ)^2

private theorem log_precision_dos {N q v C A : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hgrande : 2*C ≤ N) (hv : 0 ≤ v) (hv' : v ≤ A/N)
    (he : |q-1-v| ≤ C/N^2) :
    |Real.log q-v| ≤ (C+2*(C+A)^2)/N^2 := by
  have hn : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hden : N ≤ N^2 := by nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hN)]
  have h1 : C/N^2 ≤ C/N := div_le_div_of_nonneg_left hC hn hden
  have hhalf : C/N ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have hq : 1/2 ≤ q := by linarith
  have hq' : 0 < q := by linarith
  have hdev : |q-1| ≤ (C+A)/N := by rw [add_div]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hdev2 : (q-1)^2 ≤ ((C+A)/N)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdev
  have hlog : q-1-Real.log q ≤ 2*((C+A)/N)^2 := calc
    _ ≤ q-1-(1-q⁻¹) := sub_le_sub_left (Real.one_sub_inv_le_log_of_pos hq') _
    _ = (q-1)^2/q := by field_simp
    _ ≤ 2*(q-1)^2 := (div_le_iff₀ hq').mpr (by nlinarith [mul_nonneg (sq_nonneg (q-1)) (show 0 ≤ 2*q-1 by linarith)])
    _ ≤ _ := by linarith
  have hterm : 2*((C+A)/N)^2 = (2*(C+A)^2)/N^2 := by ring
  rw [add_div]
  have hpos : 0 ≤ (2*(C+A)^2)/N^2 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hq']⟩

theorem Ap_de_media_epsilon (hV : MediaEpsilonOrdenDos) : TeoremaAp := by
  apply Ap_de_filas
  intro c hc0 hc
  obtain ⟨nF,F,hF,hrow⟩ := media_exp_cuarto_F2 hc0 hc
  obtain ⟨nV,V,hV0,hmean⟩ := hV c hc0 hc
  let H := F+V/4
  let A := (c/(1-c))^2/2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := H+2*(H+A)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨max 1 (max nF (max nV ⌈2*H⌉₊)),C,hC,?_⟩
  intro n m hsz _ hmN
  have hn : 1 ≤ n := by omega
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  have hmn : m < n := by exact_mod_cast hmN.trans_lt (show c*(n:ℝ)<n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  by_cases hm0 : m = 0
  · subst m
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    simp [media_exp_Yfila hmn, L_uno, L_cero, factorD, f0, psi, gg, hf,
      div_nonneg hC (sq_nonneg _)]
  have hm : 1 ≤ m := by omega
  let q := mediaLat m n (fun σ => Real.exp (Yfila σ-f0 ((m:ℝ)/n)/n))
  let E := mediaLat m n (fun σ => (((Centrada σ)ᵀ*Centrada σ)^2).trace)
  let g := Razon m n
  let v := g^2/(2*n)
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hd : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hmn)
  have hg0 : 0 ≤ g := div_nonneg (Nat.cast_nonneg _) hd.le
  have hg : g ≤ c/(1-c) := (div_le_div_iff₀ hd (sub_pos.mpr hc)).mpr (by linarith)
  have hv : v ≤ A/n := by
    dsimp [v,A]
    rw [div_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hg0 hg 2) (by positivity)
  have hr : |q-1-E/4| ≤ F/(n:ℝ)^2 := hrow n m (by omega) hm hmN
  have ht : |E-2*g^2/n| ≤ V/(n:ℝ)^2 := by
    exact hmean n m (by omega) hm hmN
  have he : |q-1-v| ≤ H/(n:ℝ)^2 := by
    have heq : q-1-v = (q-1-E/4)+(E-2*g^2/n)/4 := by dsimp [v]; ring
    rw [heq]
    calc
      _ ≤ |q-1-E/4| + |(E-2*g^2/n)/4| := abs_add_le _ _
      _ ≤ F/(n:ℝ)^2+(V/(n:ℝ)^2)/4 := by
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
        exact add_le_add hr (div_le_div_of_nonneg_right ht (by norm_num))
      _ = _ := by dsimp [H]; ring
  have hs : 2*H ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2*H⌉₊ ≤ n by omega))
  have hlog := log_precision_dos hn' hH hA hs hv0 hv he
  have hq : 0 < q := by
    apply div_pos (sum_pos (fun _ _ => Real.exp_pos _) (card_pos.mp (L_pos m n hmn.le)))
    exact_mod_cast L_pos m n hmn.le
  have hsplit : mediaLat m n (fun σ => Real.exp (Yfila σ)) = Real.exp (f0 ((m:ℝ)/n)/n)*q := by
    dsimp only [q]
    rw [← FilaLineal.media_multiplicar]
    apply congrArg (mediaLat m n)
    funext σ
    rw [← Real.exp_add, add_sub_cancel]
  have hratio : gg ((m:ℝ)/n) = g := by dsimp [gg,g,Razon]; field_simp
  rw [hsplit,Real.log_mul (Real.exp_pos _).ne' hq.ne',Real.log_exp,psi,hratio]
  change |f0 ((m:ℝ)/n)/n+Real.log q-(f0 ((m:ℝ)/n)+g^2/2)/n| ≤ _
  convert hlog using 2
  dsimp [v]
  ring


end Erdos725.Articulo2
