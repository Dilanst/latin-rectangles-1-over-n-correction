import Erdos725Articulo2.MediaFilaCuarto

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

/-- Cota puntual antes de exponenciar, en la clase de prefijos regulares. -/
theorem cota_log_fila_fina {c : ℝ} (_hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ) ≤ c*n →
    ∀ R ∈ Lat m n, EsBueno c R →
      let e := (((Centrada R)ᵀ*Centrada R)^2).trace
      let t := (((Centrada R)ᵀ*Centrada R)^3).trace
      |Yfila R - f0 ((m:ℝ)/n)/n-e/4|  ≤  K*(t+e/n+1/(n:ℝ)^2) := by
  let M := 1/(1-c)
  let s := (2:ℝ)^(-(4:ℝ)⁻¹)
  let g := c/(1-c)
  let A := CoefResidual.majC3 s g (g^2+2*g^3/(1-c))
  have hc1 := sub_pos.mpr hc
  have hM : 1 ≤ M := (le_div_iff₀ hc1).mpr (by linarith)
  have hs : s<1 := by dsimp [s]; linarith [brecha_codegrado_numerica]
  have hs0 : 0<s := by positivity
  let Γ := 1/(1-s^2)
  have hs2 : 0<1-s^2 := by nlinarith [mul_pos (sub_pos.mpr hs) (by positivity : 0<1+s)]
  have hΓ : 0 ≤ Γ := (one_div_pos.mpr hs2).le
  obtain ⟨nL,CE,hCE⟩ := factorizacion_fila lestrella hM (sub_pos.mpr hs) (by linarith : 1-s ≤ 1)
  let K := 2+Γ+|A|+|CE|
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg A,abs_nonneg CE]
  refine ⟨max 1 (max nL ⌈40/(1-c)^2⌉₊),K,hK,?_⟩
  intro n m hN _hm hmc
  have hn : 1 ≤ n := by omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos hc1 hn0] : c*n < (n:ℝ))
  have hsize : 40/(1-c)^2  ≤  (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈40/(1-c)^2⌉₊ ≤ n by omega))
  let e := fun R : Fin m → Equiv.Perm (Fin n) => (((Centrada R)ᵀ*Centrada R)^2).trace
  let t := fun R : Fin m → Equiv.Perm (Fin n) => (((Centrada R)ᵀ*Centrada R)^3).trace
  intro R hR hb
  change |Yfila R-f0 ((m:ℝ)/n)/n-e R/4|  ≤  K*(t R+e R/n+1/(n:ℝ)^2)
  have hlat := (mem_filter.mp hR).2
  obtain ⟨_,hρ,he1⟩ := clase_de_bueno hc hsize hmc hlat hb
  have hρ' : ‖Centrada R‖ ≤ s := hρ
  have ht : 1/(1-(m:ℝ)/n)  ≤  M := one_div_le_one_div_of_le hc1 (by linarith [(div_le_iff₀ hn0).mpr hmc])
  obtain ⟨r,hy,hr⟩ := hCE n m (by omega) hmn R hlat ht (by linarith)
  have he0 : 0 ≤ e R := ((gram_semidefinida (Centrada R)).pow 2).trace_nonneg
  have he' : e R ≤ 1/2 := he1
  have hcoef := CoefResidual.cota_coeficiente hlat hmn (hρ'.trans_lt hs)
  have hconst := CoefResidual.cota_uniforme_C3 hmn hc hmc hs hρ'
  have hf : |fe (Normalizada R)-f0 ((m:ℝ)/n)|  ≤  A*e R := hcoef.trans (mul_le_mul_of_nonneg_right hconst he0)
  obtain ⟨_,h4,h3⟩ := traza_cuatro_le_tres (Centrada R) (hρ'.trans_lt hs)
  obtain ⟨hz,hu⟩ := desarrollo_W_por_espectro R (hρ'.trans_lt hs)
  have hsρ := pow_le_pow_left₀ (norm_nonneg _) hρ' 2
  have h33 : 0 ≤ t R := ((gram_semidefinida (Centrada R)).pow 3).trace_nonneg
  have hW : |Wfila R-e R/4|  ≤  (1+Γ)*t R := by
    rw [abs_of_nonneg (by dsimp [e,t] at *; linarith : 0 ≤ Wfila R-e R/4)]
    have hfrac : ((((Centrada R)ᵀ*Centrada R)^4).trace)/(8*(1-‖Centrada R‖^2))  ≤  t R/(1-s^2) :=
      div_le_div₀ h33 h4 hs2 (by linarith)
    dsimp only [e,t,Γ] at *
    have newbound := hu.trans hfrac
    simp only [div_eq_mul_inv] at newbound ⊢
    nlinarith only [newbound,h33]
  have hη : Yfila R-f0 ((m:ℝ)/n)/n-e R/4 =
      Wfila R-e R/4+(fe (Normalizada R)-f0 ((m:ℝ)/n))/n+r := by rw [hy]; ring
  rw [hη]
  apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
  rw [abs_div,abs_of_pos hn0]
  have hb' := add_le_add (add_le_add hW (div_le_div_of_nonneg_right hf hn0.le)) hr
  apply hb'.trans
  have hKt : 1+Γ ≤ K := by dsimp [K]; linarith [abs_nonneg A,abs_nonneg CE]
  have hKa : A ≤ K := by dsimp [K]; linarith [le_abs_self A,abs_nonneg CE]
  have hKr : CE ≤ K := by dsimp [K]; linarith [le_abs_self CE,abs_nonneg A]
  calc
    _  ≤  K*t R+K*e R/n+K/(n:ℝ)^2 := by gcongr
    _ = _ := by ring

end Erdos725.Articulo2
