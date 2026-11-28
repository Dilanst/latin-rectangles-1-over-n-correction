import Erdos725Articulo2.VarianzaFinaF2
import Erdos725Articulo2.EnergiaFinaF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

private theorem varianza_una_fila {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) (hij : i≠j) :
    let v := (1/(n:ℝ))*(1-1/(n:ℝ))
    |mediaLat 1 n (fun R => (Codigo R i j:ℝ)^2)-(n:ℝ)*v^2-v*(5*v-1)| ≤ 7/Real.sqrt n := by
  intro v
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  have hs := Real.sq_sqrt hn0.le
  have hsr : Real.sqrt n ≤ n := by
    have hr := Real.one_le_sqrt.mpr hn1
    nlinarith [mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (sub_nonneg.mpr hr)]
  have ht : 1/(n:ℝ) ≤ 1 := (div_le_one hn0).mpr hn1
  have hv0 : 0≤v := mul_nonneg (by positivity) (sub_nonneg.mpr ht)
  have hv : v ≤ 1/(n:ℝ) := mul_le_of_le_one_right (by positivity) (by linarith [one_div_pos.mpr hn0])
  have hv1 : v≤1 := hv.trans ht
  have hz := varianza_codigo_cota i j hij (m:=1) le_rfl (by omega : 1<n)
  simp only [Nat.cast_one,sub_self,mul_zero,zero_mul,zero_div,sub_zero] at hz
  have hp : 0 ≤ mediaLat 1 n (fun R => (Codigo R i j:ℝ)^2) := by unfold mediaLat; positivity
  rw [le_antisymm hz hp,zero_sub]
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv 2) hn0.le
  have hsq' : (n:ℝ)*v^2 ≤ 1/n := hsq.trans_eq (by field_simp)
  have hL : |v*(5*v-1)| ≤ (1/(n:ℝ))*6 := by
    rw [abs_mul,abs_of_nonneg hv0]
    exact mul_le_mul hv (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) (by positivity)
  calc
    _ ≤ |-((n:ℝ)*v^2)|+|v*(5*v-1)| := abs_sub .. 
    _ ≤ 1/(n:ℝ)+(1/(n:ℝ))*6 := by rw [abs_neg,abs_of_nonneg (by positivity : 0≤(n:ℝ)*v^2)]; linarith
    _ = 7/(n:ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hn0) hsr

/-- Corolario eps3, con su coeficiente de segundo orden para la media de tr(B²). -/
theorem media_epsilon_fina_F2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ) ≤ c*n →
      let t := (m:ℝ)/n
      |mediaLat m n (fun R => (((Centrada R)ᵀ*Centrada R)^2).trace) -
        2*(Razon m n)^2/n + t*(1-5*t+5*t^2)/((1-t)^3*(n:ℝ)^2)| ≤ C/((n:ℝ)^2*Real.sqrt n) := by
  obtain ⟨N,C,hC,h⟩ := varianza_codigo_fina_F2 hR0 hc0 hc
  let M := 1/(1-c)
  have hM : 0≤M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  refine ⟨max N 2,(C+7+8)*M^4,by positivity,?_⟩
  intro n m hn hm hmc t
  have h2 : 2≤n := (le_max_right _ _).trans hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hmn : m<n := by exact_mod_cast hmc.trans_lt hcn
  let d := (n:ℝ)-m
  let v := t*(1-t)
  let L := v*(5*v-1)
  let G := Razon m n
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hmn)
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn0
  have hs2 := Real.sq_sqrt hn0.le
  have hden : (n:ℝ)≤M*d := by dsimp [M,d]; rw [one_div,← div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hc)]; linarith
  have hi : 1/d ≤ M/n := (div_le_div_iff₀ hd hn0).mpr (by linarith)
  have hv := energia_de_varianza_finaF2 h2 hmn (C:=C+7) (by positivity) (fun i j hij => by
    by_cases hm2 : 2 ≤ m
    · exact (h n m (by omega) hm2 hmc i j hij).trans (div_le_div_of_nonneg_right (by linarith) hs.le)
    obtain rfl : m=1 := by omega
    simp only [Nat.cast_one,sub_self,mul_zero,zero_div,sub_zero]
    exact (varianza_una_fila h2 i j hij).trans (div_le_div_of_nonneg_right (by linarith) hs.le))
  change |mediaLat m n Energia-(n:ℝ)^3*v^2-(n:ℝ)^2*L| ≤ _ at hv
  have heq : mediaLat m n (fun R => (((Centrada R)ᵀ*Centrada R)^2).trace) =
      G^2/n + mediaLat m n Energia/d^4 := by
    rw [media_subtipo,media_subtipo Energia]
    change mediaRect (fun R : Rect m n => (((Centrada R.val)ᵀ*Centrada R.val)^2).trace) =
      G^2/n+mediaRect (fun R : Rect m n => Energia R.val)/d^4
    have htr (R : Rect m n) : (((Centrada R.val)ᵀ*Centrada R.val)^2).trace =
        G^2/n+(1/d^4)*Energia R.val := by
      rw [traza_gram_cuadrado (mem_filter.mp R.property).2 hmn]
      change _+Energia R.val/d^4=_; ring
    simp_rw [htr]
    rw [mediaRect_sumaF2,mediaRect_constF2 hmn.le,mediaRect_escalarF2]
    ring
  have ht' : 0<1-t := sub_pos.mpr ((div_lt_one hn0).mpr (by exact_mod_cast hmn))
  have hid : (n:ℝ)^3*v^2/d^4=G^2/n := by dsimp only [G,Razon,v,t,d]; field_simp
  have hid2 : (n:ℝ)^2*L/d^4 = -t*(1-5*t+5*t^2)/((1-t)^3*(n:ℝ)^2) := by
    dsimp only [L,v,t,d]; field_simp; ring
  rw [heq]
  change |G^2/n+mediaLat m n Energia/d^4-2*G^2/n+t*(1-5*t+5*t^2)/((1-t)^3*(n:ℝ)^2)| ≤ _
  have hred : G^2/n+mediaLat m n Energia/d^4-2*G^2/n+t*(1-5*t+5*t^2)/((1-t)^3*(n:ℝ)^2) =
      (mediaLat m n Energia-(n:ℝ)^3*v^2-(n:ℝ)^2*L)*(1/d)^4 := by
    rw [_root_.one_div_pow,show (mediaLat m n Energia-(n:ℝ)^3*v^2-(n:ℝ)^2*L)*(1/d^4) =
      (mediaLat m n Energia-(n:ℝ)^3*v^2-(n:ℝ)^2*L)/d^4 by ring,sub_div,sub_div,hid,hid2]
    ring
  rw [hred,abs_mul,abs_of_nonneg (by positivity : 0≤(1/d)^4)]
  refine (mul_le_mul hv (pow_le_pow_left₀ (by positivity) hi 4) (by positivity) (by positivity)).trans_eq ?_
  field_simp
  nlinarith [congrArg (fun x : ℝ => x*M^4) hs2]

end Erdos725.Articulo2
