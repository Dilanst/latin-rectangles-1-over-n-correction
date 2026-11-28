import Erdos725Articulo2.BernoulliFino
import Erdos725Articulo2.KappaFinaF2
import Erdos725Articulo2.ExpansionVarianzaF2
import Erdos725Articulo2.XiAgudaF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

/-- Proposición var3: término constante explícito en la varianza de los codegrados bajo R0. -/
theorem varianza_codigo_fina_F2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 2 ≤ m → (m:ℝ) ≤ c*n →
      ∀ i j : Fin n, i≠j → let v := ((m:ℝ)/n)*(1-(m:ℝ)/n)
      |mediaLat m n (fun R => ((Codigo R i j:ℝ)-m*((m:ℝ)-1)/((n:ℝ)-1))^2) -
        n*v^2-v*(5*v-1)| ≤ C/Real.sqrt n := by
  obtain ⟨NX,X,hX,hx⟩ := covarianza_xi_agudaF2 hR0 hc0 hc
  obtain ⟨NK,K,hK,hk⟩ := media_kappa_fina_F2 hR0 hc0 hc
  obtain ⟨NA,A,hA,ha⟩ := media_alfa_beta_fina_F2 hR0 hc0 hc
  refine ⟨NX+NK+NA+2,A+2*K+X+440,by positivity,?_⟩
  intro n m hn hm hmc i j hij
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  intro v
  have hn2 : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  have hs : (p:ℝ)+1≤n := by
    push_cast at hmc
    exact hmc.trans (by nlinarith [mul_nonneg (sub_pos.mpr hc).le (Nat.cast_nonneg (α:=ℝ) n)])
  have hmn : p+1≤n := by exact_mod_cast hs
  have hp : 1 ≤ p := by omega
  have hmc' : (p:ℝ)+1≤c*n := by exact_mod_cast hmc
  let τ := ((p:ℝ)+1)/n
  let t := (p:ℝ)/((n:ℝ)-1)
  let D := (n:ℝ)*Real.sqrt n
  let V := mediaRect (fun R : Rect (p+1) n => (Zbar R i j)^2)
  let f (R : Rect (p+1) n) (r : Fin (p+1)) := alfa R r i j*(1-alfa R r i j)+alfa R r j i*(1-alfa R r j i)
  let k (R : Rect (p+1) n) (r : Fin (p+1)) := kappa R r i j
  let Z := mediaRect (fun R : Rect (p+1) n => Zbar R i j*xi R i j)
  have hZ : |Z|≤X/D := hx n p (by omega) hp hmc' i j hij
  have hf : |VarianzaFila.mediaFilas f-2*t*(1-t)+2*τ^2/n| ≤ A/D := ha n p (by omega) hp hmc' i j hij
  have hK' (r : Fin (p+1)) : |mediaRect (fun R => k R r)+τ^2/n| ≤ K/D := hk n p (by omega) hp hmc' r i j hij
  have hp' : 0<(p:ℝ)+1 := by positivity
  have hl : 0<(L (p+1) n:ℝ) := by exact_mod_cast L_pos _ _ hmn
  have hmean : VarianzaFila.mediaFilas k = (∑ r, mediaRect (fun R => k R r))/((p:ℝ)+1) := by
    unfold VarianzaFila.mediaFilas mediaRect
    rw [sum_comm,← sum_div]; push_cast; field_simp
  have hKmean : |VarianzaFila.mediaFilas k+τ^2/n| ≤ K/D := by
    have he : VarianzaFila.mediaFilas k+τ^2/n=(∑ r, (mediaRect (fun R => k R r)+τ^2/n))/((p:ℝ)+1) := by
      rw [hmean,sum_add_distrib]; simp; field_simp
    rw [he,abs_div,abs_of_pos hp',div_le_iff₀ hp']
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s:=univ) (fun r _ => hK' r)).trans_eq (by simp [mul_comm]))
  have hdist : VarianzaFila.mediaFilas (fun R r => f R r+2*k R r) = VarianzaFila.mediaFilas f+2*VarianzaFila.mediaFilas k := by
    unfold VarianzaFila.mediaFilas; simp only [sum_add_distrib,← mul_sum,add_div]; ring
  have hB := identidad_B1 i j hij hp hmn
  change lambda p n*V = VarianzaFila.mediaFilas (fun R r => f R r+2*k R r)-Z at hB
  rw [hdist] at hB
  have hdev : |lambda p n*V-(2*t*(1-t)-4*τ^2/n)| ≤ (A+2*K+X)/D := by
    let e := VarianzaFila.mediaFilas f-2*t*(1-t)+2*τ^2/n
    let q := VarianzaFila.mediaFilas k+τ^2/n
    rw [hB,show VarianzaFila.mediaFilas f+2*VarianzaFila.mediaFilas k-Z-(2*t*(1-t)-4*τ^2/n)
      = e+2*q-Z by dsimp [e,q]; ring,show (A+2*K+X)/D=A/D+2*(K/D)+X/D by ring]
    have h2 : |2*q| ≤ 2*(K/D) := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; exact mul_le_mul_of_nonneg_left hKmean (by norm_num)
    exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hf h2)) hZ)
  have hd : (n:ℝ)-((p:ℝ)+1)+1=(n:ℝ)-p := by ring
  have hfin := varianza_fina_de_B1_F2 (V:=V) (C:=A+2*K+X) hn2
    (show 1 ≤ (p:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) p]) hs (by
      simpa only [hd,add_sub_cancel_right] using hdev)
  rw [media_subtipo]
  dsimp only [v]
  simp only [Nat.cast_succ,add_sub_cancel_right]
  exact hfin

end Erdos725.Articulo2
