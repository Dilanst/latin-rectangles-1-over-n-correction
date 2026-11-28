import Erdos725Articulo2.CovarianzaXiF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

private theorem quitar_lambda_constante {N M V U : ℝ} (hN : 2 ≤ N) (hM : 1 ≤ M) (hMN : M ≤ N)
    (he : |(2*(N-1)/(M*(N-M+1)))*V - 2*(M/N)*(1-M/N)| ≤ U/N) :
    |V-N*(M/N)^2*(1-M/N)^2| ≤ U+4 := by
  let t := M/N
  let l := 2*(N-1)/(M*(N-M+1))
  have hn : 0<N := by linarith
  have hn1 : 0<N-1 := by linarith
  have hm : 0<M := by linarith
  have hd : 0<N-M+1 := by linarith
  have hl : 0<l := div_pos (by linarith) (mul_pos hm hd)
  have hinv : 1/l ≤ N := by
    apply (div_le_iff₀ hl).mpr
    change 1 ≤ N*(2*(N-1)/(M*(N-M+1)))
    rw [← mul_div_assoc,le_div_iff₀ (mul_pos hm hd)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hMN) (sub_nonneg.mpr hM),sq_nonneg (N-M)]
  have ht0 : 0 ≤ t := div_nonneg hm.le hn.le
  have ht : t ≤ 1 := (div_le_one hn).mpr hMN
  have hcor : 2/l-N*t*(1-t) = M*(2*N-M)/(N*(N-1)) := by dsimp [l,t]; field_simp; ring
  have hlo : 0 ≤ M*(2*N-M)/(N*(N-1)) := div_nonneg (mul_nonneg hm.le (by linarith)) (by positivity)
  have hhi : M*(2*N-M)/(N*(N-1)) ≤ 4 := by
    apply (div_le_iff₀ (mul_pos hn hn1)).mpr
    nlinarith [sq_nonneg (N-M),mul_nonneg hn.le (show 0≤N-2 by linarith)]
  have hmain : |2*t*(1-t)/l-N*t^2*(1-t)^2| ≤ 4 := by
    rw [show 2*t*(1-t)/l-N*t^2*(1-t)^2 = t*(1-t)*(2/l-N*t*(1-t)) by ring,hcor,
      abs_of_nonneg (mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht)) hlo)]
    exact (mul_le_mul_of_nonneg_right (mul_le_one₀ ht (sub_nonneg.mpr ht) (sub_le_self _ ht0)) hlo).trans (by simpa)
  have herr : |V-2*t*(1-t)/l| ≤ U := by
    rw [show V-2*t*(1-t)/l=(1/l)*(l*V-2*t*(1-t)) by field_simp,abs_mul,abs_of_pos (one_div_pos.mpr hl)]
    exact (mul_le_mul hinv he (abs_nonneg _) hn.le).trans_eq (by field_simp)
  exact (abs_sub_le V (2*t*(1-t)/l) _).trans (add_le_add herr hmain)

/-- Precisión constante en la varianza desde la media bernoulliana de dos sitios y la covarianza física de ξ. -/
theorem varianza_constante_de_VfilaF2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1)
    (hV : ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
      ∀ i j : Fin n, i≠j → |mediaFilas (fun R : Rect (m+1) n => fun r => Vfila R r i j) -
        2*(((m:ℝ)+1)/n)*(1-((m:ℝ)+1)/n)| ≤ C/(n:ℝ)) :
    ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n m : ℕ, N ≤ n → 2 ≤ m → (m:ℝ)≤c*n →
      ∀ i j : Fin n, i≠j →
      |mediaLat m n (fun R => ((Codigo R i j:ℝ)-m*((m:ℝ)-1)/((n:ℝ)-1))^2) -
        n*((m:ℝ)/n)^2*(1-(m:ℝ)/n)^2| ≤ C := by
  obtain ⟨NX,X,hX,hx⟩ := covarianza_xi_F2 hR0 hc0 hc
  obtain ⟨NV,V,hV0,hv⟩ := hV
  refine ⟨NX+NV+2,X+V+4,by positivity,?_⟩
  intro n m hn hm hmc i j hij
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2≤n by omega)
  have hm' : (p:ℝ)+1 ≤ n := by
    push_cast at hmc
    exact hmc.trans (by nlinarith [mul_nonneg (sub_pos.mpr hc).le (Nat.cast_nonneg (α:=ℝ) n)])
  have hs : p+1 ≤ n := by exact_mod_cast hm'
  let W := mediaRect (fun R : Rect (p+1) n => (Zbar R i j)^2)
  let F := mediaFilas (fun R : Rect (p+1) n => fun r => Vfila R r i j)
  let Z := mediaRect (fun R : Rect (p+1) n => Zbar R i j * xi R i j)
  let t := ((p:ℝ)+1)/n
  have hX' : |Z| ≤ X/n := hx n p (by omega) (by omega) (by exact_mod_cast hmc) i j hij
  have hV' : |F-2*t*(1-t)| ≤ V/n := hv n p (by omega) (by omega) (by exact_mod_cast hmc) i j hij
  have hi : lambda p n*W = F-Z := identidad_B1 i j hij (by omega) hs
  have hdev : |lambda p n*W-2*t*(1-t)| ≤ (X+V)/n := by
    rw [hi,show F-Z-2*t*(1-t)=(F-2*t*(1-t))-Z by ring,add_div]
    linarith [abs_sub (F-2*t*(1-t)) Z]
  have hplus : (n:ℝ)-((p:ℝ)+1)+1=(n:ℝ)-p := by ring
  have hfin := quitar_lambda_constante (V:=W) (U:=X+V) hn2
    (show 1 ≤ (p:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) p]) hm' (by simpa only [hplus] using hdev)
  rw [media_subtipo]
  simp only [Nat.cast_succ,add_sub_cancel_right]
  exact hfin

end Erdos725.Articulo2
