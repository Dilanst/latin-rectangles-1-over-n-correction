import Erdos725Articulo2.EnergiaMediaCasillasF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

/-- Covarianza física de la regresión necesaria para una precisión constante en la varianza. -/
theorem covarianza_xi_F2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
    ∀ i j : Fin n, i≠j → |mediaRect (fun R : Rect (m+1) n => Zbar R i j * xi R i j)| ≤ C/(n:ℝ) := by
  obtain ⟨N,C,hC,h⟩ := energia_media_casillasF2 hR0 hc0 hc
  let M := 1/(1-c)
  have hM : 0 ≤ M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  refine ⟨max N 1,1+4*C*M^2,by positivity,?_⟩
  intro n m hn hm hmn i j hij
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hs : m+1<n := by exact_mod_cast hmn.trans_lt hcn
  let d := (n:ℝ)-m
  let a := (m:ℝ)+1
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have ha : 0<a := by dsimp [a]; positivity
  have hi : 1/d ≤ M/n := by
    apply (div_le_div_iff₀ hd hn0).mpr
    dsimp [M,d]; rw [one_div,← div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hc)]; linarith
  let f (r : Fin (m+1)) (R : Rect (m+1) n) := energiaCasillasF2 (borrar r R)
  have hθ (R : Rect (m+1) n) : (xi R i j)^2 ≤ (4*n*(1/d)^2/a) * ∑ r, f r R := by
    have hcs : (∑ r, theta R r i j)^2 ≤ a * ∑ r, (theta R r i j)^2 := by
      simpa [a] using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun r => theta R r i j))
    have hrow := sum_le_sum (s:=univ) (fun r _ => theta_cuadrado_energiaF2 R r hij)
    rw [← mul_sum] at hrow
    change _ ≤ (4*n)*∑ r, f r R at hrow
    have hall := hcs.trans (mul_le_mul_of_nonneg_left hrow ha.le)
    change (-(∑ r, theta R r i j)/(a*d))^2 ≤ _
    rw [div_pow,neg_sq]
    apply (div_le_iff₀ (sq_pos_of_pos (mul_pos ha hd))).mpr
    convert hall using 1
    field_simp
  have hμ := mediaRect_monoF2 hθ
  have hsum : mediaRect (fun R => ∑ r, f r R) = ∑ r, mediaRect (f r) := by unfold mediaRect; rw [sum_comm,sum_div]
  rw [mediaRect_escalarF2,hsum] at hμ
  have hμsum : (∑ r, mediaRect (f r)) ≤ a*(C/(n:ℝ)^2) :=
    (sum_le_sum (s:=univ) (fun r _ => h n m (by omega) hm hmn r)).trans_eq (by simp [a])
  have hx : mediaRect (fun R : Rect (m+1) n => (xi R i j)^2) ≤ (4*C*M^2)/(n:ℝ)^3 := by
    refine hμ.trans ((mul_le_mul_of_nonneg_left hμsum (by positivity)).trans ?_)
    calc
      _ = 4*(n:ℝ)*(1/d)^2*(C/(n:ℝ)^2) := by field_simp
      _ ≤ 4*(n:ℝ)*(M/n)^2*(C/(n:ℝ)^2) := by gcongr
      _ = _ := by field_simp
  have hy (R : Rect (m+1) n) : |Zbar R i j*xi R i j| ≤
      (1/(n:ℝ)^2)*(Zbar R i j)^2+(n:ℝ)^2*(xi R i j)^2 := by
    let u := |Zbar R i j|/(n:ℝ)
    let v := (n:ℝ)*|xi R i j|
    have hprod : u*v = |Zbar R i j*xi R i j| := by dsimp [u,v]; rw [abs_mul]; field_simp
    have hu : u^2 = (1/(n:ℝ)^2)*(Zbar R i j)^2 := by simp only [u,div_pow,sq_abs]; ring
    have hv : v^2 = (n:ℝ)^2*(xi R i j)^2 := by simp [v,mul_pow]
    nlinarith [sq_nonneg (u-v),sq_nonneg u,sq_nonneg v]
  have hxy := (abs_mediaRect_leF2 _).trans (mediaRect_monoF2 hy)
  simp only [mediaRect_sumaF2,mediaRect_escalarF2] at hxy
  refine hxy.trans ?_
  calc
    _ ≤ (1/(n:ℝ)^2)*n+(n:ℝ)^2*((4*C*M^2)/(n:ℝ)^3) := by
      gcongr
      exact segundo_Zbar_F2 i j hij hm hs
    _ = _ := by field_simp

end Erdos725.Articulo2
