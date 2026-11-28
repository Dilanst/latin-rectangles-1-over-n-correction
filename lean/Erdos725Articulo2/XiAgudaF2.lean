import Erdos725Articulo2.RegresionAgudaF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

/-- Segunda cota de xi2, para el error de regresión de los rectángulos bajo la ley íntegra. -/
theorem segundo_xi_agudoF2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
      ∀ i j : Fin n, i≠j →
      mediaRect (fun R : Rect (m+1) n => (xi R i j)^2) ≤ C/(n:ℝ)^4 := by
  obtain ⟨N,C,hC,h⟩ := segundo_alfa_menos_anchoF2 hR0 hc0 hc
  refine ⟨max N 1,4*C,by positivity,?_⟩
  intro n m hn hm hmc i j hij
  let a := (m:ℝ)+1
  let d := (n:ℝ)-m
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ha : 0<a := by dsimp [a]; positivity
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hd : 0<d := by dsimp [d]; linarith
  let u (r : Fin (m+1)) (k l : Fin n) (R : Rect (m+1) n) := alfa R r k l-ancho R r k l/d
  let g (r : Fin (m+1)) (R : Rect (m+1) n) := (u r i j R)^2+(u r j i R)^2
  have hpt (R : Rect (m+1) n) : (xi R i j)^2 ≤ (2/a)*∑ r, g r R := by
    have hrow (r : Fin (m+1)) : theta R r i j = d*(u r i j R+u r j i R) := by
      have hs : ancho R r j i = ancho R r i j := by simp [ancho,Codigo,inter_comm]
      dsimp only [u,theta]; rw [hs]; change d*(_+_)-_ = _
      field_simp; ring
    have ht : xi R i j = -(∑ r, (u r i j R+u r j i R))/a := by
      simp only [xi,hrow,← mul_sum]; change _/(a*d) = _; field_simp
    have hcs : (∑ r, (u r i j R+u r j i R))^2 ≤ a*∑ r,(u r i j R+u r j i R)^2 := by
      simpa [a] using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun r => u r i j R+u r j i R))
    have herr : (∑ r,(u r i j R+u r j i R)^2) ≤ 2*∑ r, g r R := by
      rw [mul_sum]
      exact sum_le_sum fun r _ => by dsimp only [g]; nlinarith [sq_nonneg (u r i j R-u r j i R)]
    rw [ht,div_pow,neg_sq]
    apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
    exact (hcs.trans (mul_le_mul_of_nonneg_left herr ha.le)).trans_eq (by field_simp)
  have hmu := mediaRect_monoF2 hpt
  have hsum : mediaRect (fun R => ∑ r, g r R) = ∑ r, mediaRect (g r) := by unfold mediaRect; rw [sum_comm,sum_div]
  rw [mediaRect_escalarF2,hsum] at hmu
  have hb (r : Fin (m+1)) : mediaRect (g r) ≤ 2*(C/(n:ℝ)^4) := by
    change mediaRect (fun R => _+_) ≤ _
    rw [mediaRect_sumaF2]
    linarith [h n m (by omega) hm hmc r i j hij,h n m (by omega) hm hmc r j i hij.symm]
  have htotal := sum_le_sum (s:=univ) (fun r _ => hb r)
  have htotal' : (∑ r, mediaRect (g r)) ≤ a*(2*(C/(n:ℝ)^4)) := by simpa [a] using htotal
  exact hmu.trans ((mul_le_mul_of_nonneg_left htotal' (by positivity)).trans_eq (by field_simp; ring))

/-- Última cota de xi2: la covarianza real de Z con ξ es O(n⁻³ᐟ²). -/
theorem covarianza_xi_agudaF2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
      ∀ i j : Fin n, i≠j →
      |mediaRect (fun R : Rect (m+1) n => Zbar R i j*xi R i j)| ≤ C/((n:ℝ)*Real.sqrt n) := by
  obtain ⟨N,C,hC,h⟩ := segundo_xi_agudoF2 hR0 hc0 hc
  refine ⟨max N 1,Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  intro n m hn hm hmc i j hij
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hs : m+1<n := by exact_mod_cast hmc.trans_lt hcn
  let z (R : Rect (m+1) n) := Zbar R i j
  let x (R : Rect (m+1) n) := xi R i j
  have hf : (mediaRect (fun R => z R*x R))^2 ≤ mediaRect (fun R => (z R)^2)*mediaRect (fun R => (x R)^2) := by
    unfold mediaRect
    rw [div_pow,div_mul_div_comm,← sq]
    exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq ..) (sq_nonneg _)
  have hzz : mediaRect (fun R => (z R)^2) ≤ n := segundo_Zbar_F2 i j hij hm hs
  have hxx : mediaRect (fun R => (x R)^2) ≤ C/(n:ℝ)^4 := h n m (by omega) hm hmc i j hij
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  refine hf.trans ((mul_le_mul hzz hxx (by unfold mediaRect; positivity) hn0.le).trans_eq ?_)
  rw [div_pow,mul_pow,Real.sq_sqrt hC,Real.sq_sqrt hn0.le]
  field_simp

end Erdos725.Articulo2
