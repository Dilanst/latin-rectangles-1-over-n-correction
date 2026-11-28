import Erdos725Articulo2.ResolventeDosLazos

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.CoefResidual
open scoped Matrix.Norms.L2Operator
open private resolvente frob_traza sim_G abs_entrada_Der exceso_cotas traza_Der from Erdos725Articulo1.CoefResidual

namespace Erdos725.Articulo2

theorem correccion_resolvente_diagonal {n : ℕ} (b : Mat n) (hr : ‖b‖ < 1) :
    (∑ i, ∑ j, (Der b i j-B b i j)^2) ≤ Gamma b^2*((B b)^4).trace := by
  let P := B b
  let H := G b
  have he := congrArg (fun M : Mat n => P*M) (resolvente b hr).1
  change P*H=P*(1+P*H) at he
  rw [mul_add,mul_one,←Matrix.mul_assoc,←sq] at he
  have hx : Der b-B b=P^2*H := by change P*H-P=_; rw [he,add_sub_cancel_left]
  have hPH : Commute P H := by
    change P*H=H*P
    exact add_left_cancel ((resolvente b hr).1.symm.trans (resolvente b hr).2)
  have hswap : H*P^2=P^2*H := (hPH.pow_left 2).eq.symm
  have hPs : Pᵀ=P := by simp [P,B,transpose_mul]
  have hHs : Hᵀ=H := sim_G b
  have hprod : (P^2*H)ᵀ*(P^2*H)=P^4*H^2 := by
    rw [transpose_mul,transpose_pow,hHs,hPs,hswap,Matrix.mul_assoc,←Matrix.mul_assoc H,hswap]
    rw [show P^4=P^2*P^2 by rw [←pow_add],sq H]
    simp only [Matrix.mul_assoc]
  change (∑ i, ∑ j, (Der b-B b) i j^2)≤_
  rw [frob_traza,hx,hprod]
  exact (cotas_traza_resolvente b hr 4 2).2

theorem entrada_gram_diagonal_constante {n : ℕ} (b : Mat n) {v : ℝ} (hv : 0≤v)
    (hB : ∀ i, B b i i=v) (i j : Fin n) : |B b i j|≤v := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun k => b k i) (fun k => b k j)
  have hh (u w : Fin n) : (∑ k, b k u*b k w)=B b u w := rfl
  simp only [sq (b _ i),sq (b _ j)] at he
  rw [hh,hh,hh,hB i,hB j] at he
  apply (sq_le_sq₀ (abs_nonneg _) hv).mp
  simpa only [sq_abs,sq v] using he

/-- El término con las dos líneas distintas del mismo lado de la bipartición. -/
noncomputable def cubosFueraDiagonal {n : ℕ} (A : Mat n) : ℝ :=
  ∑ i, ∑ j, if i=j then 0 else |A i j|^3

/-- La corrección cúbica separa el término diagonal determinista n v³.
Las cubiertas restantes se controlan por los cubos fuera de diagonal del
Gram y por las trazas de órdenes dos y cuatro. -/
theorem cubos_resolvente_diagonal_constante {n : ℕ} (b : Mat n) (hr : ‖b‖ < 1)
    {v : ℝ} (hv : 0≤v) (hB : ∀ i, B b i i=v) :
    |SumaCubo (Der b)-n*v^3|≤
      3*((Gamma b+1)*v)^2*T b+4*cubosFueraDiagonal (B b)+
      4*((Gamma b+1)*v)*(Gamma b^2*((B b)^4).trace) := by
  let W := (Gamma b+1)*v
  let A := Der b
  let X := B b
  have hH := (gamma_pos b hr).le
  have hvw : v≤W := by dsimp [W]; nlinarith only [mul_nonneg hH hv]
  have hw := hv.trans hvw
  have ha (i j) : |A i j|≤Gamma b*v := by
    have hh := abs_entrada_Der b hr i j
    rw [hB i,hB j] at hh
    exact hh.trans_eq (by ring)
  have hd (i j) : |A i j-X i j|≤W := by
    exact (abs_sub _ _).trans ((add_le_add (ha i j) (entrada_gram_diagonal_constante b hv hB i j)).trans_eq (by dsimp [W]; ring))
  have hdiag (i) : |A i i^3-v^3|≤3*W^2*(A i i-v) := by
    have hpos := (exceso_cotas b hr i).1
    rw [hB] at hpos
    change 0≤A i i-v at hpos
    have hi : A i i≤W := (le_abs_self _).trans ((ha i i).trans (by dsimp [W]; linarith))
    have hi0 : 0≤A i i := by linarith
    have hquad : A i i^2+A i i*v+v^2≤3*W^2 := by
      nlinarith only [pow_le_pow_left₀ hi0 hi 2,pow_le_pow_left₀ hv hvw 2,mul_le_mul hi hvw hv hw]
    rw [show A i i^3-v^3=(A i i-v)*(A i i^2+A i i*v+v^2) by ring,
      abs_mul,abs_of_nonneg hpos,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hquad hpos).trans_eq (by ring)
  have hoff (i j) : |A i j|^3≤4*|X i j|^3+4*W*(A i j-X i j)^2 := by
    let x := |X i j|
    let d := |A i j-X i j|
    have hx : 0≤x := abs_nonneg _
    have h0 : 0≤d := abs_nonneg _
    have hab : |A i j|≤x+d := by simpa [x,d,add_sub_cancel] using abs_add_le (X i j) (A i j-X i j)
    have hh : (x+d)^3≤4*x^3+4*d^3 := by nlinarith only [mul_nonneg (add_nonneg hx h0) (sq_nonneg (x-d))]
    have hd3 : d^3≤W*(A i j-X i j)^2 := by
      rw [pow_succ, mul_comm (d^2) d,show d^2=(A i j-X i j)^2 from sq_abs _]
      exact mul_le_mul_of_nonneg_right (hd i j) (sq_nonneg _)
    exact (pow_le_pow_left₀ (abs_nonneg _) hab 3).trans (hh.trans (by linarith))
  have hsum : (∑ i, (A i i-v))=T b := by
    have ht := traza_Der b hr
    change A.trace=X.trace+T b at ht
    have hn : X.trace=n*v := by simp [Matrix.trace,Matrix.diag_apply,X,hB]
    rw [hn] at ht
    simpa only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Matrix.trace,Matrix.diag_apply] using sub_eq_of_eq_add' ht
  have split (i j : Fin n) :
      |A i j^3-(if i=j then v^3 else 0)| ≤
        (if i=j then 3*W^2*(A i i-v) else 0)+4*(if i=j then 0 else |X i j|^3)+
        (4*W)*(A i j-X i j)^2 := by
    by_cases h : i=j
    · subst j
      simp only [if_true,mul_zero,add_zero]
      exact (hdiag i).trans (le_add_of_nonneg_right (by positivity))
    · simpa only [h,if_false,sub_zero,zero_add,abs_pow] using hoff i j
  have hsum0 : (SumaCubo A-n*v^3) =
      ∑ i, ∑ j, (A i j^3-(if i=j then v^3 else 0)) := by
    simp [SumaCubo,sum_sub_distrib]
  rw [hsum0]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun i _ => abs_sum_le_sum_abs ..)).trans
  apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => split i j))).trans
  simp only [sum_add_distrib,←mul_sum,sum_ite_eq,mem_univ,if_true,hsum,cubosFueraDiagonal]
  have hfr := correccion_resolvente_diagonal b hr
  change _ + 4*W*(∑ i, ∑ j, (A i j-X i j)^2)≤_
  gcongr

end Erdos725.Articulo2
