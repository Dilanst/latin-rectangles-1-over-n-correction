import Erdos725Articulo2.ErrorLogUnaFila
import Erdos725Articulo2.NormalizacionPesoArbol

namespace Erdos725.Articulo2

private theorem exp_segundo_globalE {y : ℝ} (hy : 0≤y) : Real.exp y-1-y ≤ y^2*Real.exp y := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  have h' : Real.exp y-1≤y*Real.exp y := by linarith
  nlinarith only [h',mul_le_mul_of_nonneg_left h' hy]

theorem peso_largo_fisicoE (a : ℕ) (ha : 2≤a) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 128*a≤n → ∀ G∈soportesRegulares a n, ∀ t : ℝ, (n:ℝ)/8≤t →
    let H := Real.exp (-t+(n:ℝ)*psiArbol a t)
    let X := (ciclosCuatro G:ℝ)
    H*(1+X*t⁻¹^4) ≤ Real.exp (-t)*polinomioMu G t ∧
      Real.exp (-t)*polinomioMu G t ≤ H*(1+X*t⁻¹^4+C*(X+1)/(n:ℝ)^5) := by
  let A := cotaLogFilaE a
  let P := (4*(a:ℝ))^4/4
  let U := 8^4+A
  let V := U*(P+1)
  let C := A+Real.exp V*U^2*(P+1)
  have hA : 0≤A := by dsimp [A,cotaLogFilaE]; positivity
  have hP : 0≤P := by dsimp [P]; positivity
  have hU : 0≤U := by dsimp [U]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n hn G hG t ht
  let N := (n:ℝ)
  let X := (ciclosCuatro G:ℝ)
  let b := X/t^4
  let y := Real.log (polinomioMu G t)-N*psiArbol a t
  let H := Real.exp (-t+N*psiArbol a t)
  have hN : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hN0 : 0<N := by linarith
  have ht0 : 0<t := (show 0<N/8 by positivity).trans_le ht
  have hX : 0≤X := Nat.cast_nonneg _
  have hX1 : X+1≤N*(P+1) := by
    have hx : X≤N*P := ciclosCuatro_lineal ha hG
    linarith
  have hb : 0≤b := div_nonneg hX (pow_nonneg ht0.le _)
  obtain ⟨hpos,he⟩ := error_log_filaE ha hn hG ht
  change 0≤y-b at hpos
  change y-b≤A*(X+1)/N^5 at he
  have hy0 : 0≤y := by linarith
  have hy : y≤U*(X+1)/N^4 := by
    have hp := pow_le_pow_left₀ hN0.le (show N≤8*t by change N/8≤t at ht; linarith) 4
    rw [mul_pow] at hp
    have hb' : b≤8^4*(X+1)/N^4 := by
      apply (div_le_div_iff₀ (pow_pos ht0 _) (pow_pos hN0 _)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hp hX,pow_nonneg ht0.le 4]
    have hh := div_le_div_of_nonneg_left (mul_nonneg hA (by positivity : 0≤X+1)) (pow_pos hN0 4)
      (pow_le_pow_right₀ hN (by decide : 4≤5))
    apply (show y≤b+A*(X+1)/N^5 by linarith).trans
    exact (add_le_add hb' hh).trans_eq (by dsimp [U]; ring)
  have hV3 : y≤V/N^3 := hy.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX1 hU)
    (pow_nonneg hN0.le _)).trans_eq (by dsimp [V]; field_simp))
  have hV : 0≤V := by dsimp [V]; positivity
  have hyV := hV3.trans (div_le_self hV (one_le_pow₀ hN))
  have hsq : y^2≤U^2*(P+1)*(X+1)/N^5 := by
    rw [pow_two y]
    have hx := mul_le_mul hV3 hy hy0 (div_nonneg hV (pow_nonneg hN0.le 3))
    apply hx.trans
    rw [show V/N^3*(U*(X+1)/N^4)=U^2*(P+1)*(X+1)/N^7 by dsimp [V]; ring]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hN0 5) (pow_le_pow_right₀ hN (by decide))
  have hY : Real.exp y≤1+b+C*(X+1)/N^5 := by
    have hstep := (exp_segundo_globalE hy0).trans (mul_le_mul hsq (Real.exp_le_exp.mpr hyV) (Real.exp_pos _).le (by positivity))
    rw [show C*(X+1)/N^5=A*(X+1)/N^5+(U^2*(P+1)*(X+1)/N^5)*Real.exp V by dsimp [C]; ring]
    linarith only [he,hstep]
  have hreal : Real.exp (-t)*polinomioMu G t=H*Real.exp y := by
    rw [←Real.exp_log (serie_log_soporteE ha hn hG ht |>.1),←Real.exp_add]
    unfold H y
    rw [←Real.exp_add]
    congr 1; ring
  have heq : X*t⁻¹^4=b := by dsimp [b]; rw [inv_pow,div_eq_mul_inv]
  change H*(1+X*t⁻¹^4)≤Real.exp (-t)*polinomioMu G t ∧ Real.exp (-t)*polinomioMu G t≤H*(1+X*t⁻¹^4+C*(X+1)/N^5)
  rw [heq,hreal]
  have hlow : 1+b≤Real.exp y := by linarith only [Real.add_one_le_exp y,hpos]
  exact ⟨mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le,mul_le_mul_of_nonneg_left hY (Real.exp_pos _).le⟩

end Erdos725.Articulo2
