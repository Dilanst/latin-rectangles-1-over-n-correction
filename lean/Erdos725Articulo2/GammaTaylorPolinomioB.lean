import Erdos725Articulo2.GammaBaseNoPerturbada
import Erdos725Articulo2.ComparacionExponentesGamma

open Finset Polynomial Metric Set MeasureTheory Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Tres coeficientes de Taylor de la exponencial de un exponente centrado. -/
noncomputable def expCoefDosB {A : Type*} [CommRing A] [Algebra ℝ A] (p q : A) :=
  q + algebraMap ℝ A (1/2)*p^2
noncomputable def expCoefTresB {A : Type*} [CommRing A] [Algebra ℝ A] (p q r : A) :=
  r + p*q + algebraMap ℝ A (1/6)*p^3
noncomputable def expCoefCuatroB {A : Type*} [CommRing A] [Algebra ℝ A] (p q r s : A) :=
  s+p*r+algebraMap ℝ A (1/2)*q^2+algebraMap ℝ A (1/2)*p^2*q+algebraMap ℝ A (1/24)*p^4

private noncomputable def derExpB (p : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | k+1 => (derExpB p k).derivative + p.derivative*derExpB p k

private noncomputable def evalC (p : Polynomial ℝ) (z : ℂ) : ℂ := (p.map Complex.ofRealHom).eval (z-1)

private noncomputable def expC (p : Polynomial ℝ) (z : ℂ) : ℂ := Complex.exp (evalC p z)

private theorem evalC_deriv (p : Polynomial ℝ) (z : ℂ) : HasDerivAt (evalC p) (evalC p.derivative z) z := by
  have h := ((p.map Complex.ofRealHom).hasDerivAt (z-1)).comp z ((hasDerivAt_id z).sub_const 1)
  simpa only [evalC,Function.comp_def,id_eq,mul_one,Polynomial.derivative_map] using h

private theorem expC_jets (p : Polynomial ℝ) (k : ℕ) :
    iteratedDeriv k (expC p)=fun z => evalC (derExpB p k) z*expC p z := by
  induction k with
  | zero => ext z; simp [derExpB,evalC]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    ext z
    apply ((evalC_deriv _ _).mul (evalC_deriv p z).cexp).deriv.trans
    simp only [derExpB,evalC,Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,expC]
    ring

private theorem expC_coef (p : Polynomial ℝ) (h0 : p.coeff 0=0) (k : ℕ) :
    (coefEnUno (expC p) k).re=(derExpB p k).coeff 0/k.factorial := by
  simp only [coefEnUno,expC_jets,evalC,expC,sub_self,eval_zero_map,Complex.ofRealHom_eq_coe]
  norm_cast
  rw [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,h0,Real.exp_zero,mul_one]

private theorem expC_coef_bajos (p : Polynomial ℝ) (h0 : p.coeff 0=0) :
    let c (k : ℕ) := (coefEnUno (expC p) k).re
    c 0=1 ∧ c 2=expCoefDosB (p.coeff 1) (p.coeff 2) ∧
    c 3=expCoefTresB (p.coeff 1) (p.coeff 2) (p.coeff 3) ∧
    c 4=expCoefCuatroB (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4) := by
  dsimp only
  simp only [expC_coef p h0]
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [derExpB,expCoefDosB,expCoefTresB,expCoefCuatroB,coeff_add,coeff_mul,coeff_derivative,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,Nat.factorial]
  all_goals ring

/-- Integración gamma de la exponencial de un polinomio centrado. El cuadrado
del coeficiente de orden dos aparece con signo negativo al tomar el logaritmo. -/
theorem log_gamma_exp_polinomio {T δ : ℝ} (hδ : 0<δ) (hd : δ≤1/2) :
    ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n ≥ N, ∀ p : Polynomial ℝ, p.coeff 0=0 →
      (∀ z : ℂ, ‖z‖=1 → ‖(p.map Complex.ofRealHom).eval z‖≤T) →
      let b := expCoefDosB (p.coeff 1) (p.coeff 2)
      let h := expCoefTresB (p.coeff 1) (p.coeff 2) (p.coeff 3)
      let j := expCoefCuatroB (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4)
      let y := integralExponenteGamma n δ (fun t => p.eval ((n:ℝ)/t-1))
      0<y ∧ |Real.log y-b/n-(b+4*h+3*j-b^2/2)/(n:ℝ)^2| ≤ C/(n:ℝ)^3 := by
  obtain ⟨N,C,hC,hm⟩ := log_media_taylor_gamma (Real.exp_pos T).le hδ
  refine ⟨N,C,hC,?_⟩
  intro n hn p h0 hp
  let F := expC p
  have hdiff : DifferentiableOn ℂ F (closedBall 1 1) :=
    fun z _ => (evalC_deriv p z).cexp.differentiableAt.differentiableWithinAt
  have hbound (z : ℂ) (hz : z∈sphere (1:ℂ) 1) : ‖F z‖≤Real.exp T := by
    rw [mem_sphere,dist_eq_norm] at hz
    exact (Complex.norm_exp _).le.trans (Real.exp_le_exp.mpr ((le_abs_self _).trans
      ((Complex.abs_re_le_norm _).trans (hp _ hz))))
  let c (k : ℕ) := (coefEnUno F k).re
  have hc (k : ℕ) : |c k|≤Real.exp T := (Complex.abs_re_le_norm _).trans (by simpa using
    (resto_ventana_cauchy F (by norm_num : (0:ℝ)<1) (Real.exp_pos T).le hdiff hbound).1 k)
  have hr (u : ℝ) (hu : |u|≤δ) :
      |Real.exp (p.eval u)-∑ k ∈ range 6, c k*u^k|≤2*Real.exp T*u^6 := by
    have he := resto_ventana_real F (by norm_num : (0:ℝ)<1) (Real.exp_pos T).le hdiff hbound
      (1+u) 6 (by simpa using hu.trans hd)
    have hx : (F ((1+u:ℝ):ℂ)).re=Real.exp (p.eval u) := by
      change (Complex.exp ((p.map Complex.ofRealHom).eval (((1+u:ℝ):ℂ)-1))).re=_
      rw [Complex.ofReal_add,Complex.ofReal_one,add_sub_cancel_left]
      change (Complex.exp ((p.map Complex.ofRealHom).eval (Complex.ofRealHom u))).re=_
      rw [Polynomial.eval_map_apply]
      change (Complex.exp ((p.eval u:ℝ):ℂ)).re=_
      rw [← Complex.ofReal_exp,Complex.ofReal_re]
    simpa only [hx,one_pow,div_one,add_sub_cancel_left,Even.pow_abs (show Even 6 by decide),c,F] using he
  obtain ⟨hc0,hc2,hc3,hc4⟩ := expC_coef_bajos p h0
  have hh := hm n hn (fun u => Real.exp (p.eval u)) c (Real.measurable_exp.comp p.continuous.measurable) hc hc0 hr
  have he : mediaGamma n (fun t => if |(n:ℝ)/t-1|≤δ then Real.exp (p.eval ((n:ℝ)/t-1)) else 0)=
      integralExponenteGamma n δ (fun t => p.eval ((n:ℝ)/t-1)) := by
    let A := {t : ℝ | |(n:ℝ)/t-1|≤δ}
    have hA : MeasurableSet A := measurableSet_le ((measurable_const.div measurable_id).sub measurable_const).abs measurable_const
    change (∫ t in Ioi (0:ℝ), (if t∈A then _ else 0)*densidadGamma n t)=_
    simp only [ite_mul,zero_mul]
    rw [show (fun t => if t ∈ A then Real.exp (p.eval ((n:ℝ)/t-1))*densidadGamma n t else 0)=
      A.indicator (fun t => Real.exp (p.eval ((n:ℝ)/t-1))*densidadGamma n t) from rfl,
      setIntegral_indicator hA]
    rfl
  dsimp only at hh ⊢
  rw [he] at hh
  change c 2=_ at hc2; change c 3=_ at hc3; change c 4=_ at hc4
  rw [hc2,hc3,hc4] at hh
  exact hh

end Erdos725.Articulo2
