import Erdos725Articulo1.TaylorReal

open Finset Metric Erdos725.Articulo1

namespace Erdos725.Articulo2

noncomputable def baseGammaAnalitica (g : ℝ) (z : ℂ) : ℂ := Complex.exp ((g:ℂ)/2*(z^2-1))

private noncomputable def polDeriv (g : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | k+1 => (polDeriv g k).derivative+Polynomial.C g*Polynomial.X*polDeriv g k

private theorem derivada_base (g : ℝ) (z : ℂ) :
    HasDerivAt (baseGammaAnalitica g) (baseGammaAnalitica g z*((g:ℂ)*z)) z := by
  convert (((hasDerivAt_pow 2 z).sub_const 1).const_mul ((g:ℂ)/2)).cexp using 1
  dsimp [baseGammaAnalitica]; ring

private theorem derivadas_base (g : ℝ) (k : ℕ) :
    iteratedDeriv k (baseGammaAnalitica g) = fun z =>
      (polDeriv g k).eval z*baseGammaAnalitica g z := by
  induction k with
  | zero => ext z; simp [polDeriv]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    ext z
    apply (((polDeriv (g:ℂ) k).hasDerivAt z).mul (derivada_base g z)).deriv.trans
    simp [polDeriv]; ring

noncomputable def coefBaseGamma (g : ℝ) (j : ℕ) : ℝ := (coefEnUno (baseGammaAnalitica g) j).re

/-- Los primeros coeficientes del peso físico exp(g u+g u²/2). -/
theorem coeficientes_base_gamma (g : ℝ) :
    coefBaseGamma g 0=1 ∧ coefBaseGamma g 1=g ∧ coefBaseGamma g 2=(g+g^2)/2 ∧
    coefBaseGamma g 3=g^2/2+g^3/6 ∧ coefBaseGamma g 4=g^2/8+g^3/4+g^4/24 := by
  have hpoly (k : ℕ) : coefBaseGamma g k = ((polDeriv (g:ℂ) k).eval 1/k.factorial).re := by
    simp [coefBaseGamma,coefEnUno,derivadas_base,baseGammaAnalitica]
  simp only [hpoly]
  norm_num [polDeriv,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_C,Nat.factorial,
    Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re]
  ring_nf
  simp

/-- Control uniforme del polinomio de grado cinco y del resto de grado seis
en la ventana. Las constantes dependen sólo de la cota de g. -/
theorem taylor_base_gamma {M g : ℝ} (h : |g|≤M) :
    (∀ k, |coefBaseGamma g k|≤Real.exp (3*M/2)) ∧
    ∀ u : ℝ, |u|≤1/2 →
      |Real.exp (g*u+g*u^2/2)-∑ k ∈ range 6, coefBaseGamma g k*u^k| ≤
        2*Real.exp (3*M/2)*u^6 := by
  let F := baseGammaAnalitica g
  let A := Real.exp (3*M/2)
  have ha : 0≤A := (Real.exp_pos _).le
  have hd : DifferentiableOn ℂ F (closedBall 1 1) := fun z _ => (derivada_base g z).differentiableAt.differentiableWithinAt
  have hb (z : ℂ) (hz : z∈sphere (1:ℂ) 1) : ‖F z‖≤A := by
    rw [mem_sphere,dist_eq_norm] at hz
    have hz1 : ‖z+1‖≤3 := by
      have ht := norm_add_le (z-1) (2:ℂ)
      rw [show z-1+2=z+1 by ring,hz] at ht
      norm_num at ht; exact ht
    have he : ‖z^2-1‖≤3 := by
      rw [show z^2-1=(z-1)*(z+1) by ring,norm_mul,hz,one_mul]; exact hz1
    change ‖Complex.exp _‖≤Real.exp _
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    apply (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans _)
    rw [norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (div_le_div_of_nonneg_right h (by norm_num)) he (norm_nonneg _)
      (by have hM := (abs_nonneg _).trans h; positivity)).trans_eq (by ring)
  constructor
  · intro k
    exact (Complex.abs_re_le_norm _).trans (by simpa [F,A] using
      (resto_ventana_cauchy F (by norm_num : (0:ℝ)<1) ha hd hb).1 k)
  · intro u hu
    have ht := resto_ventana_real F (by norm_num : (0:ℝ)<1) ha hd hb (1+u) 6 (by simpa using hu)
    have he : (F ((1+u:ℝ):ℂ)).re=Real.exp (g*u+g*u^2/2) := by
      dsimp only [F,baseGammaAnalitica]
      rw [show (g:ℂ)/2*(((1+u:ℝ):ℂ)^2-1)=((g*u+g*u^2/2:ℝ):ℂ) by push_cast; ring,
        ← Complex.ofReal_exp,Complex.ofReal_re]
    simpa only [he,one_pow,div_one,add_sub_cancel_left,Even.pow_abs (show Even 6 by decide),
      F,A,coefBaseGamma] using ht

end Erdos725.Articulo2
