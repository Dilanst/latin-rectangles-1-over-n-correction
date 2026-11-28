import Erdos725Articulo2.ModeloGammaB
import Erdos725Articulo2.GammaTaylorPolinomioB

open Finset Polynomial Set
namespace Erdos725.Articulo2

/-- Coeficientes de u,u²,…,u⁶ al centrar en s=1 las potencias s³,…,s⁶. -/
noncomputable def trasladaB (g A B D E : ℝ) : Fin 6 → ℝ :=
  ![g+3*A+4*B+5*D+6*E,g/2+3*A+6*B+10*D+15*E,A+4*B+10*D+20*E,
    B+5*D+15*E,D+6*E,E]

noncomputable def datosGammaB (g e x : ℝ) : Fin 6 → ℝ :=
  trasladaB g ((2/3)*g*(g-1)*x) (e/4-(3/2)*g^2*x) (2*(g-1)*e*x)
    (-(2/3)*g^3*x^2-3*g*e*x)

noncomputable def polinomioGammaB (g e x : ℝ) : Polynomial ℝ :=
  ∑ i : Fin 6, monomial (i.val+1) (datosGammaB g e x i)

theorem polinomioGammaB_coef_cero (g e x : ℝ) : (polinomioGammaB g e x).coeff 0=0 := by
  simp [polinomioGammaB,finset_sum_coeff,coeff_monomial]

theorem polinomioGammaB_coef (g e x : ℝ) (i : Fin 6) :
    (polinomioGammaB g e x).coeff (i.val+1)=datosGammaB g e x i := by
  rw [polinomioGammaB,finset_sum_coeff,sum_eq_single i,coeff_monomial_same]
  · intro j _ hji
    exact coeff_monomial_of_ne _ (fun hh => hji (Fin.ext (by omega)))
  · simp

theorem modeloGammaB_centrado (n : ℕ) (g e u : ℝ) :
    modeloGammaB n g e (1+u) = modeloGammaB n g e 1+(polinomioGammaB g e (n:ℝ)⁻¹).eval u := by
  simp [modeloGammaB,polDosLazos,polinomioGammaB,Fin.sum_univ_succ,
    datosGammaB,trasladaB,Polynomial.eval_monomial]
  ring

theorem cota_caja_gammaB (M : ℝ) (F : ℝ×ℝ×ℝ×ℝ → ℝ) (hF : Continuous F) :
    ∃ A : ℝ, 0≤A ∧ ∀ g e x t : ℝ, |g|≤M → |e|≤M → |x|≤M → |t|≤M → |F (g,e,x,t)|≤A := by
  let S := Icc (-M) M
  have hS : IsCompact S := isCompact_Icc
  obtain ⟨A,hA⟩ := (hS.prod (hS.prod (hS.prod hS))).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨max 0 A,le_max_left .., fun g e x t hg he hx ht => (hA (g,e,x,t)
    ⟨abs_le.mp hg,abs_le.mp he,abs_le.mp hx,abs_le.mp ht⟩).trans (le_max_right ..)⟩

theorem polinomioGammaB_esfera {M : ℝ} (hM : 1≤M) :
    ∃ A : ℝ, 0≤A ∧ ∀ g e x : ℝ, |g|≤M → |e|≤M → |x|≤1 →
      ∀ z : ℂ, ‖z‖=1 → ‖((polinomioGammaB g e x).map Complex.ofRealHom).eval z‖≤A := by
  let F (p : ℝ×ℝ×ℝ×ℝ) := ∑ i : Fin 6, |datosGammaB p.1 p.2.1 p.2.2.1 i|
  have hF : Continuous F := by
    unfold F
    apply continuous_finset_sum
    intro i _
    fin_cases i <;> simp [datosGammaB,trasladaB] <;> fun_prop
  obtain ⟨A,hA,hh⟩ := cota_caja_gammaB M F hF
  refine ⟨A,hA,?_⟩
  intro g e x hg he hx z hz
  calc
    _ ≤ F (g,e,x,0) := by
      simp only [F,polinomioGammaB,Polynomial.map_sum,Polynomial.eval_finset_sum,Polynomial.map_monomial,eval_monomial]
      apply (norm_sum_le ..).trans
      simp only [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.ofRealHom_eq_coe,Complex.norm_real,Real.norm_eq_abs]
      exact le_rfl
    _ ≤ A := (le_abs_self _).trans (hh _ _ _ _ hg he (hx.trans hM) (by simp; linarith))

/-- Combinación de los cuatro coeficientes en el término n⁻² posterior al logaritmo. -/
noncomputable def cumulanteGammaB (p q r s : ℝ) : ℝ :=
  expCoefDosB p q+4*expCoefTresB p q r+3*expCoefCuatroB p q r s-(expCoefDosB p q)^2/2

theorem cumulanteGammaB_eq (p q r s : ℝ) :
    cumulanteGammaB p q r s=q+p^2/2+4*r+4*p*q+2*p^3/3+3*s+3*p*r+q^2+p^2*q := by
  simp [cumulanteGammaB,expCoefDosB,expCoefTresB,expCoefCuatroB]
  ring

end Erdos725.Articulo2
