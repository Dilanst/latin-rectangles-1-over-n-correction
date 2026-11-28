import Erdos725Articulo2.CoeficientesModeloGammaB
import Erdos725Articulo2.EntradaTresLazosB

open Finset Set MeasureTheory Erdos725.Articulo1
namespace Erdos725.Articulo2

theorem integral_modelo_gamma_B_fuerte (M : ℝ) (hM : 1≤M) :
    ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n ≥ N, ∀ g e : ℝ, 0≤g → g≤M → 0≤e → e≤M →
      |Real.log (integralExponenteGamma n ventanaResidualDos (fun t => modeloGammaB n g e ((n:ℝ)/t))) -
        ((-g/6-g^2/3)/n+(g^2/4-g^3/2)/(n:ℝ)^2-e/(2*n))| ≤
        C*(1/(n:ℝ)^3+e/(n:ℝ)^2+e^2/(n:ℝ)) := by
  obtain ⟨A,_,hA⟩ := polinomioGammaB_esfera hM
  obtain ⟨N,C,hC,hInt⟩ := log_gamma_exp_polinomio (T:=A) ventana_modelo_B.1 ventana_modelo_B.2
  obtain ⟨D,hD,hD'⟩ := combina_coeficientes_gammaB M hM
  refine ⟨max N 1,C+2*D,by positivity,?_⟩
  intro n hn g e hg hgM he heM
  let x := (n:ℝ)⁻¹
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hx : 0<x := inv_pos.mpr (by linarith)
  have hx1 : x≤1 := inv_le_one_of_one_le₀ hn1
  have hg' : |g|≤M := by rwa [abs_of_nonneg hg]
  have he' : |e|≤M := by rwa [abs_of_nonneg he]
  let p := polinomioGammaB g e x
  let b := datosGammaB g e x
  let a2 := expCoefDosB (b 0) (b 1)
  let a4 := cumulanteGammaB (b 0) (b 1) (b 2) (b 3)
  let Z := integralExponenteGamma n ventanaResidualDos (fun t => p.eval ((n:ℝ)/t-1))
  let Y := integralExponenteGamma n ventanaResidualDos (fun t => modeloGammaB n g e ((n:ℝ)/t))
  let c := constanteModeloGammaB g e x
  have hi := hInt n (by omega) p (polinomioGammaB_coef_cero ..)
    (hA g e x hg' he' (by rwa [abs_of_pos hx]))
  have hcoef (i : Fin 6) : p.coeff (i.val+1)=b i := polinomioGammaB_coef .. 
  have hp1 : p.coeff 1=b 0 := hcoef 0
  have hp2 : p.coeff 2=b 1 := hcoef 1
  have hp3 : p.coeff 3=b 2 := hcoef 2
  have hp4 : p.coeff 4=b 3 := hcoef 3
  dsimp only at hi
  rw [hp1,hp2,hp3,hp4] at hi
  change 0<Z ∧ |Real.log Z-a2/n-a4/(n:ℝ)^2|≤C/(n:ℝ)^3 at hi
  have hY : Y=Real.exp c*Z := by
    change (∫ t in ventanaFisica n ventanaResidualDos, Real.exp (modeloGammaB n g e ((n:ℝ)/t))*densidadGamma n t) =
      Real.exp c*∫ t in ventanaFisica n ventanaResidualDos, Real.exp (p.eval ((n:ℝ)/t-1))*densidadGamma n t
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (ventana_fisica_medible ..)
    intro t _
    have h := modeloGammaB_centrado n g e ((n:ℝ)/t-1)
    rw [add_sub_cancel,modeloGammaB_en_uno] at h
    dsimp only
    rw [h,Real.exp_add,mul_assoc]
  have hlog : Real.log Y=c+Real.log Z := by rw [hY,Real.log_mul (Real.exp_pos _).ne' hi.1.ne',Real.log_exp]
  let V := (-g/6-g^2/3)*x+(g^2/4-g^3/2)*x^2-e*x/2
  have h1 : |Real.log Y-(c+x*a2+x^2*a4)|≤C*x^3 := by
    rw [hlog,show c+Real.log Z-(c+x*a2+x^2*a4)=Real.log Z-a2/n-a4/(n:ℝ)^2 by dsimp [x]; ring]
    exact hi.2.trans_eq (by dsimp [x]; ring)
  have h2 : |c+x*a2+x^2*a4-V|≤D*x*(x+e)^2 := hD' g e x hg' he heM hx hx1
  let E := x^3+e*x^2+e^2*x
  have hsmall : x^3≤E := by dsimp [E]; nlinarith only [mul_nonneg he (sq_nonneg x),mul_nonneg (sq_nonneg e) hx.le]
  have hpoly : x*(x+e)^2≤2*E := by
    dsimp [E]; nlinarith only [pow_nonneg hx.le 3,mul_nonneg (sq_nonneg e) hx.le]
  have hfinal : |Real.log Y-V|≤(C+2*D)*E := by
    apply (abs_sub_le _ (c+x*a2+x^2*a4) _).trans ((add_le_add h1 h2).trans ?_)
    calc
      _ ≤ C*E+D*(2*E) := add_le_add (mul_le_mul_of_nonneg_left hsmall hC) (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpoly hD)
      _ = _ := by ring
  convert hfinal using 2 <;> dsimp [Y,V,E,x] <;> ring

/-- Interfaz usada con el resto físico promedio en el teorema B. -/
theorem integral_modelo_gamma_B (M : ℝ) (hM : 1≤M) :
    ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n ≥ N, ∀ g e : ℝ, 0≤g → g≤M → 0≤e → e≤M →
      |Real.log (integralExponenteGamma n ventanaResidualDos (fun t => modeloGammaB n g e ((n:ℝ)/t))) -
        ((-g/6-g^2/3)/n+(g^2/4-g^3/2)/(n:ℝ)^2-e/(2*n))| ≤
        C*(1/(n:ℝ)^3+e/(n:ℝ)^2+e^2/(n:ℝ)+(1/(n:ℝ)+e)/(n:ℝ)^((3:ℝ)/2)) := by
  obtain ⟨N,C,hC,hh⟩ := integral_modelo_gamma_B_fuerte M hM
  exact ⟨N,C,hC,fun n hn g e hg hgM he heM => (hh n hn g e hg hgM he heM).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC)⟩

end Erdos725.Articulo2
