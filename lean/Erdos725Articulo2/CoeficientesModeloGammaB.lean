import Erdos725Articulo2.ChorrosModeloGammaB

namespace Erdos725.Articulo2

noncomputable def constanteModeloGammaB (g e x : ℝ) : ℝ :=
  (-5*g^2/6-2*g/3)*x + (3*g/2+13*g^2/2+3*g^3-2*g^3/3)*x^2-(g+2)*e*x

theorem modeloGammaB_en_uno (n : ℕ) (g e : ℝ) : modeloGammaB n g e 1=constanteModeloGammaB g e (n:ℝ)⁻¹ := by
  simp only [modeloGammaB,polDosLazos,constanteModeloGammaB,one_pow,sub_self,zero_div,zero_mul,zero_add,mul_one]
  ring

/-- Cociente del resto tras escribir x=tα, ε=tβ. La expresión es un polinomio
en (g,α,β,t), incluido el extremo t=0. -/
private noncomputable def cocienteErrorB (g α β t : ℝ) : ℝ :=
  let c3 := 2*g*(g-1)*α/3
  let c4 := β/4-3*g^2*α/2
  let c5 := 2*(g-1)*α*β
  let c6 := -2*g^3*α^2/3-3*g*α*β
  let d := trasladaB 0 c3 c4 (t*c5) (t*c6)
  let p := g+t*d 0
  let q := g/2+t*d 1
  let h2 := 10*c5+15*c6+g*(5*c5+6*c6)+(d 0)^2/2
  let h4 := d 1+(p+g)*d 0/2+4*d 2+4*(d 0*q+g*d 1)+
    2*(p^2+p*g+g^2)*d 0/3+3*d 3+3*p*d 2+(q+g/2)*d 1+(p+g)*d 0*q+g^2*d 1
  h2+α*h4

set_option maxHeartbeats 5000000 in
private theorem identidad_coeficientes_B (g α β t : ℝ) :
    let x := α*t
    let e := β*t
    let b := datosGammaB g e x
    constanteModeloGammaB g e x+x*expCoefDosB (b 0) (b 1)+x^2*cumulanteGammaB (b 0) (b 1) (b 2) (b 3) -
      ((-g/6-g^2/3)*x+(g^2/4-g^3/2)*x^2-e*x/2)=x*t^2*cocienteErrorB g α β t := by
  dsimp only
  rw [cumulanteGammaB_eq]
  simp [expCoefDosB,datosGammaB,constanteModeloGammaB,cocienteErrorB,trasladaB]
  ring

/-- Identificación de los términos de orden n⁻¹,n⁻² y ε/n, con resto
uniforme acotado por C x (x+ε)², donde x=1/n. -/
theorem combina_coeficientes_gammaB (M : ℝ) (hM : 1≤M) :
    ∃ A : ℝ, 0≤A ∧ ∀ g e x : ℝ, |g|≤M → 0≤e → e≤M → 0<x → x≤1 →
      let b := datosGammaB g e x
      |constanteModeloGammaB g e x+x*expCoefDosB (b 0) (b 1)+x^2*cumulanteGammaB (b 0) (b 1) (b 2) (b 3) -
        ((-g/6-g^2/3)*x+(g^2/4-g^3/2)*x^2-e*x/2)| ≤ A*x*(x+e)^2 := by
  let F (v : ℝ×ℝ×ℝ×ℝ) := cocienteErrorB v.1 v.2.1 v.2.2.1 v.2.2.2
  have hF : Continuous F := by
    simp [F,cocienteErrorB,trasladaB]
    fun_prop
  obtain ⟨A,hA,hh⟩ := cota_caja_gammaB (M+1) F hF
  refine ⟨A,hA,?_⟩
  intro g e x hg he heM hx hx1
  let t := x+e
  have ht : 0<t := add_pos_of_pos_of_nonneg hx he
  let α := x/t
  let β := e/t
  have hα : 0≤α ∧ α≤1 := ⟨div_nonneg hx.le ht.le,(div_le_one ht).mpr (by dsimp [t]; linarith)⟩
  have hβ : 0≤β ∧ β≤1 := ⟨div_nonneg he ht.le,(div_le_one ht).mpr (by dsimp [t]; linarith)⟩
  have hAx : α*t=x := div_mul_cancel₀ x ht.ne'
  have hBe : β*t=e := div_mul_cancel₀ e ht.ne'
  have hv := identidad_coeficientes_B g α β t
  dsimp only at hv ⊢
  rw [hAx,hBe] at hv
  rw [hv,abs_mul,abs_of_nonneg (mul_nonneg hx.le (sq_nonneg t))]
  have hc := hh g α β t (by linarith) (by rw [abs_of_nonneg hα.1]; linarith [hα.2])
    (by rw [abs_of_nonneg hβ.1]; linarith [hβ.2]) (by rw [abs_of_pos ht]; dsimp [t]; linarith)
  calc
    _ ≤ (x*t^2)*A := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by dsimp [t]; ring

end Erdos725.Articulo2
