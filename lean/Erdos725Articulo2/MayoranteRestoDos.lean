import Erdos725Articulo2.RestoDosLazos

open Matrix Erdos725.Articulo1.CoefResidual
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

private theorem comparar_diagonal {G v t A h Y : ℝ} (hg : 0≤G) (hv : 0≤v) (ht : 0≤t)
    (hg' : G≤A) (hv' : v≤A*h) (ht' : t≤A*Y) : G^2*v*t ≤ A^2*(A*h)*(A*Y) := by
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hg hg' 2) hv' hv (sq_nonneg _))
    ht' ht (mul_nonneg (sq_nonneg _) (hv.trans hv'))

private theorem comparar_cubos {G v t t4 f A h E Y F : ℝ} (hg : 0≤G) (hv : 0≤v)
    (ht : 0≤t) (ht4 : 0≤t4) (hg' : G≤A) (hv' : v≤A*h)
    (ht' : t≤A*E) (ht4' : t4≤A*Y) (hf : f≤A*F) :
    3*((G+1)*v)^2*t+4*f+4*((G+1)*v)*(G^2*t4)≤
    3*((A+1)*(A*h))^2*(A*E)+4*(A*F)+4*((A+1)*(A*h))*(A^2*(A*Y)) := by
  have hA := hg.trans hg'
  have hah := hv.trans hv'
  gcongr

set_option maxHeartbeats 700000 in
/-- Uniformiza los coeficientes de la estimación física conservando sólo los
tres órdenes que se integran separadamente. -/
theorem mayorante_resto_dos {A : ℝ} (hA : 0≤A) :
    ∃ C : ℝ, 0≤C ∧ ∀ {n : ℕ} (b : Mat n) {v u h E Y F F' : ℝ},
      0≤v → 0≤u → 0≤h → 0≤E → 0≤Y → 0≤F → 0≤F' →
      ‖b‖ < 1 → v≤A*h → u≤A*h → ‖b‖/(1-‖b‖)≤A →
      Gamma b≤A → Gamma bᵀ≤A →
      0≤T b → 0≤T bᵀ → T b≤A*E → T bᵀ≤A*E →
      0≤((B b)^3).trace → 0≤((B bᵀ)^3).trace →
      ((B b)^3).trace≤A*Y → ((B bᵀ)^3).trace≤A*Y →
      0≤((B b)^4).trace → 0≤((B bᵀ)^4).trace →
      ((B b)^4).trace≤A*Y → ((B bᵀ)^4).trace≤A*Y →
      cubosFueraDiagonal (B b)≤A*F → cubosFueraDiagonal (B bᵀ)≤A*F' →
      cotaRestoDos b v u≤C*(h*Y+h^2*E+F+F') := by
  let a := (3/4+A/2)*(2*A^4)+(8/3)*((A+1)*A^4)+(2*A+(2/3)*A^2)*A^3
  let d := 2*((A+1)*A)^2*A
  let e := (4/3)*A
  have ha : 0≤a := by dsimp [a]; positivity
  have hd : 0≤d := by dsimp [d]; positivity
  have he : 0≤e := by dsimp [e]; positivity
  refine ⟨a+d+e,by positivity,?_⟩
  intro n b v u h E Y F F' hv hu hh hE hY hF hF' hr hv' hu' hw hG hG' hT hT' hTE hTE' h3 h3' hY1 hY2 h4 h4' hY3 hY4 hB hB'
  have hG0 := (gamma_pos b hr).le
  have hGt0 := (gamma_pos bᵀ (by simpa only [show ‖bᵀ‖=‖b‖ from Matrix.l2_opNorm_conjTranspose b] using hr)).le
  have hw0 : 0≤‖b‖/(1-‖b‖) := div_nonneg (norm_nonneg _) (sub_pos.mpr hr).le
  let D := A^2*(A*h)*(A*Y)
  let Z (f : ℝ) := 3*((A+1)*(A*h))^2*(A*E)+4*(A*f)+4*((A+1)*(A*h))*(A^2*(A*Y))
  have hdiag : cotaDiagonalDos b v≤D+D := by
    exact add_le_add (comparar_diagonal hG0 hv h3 hG hv' hY1)
      (comparar_diagonal hGt0 hv h3' hG' hv' hY2)
  have hcub (x : Mat n) (f : ℝ) (h0 : 0≤Gamma x) (h₁ : Gamma x≤A)
      (ht0 : 0≤T x) (hg : T x≤A*E) (hy0 : 0≤((B x)^4).trace)
      (hy : ((B x)^4).trace≤A*Y) (hb : cubosFueraDiagonal (B x)≤A*f) :
      cotaCubosResolvente x v≤Z f := by
    exact comparar_cubos h0 hv ht0 hy0 h₁ hv' hg hy hb
  have hdz : 0≤cotaDiagonalDos b v := by dsimp [cotaDiagonalDos]; positivity
  have hmain : cotaRestoDos b v u ≤
      (3/4+A/2)*(D+D)+(Z F+Z F')/3+(2*(A*h)+2/3*A*(A*h))*(A^2*(A*Y)) := by
    have hc1 := hcub b F hG0 hG hT hTE h4 hY3 hB
    have hc2 := hcub bᵀ F' hGt0 hG' hT' hTE' h4' hY4 hB'
    have h1 : 3/4+‖b‖/(1-‖b‖)/2≤3/4+A/2 := by linarith
    have h2 : 2*u+2/3*Gamma b*v≤2*(A*h)+2/3*A*(A*h) := by
      nlinarith only [hu',mul_le_mul hG hv' hv hA]
    have h3' : Gamma b^2*((B b)^3).trace≤A^2*(A*Y) :=
      mul_le_mul (pow_le_pow_left₀ hG0 hG 2) hY1 h3 (sq_nonneg _)
    exact add_le_add (add_le_add (mul_le_mul h1 hdiag hdz (by positivity))
      (div_le_div_of_nonneg_right (add_le_add hc1 hc2) (by norm_num)))
      (mul_le_mul h2 h3' (mul_nonneg (sq_nonneg _) h3) (by positivity))
  apply hmain.trans
  have heq : (3/4+A/2)*(D+D)+(Z F+Z F')/3+(2*(A*h)+2/3*A*(A*h))*(A^2*(A*Y))=
      a*(h*Y)+d*(h^2*E)+e*(F+F') := by dsimp [D,Z,a,d,e]; ring
  rw [heq]
  calc
    _ ≤ (a+d+e)*(h*Y)+(a+d+e)*(h^2*E)+(a+d+e)*(F+F') := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hd,he]) (mul_nonneg hh hY))
        (mul_le_mul_of_nonneg_right (by linarith only [ha,he]) (mul_nonneg (sq_nonneg h) hE)))
        (mul_le_mul_of_nonneg_right (by linarith only [ha,hd]) (add_nonneg hF hF'))
    _ = _ := by rw [←mul_add,←mul_add,←add_assoc]

end Erdos725.Articulo2
