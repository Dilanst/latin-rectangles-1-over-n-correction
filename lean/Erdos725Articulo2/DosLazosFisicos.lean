import Erdos725Articulo2.CicloAlternado
import Erdos725Articulo1.BaseFisicaF3

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas Erdos725.Articulo1.CoefResidual
open scoped Matrix.Norms.L2Operator
open private suma_diag_cuadrado suma_diag_mixta suma_cubos_K resolvente suma_col_mul from Erdos725Articulo1.CoefResidual

namespace Erdos725.Articulo2

/-- La covarianza en la integral gamma es el resolvente real del bloque escalado. -/
theorem covarianza_bloque_escalado {n : ℕ} (D : Mat n) (s : ℝ) (hr : ‖s • (D-U n)‖ < 1) :
    covFisica D s = K (s • (D-U n)) := by
  have he : s • Propagador.simetrico D =
      Matrix.fromBlocks 0 (s • (D-U n)) (s • (D-U n))ᵀ 0 := by
    ext i j
    cases i <;> cases j <;> simp [Propagador.simetrico]
  rw [covFisica,he]
  exact forma_bloques _ hr

private theorem cubos_resolvente_binario {n : ℕ} (x : Mat n) (hr : ‖x‖ < 1) {a t : ℝ}
    (hcol : ∀ j, ∑ i, x i j=0) (hb : ∀ i j, x i j^2 = t+a*x i j) :
    SumaCubo (x*G x)=SumaCubo x+3*a*T x+
      3*(∑ i, ∑ j, x i j*(Q x i j)^2)+SumaCubo (Q x) := by
  have he := congrArg (fun M : Mat n => x*M) (resolvente x hr).1
  change x*G x=x*(1+B x*G x) at he
  rw [mul_add,mul_one] at he
  change x*G x=x+Q x at he
  have hz : (∑ i, ∑ j, Q x i j)=0 := by
    rw [sum_comm]; exact sum_eq_zero (fun j _ => suma_col_mul x _ hcol j)
  have ht : (∑ i, ∑ j, x i j*Q x i j)=T x := by
    rw [sum_comm]; change (xᵀ*Q x).trace=T x
    simp only [Q,←Matrix.mul_assoc,T,sq,B]
  have hm : (∑ i, ∑ j, x i j^2*Q x i j)=a*T x := by
    simp only [hb,add_mul,mul_assoc,sum_add_distrib,←mul_sum,hz,ht,mul_zero,zero_add]
  have hpow (u v : ℝ) : (u+v)^3=u^3+3*(u^2*v)+3*(u*v^2)+v^3 := by ring
  rw [he]
  simp only [SumaCubo,add_apply,hpow,sum_add_distrib,←mul_sum,hm]
  ring

/-- Fórmula física de los dos lazos para cualquier s de la ventana. Se conservan
los cinco sumandos de Rem y la traza exacta del resolvente. -/
theorem dos_lazos_escalados {n m : ℕ} {R : Fin m→Equiv.Perm (Fin n)} (hR : EsLatino R)
    (hm : m<n) (s : ℝ) (hr : ‖s • Centrada R‖ < 1) :
    let g := Razon m n
    let x := s • Centrada R
    (coefFisico (Normalizada R) s).re/n =
      (-(3/2)*s^4*g^2+(2/3)*s^3*g*(g-1))/n+
      (-3*s^2*g+2*s*(g-1))*T x/n+Rem x (s^2*g)/n := by
  let b := Centrada R
  let g := Razon m n
  let x := s • b
  have hN : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hrow (i) : ∑ j, x i j=0 := by
    simp only [x,smul_apply,smul_eq_mul,←mul_sum,b,centrada_fila_cero hR hm,mul_zero]
  have hcol (j) : ∑ i, x i j=0 := by
    simp only [x,smul_apply,smul_eq_mul,←mul_sum,b,centrada_columna_cero hR hm,mul_zero]
  have hB : B x = (s^2) • B b := by
    simp only [x,B,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]
  have ht : (B x).trace=s^2*g := by
    rw [hB,trace_smul]; exact congrArg (fun z : ℝ => s^2*z) (traza_gram hR hm)
  have hb (i j) : x i j^2 = s^2*(g/(n:ℝ)^2)+(s*((g-1)/n))*x i j := by
    simp only [x,smul_apply,smul_eq_mul,mul_pow,b,haz_doble_binario hm i j]
    dsimp only [g]; ring
  have h3 : SumaCubo x=s^3*g*(g-1)/n := by
    obtain ⟨_,hh,_⟩ := momentos_binarios hR hm
    simp only [SumaCubo,x,smul_apply,smul_eq_mul,mul_pow,←mul_sum,b,hh]
    dsimp only [g]; ring
  have hdiag := suma_diag_cuadrado x (s^2*g) (by omega) hr ht
  have hmix := suma_diag_mixta x (s^2*g) hr hrow hcol
  have hsum := suma_cubos_K x
  rw [cubos_resolvente_binario x hr hcol hb,h3] at hsum
  change (coefFisico (Normalizada R) s).re/n=_
  rw [←base_exceso_fisico (by omega),covarianza_bloque_escalado (Normalizada R) s hr]
  change baseExceso (K x)=_
  unfold baseExceso
  simp only [sum_add_distrib,mul_assoc (1/2:ℝ),←mul_sum]
  rw [hmix,hdiag]
  change _ + ((1/3:ℝ)*SumaCubo (K x)+_) = _
  rw [hsum]
  unfold Rem
  change _=(-(3/2)*s^4*g^2+(2/3)*s^3*g*(g-1))/n+
    (-3*s^2*g+2*s*(g-1))*T x/n+_/n
  field_simp
  ring

end Erdos725.Articulo2
