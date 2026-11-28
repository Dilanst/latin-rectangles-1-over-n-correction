import Erdos725Articulo2.SegundoBloqueWick
import Erdos725Articulo2.PatronesPrincipales

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas
open private haces_principales diagonal_principal potenciaEntrada from Erdos725Articulo2.PatronesPrincipales

namespace Erdos725.Articulo2

/-- Cálculo exacto de las dos restas desconectadas en el núcleo principal.
Se conservan las coincidencias de líneas dentro de las sumas. -/
theorem restas_nucleo_principal {m n : ℕ} {R : Fin m→Equiv.Perm (Fin n)} (hR : EsLatino R)
    (hmn : m<n) (s : ℝ) :
    let g := Razon m n
    let V := nucleoPrincipal (Centrada R) s (-(s^2)*g/n)
    let u := (-(3/2)*s^4*g^2+(2/3)*s^3*g*(g-1))/n
    let v := (5/3)*s^6*g^3/(n:ℝ)^2
    cubicaDiagonal V = -v ∧ baseExceso V = u-v ∧
      segundoBloqueWick V=claseWickFisica V 2+v-(u-v)^2/2 := by
  let b := Centrada R
  let g := Razon m n
  let d := -(s^2)*g/n
  let V := nucleoPrincipal b s d
  let u := (-(3/2)*s^4*g^2+(2/3)*s^3*g*(g-1))/n
  let v := (5/3)*s^6*g^3/(n:ℝ)^2
  have hn : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hcard : Fintype.card (Fin n⊕Fin n)=2*n := by simp; omega
  have hd (i) : V i i=d := diagonal_principal b s d _
  have h0 : potenciaEntrada b 1=0 := by simp [potenciaEntrada,b,centrada_fila_cero hR hmn]
  have h3 : potenciaEntrada b 3=g*(g-1)/n := (momentos_binarios hR hmn).2.1
  have hsum := haces_principales b s d (k:=1) (by decide)
  simp only [pow_one,h0,mul_zero,add_zero] at hsum
  have hcub := haces_principales b s d (k:=3) (by decide)
  rw [h3] at hcub
  have hc : cubicaDiagonal V = -v := by
    dsimp only [cubicaDiagonal]
    simp only [hd,sum_const,card_univ,hcard,Nat.cast_mul,Nat.cast_ofNat,nsmul_eq_mul,d,v]
    field_simp; ring
  have hbeta : baseExceso V=u-v := by
    have he (i j) : (1/2:ℝ)*d*V i j*d=((1/2)*d^2)*V i j := by ring
    unfold baseExceso
    simp only [he,hd,sum_add_distrib,←mul_sum,sum_const,card_univ,hcard,Nat.cast_mul,Nat.cast_ofNat,nsmul_eq_mul]
    change _+(1/3*(∑ i, ∑ j, nucleoPrincipal b s d i j^3)+(1/2*d^2)*(∑ i, ∑ j, nucleoPrincipal b s d i j))=_
    rw [hsum,hcub]
    dsimp only [d,u,v]; field_simp; ring
  change cubicaDiagonal V = -v ∧ baseExceso V=u-v ∧ segundoBloqueWick V=_
  refine ⟨hc,hbeta,?_⟩
  rw [segundoBloqueWick,hc,hbeta,sub_neg_eq_add]

end Erdos725.Articulo2
