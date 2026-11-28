import Erdos725Articulo2.DosVerticesMixtos
import Erdos725Articulo2.DosVerticesCuarticos
import Erdos725Articulo2.PatronesPrincipales

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas
open private diagonal_principal haces_principales potenciaEntrada from Erdos725Articulo2.PatronesPrincipales

namespace Erdos725.Articulo2

/-- Suma de los cuatro tipos ordenados que usan a lo sumo dos líneas.
Permanecen visibles los dos cuárticos desconectados, con 2n(2n−1) asignaciones. -/
theorem principales_uno_dos_vertices {m n : ℕ} {R : Fin m→Equiv.Perm (Fin n)} (hR : EsLatino R)
    (hmn : m<n) (s : ℝ) :
    let g := Razon m n
    let d := -(s^2)*g/n
    let V := nucleoPrincipal (Centrada R) s d
    contribucionTipoDos V tipoSeis+(contribucionTipoDos V tipoCincoTres+contribucionTipoDos V tipoTresCinco)+
      contribucionTipoDos V tipoCuatroCuatro=
      -(5/3)*(2*n)*d^3+8*d*s^3*g*(g-1)/n+
      (9/32)*(2*n)*(2*n-1)*d^4+(9/2)*d^2*s^2*g+(3/2)*s^4*(g^3-g^2+g)/(n:ℝ)^2 := by
  let b := Centrada R
  let g := Razon m n
  let d := -(s^2)*g/n
  let V := nucleoPrincipal b s d
  have hn : (n:ℝ)≠0 := by exact_mod_cast (Nat.zero_lt_of_lt hmn).ne'
  have hcard : Fintype.card (Fin n⊕Fin n)=2*n := by simp; omega
  have hd (i) : V i i=d := diagonal_principal b s d _
  have hV : Vᵀ=V := by simp [V,nucleoPrincipal,fromBlocks_transpose]
  have hpow (k : ℕ) (hk : k≠0) :
      (∑ a, ∑ j ∈ univ.erase a, V a j^k)=2*s^k*potenciaEntrada b k := by
    have h1 (a) : (∑ j∈univ.erase a,V a j^k)=(∑ j,V a j^k)-d^k := by
      have hh := sum_erase_add (univ : Finset (Fin n⊕Fin n)) (fun j => V a j^k) (mem_univ a)
      dsimp only at hh
      rw [hd] at hh; linarith
    simp only [h1,sum_sub_distrib,sum_const,card_univ,hcard,Nat.cast_mul,Nat.cast_ofNat,nsmul_eq_mul]
    change (∑ i, ∑ j, nucleoPrincipal b s d i j^k)-_=_
    rw [haces_principales b s d hk]; ring
  have h1 := hpow 1 (by decide)
  have h0 : potenciaEntrada b 1=0 := by simp [potenciaEntrada,b,centrada_fila_cero hR hmn]
  simp only [h0,pow_one,mul_zero] at h1
  obtain ⟨h2,h3,h4⟩ := momentos_binarios hR hmn
  change potenciaEntrada b 2=g at h2
  change potenciaEntrada b 3=g*(g-1)/n at h3
  change potenciaEntrada b 4=(g^3-g^2+g)/(n:ℝ)^2 at h4
  have hconst (j : Fin n⊕Fin n) : ((univ.erase j).card:ℝ)=2*(n:ℝ)-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,hcard,Nat.cast_sub (by omega)]
    norm_num
  have hmix (i j) : 45*d^2*V i j*d=(45*d^3)*V i j := by ring
  have hquart (i j) : 72*d*V i j^2*d=(72*d^2)*V i j^2 := by ring
  have hcst : 9*d^2*d^2=9*d^4 := by ring
  dsimp only
  change contribucionTipoDos V tipoSeis+(contribucionTipoDos V tipoCincoTres+contribucionTipoDos V tipoTresCinco)+_=
    -(5/3)*(2*n)*d^3+8*d*s^3*g*(g-1)/n+(9/32)*(2*n)*(2*n-1)*d^4+(9/2)*d^2*s^2*g+(3/2)*s^4*(g^3-g^2+g)/(n:ℝ)^2
  rw [contribucion_seis,contribucion_cinco_tres _ hV,contribucion_cuatro_cuatro _ hV]
  simp only [hmix,hquart,hcst,hd,sum_add_distrib,←mul_sum,sum_const,card_univ,hcard,Nat.cast_mul,Nat.cast_ofNat,
    nsmul_eq_mul,hconst,h1,hpow 2 (by decide),hpow 3 (by decide),hpow 4 (by decide),h2,h3,h4]
  field_simp; ring

end Erdos725.Articulo2
