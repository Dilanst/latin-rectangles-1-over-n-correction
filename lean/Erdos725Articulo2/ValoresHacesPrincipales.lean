import Erdos725Articulo2.CicloPrincipalEtiquetado

open Finset Matrix Erdos725.Articulo1
open private cruzado_simetrico from Erdos725Articulo2.CicloPrincipalEtiquetado
open private haces_principales potenciaEntrada from Erdos725Articulo2.PatronesPrincipales

namespace Erdos725.Articulo2

/-- Las sumas con etiquetas libres son dos productos desconectados y el ciclo
alternado cuya contracción binaria contiene exactamente la traza ε. -/
theorem valores_libres_tres_cuatro {m n : ℕ} {R : Fin m→Equiv.Perm (Fin n)} (hR : EsLatino R)
    (hmn : m<n) (s D : ℝ) :
    let g := Razon m n
    let b := Centrada R
    let W := nucleoPrincipal b s 0
    let H := 2*s^3*g*(g-1)/n
    suma3Lineas (momentoLibre433 W D)=18*(2*n)*D^2*H ∧
      suma4Lineas (momentoLibre3333 W D)=108*H^2+1944*2*s^6*((g-1)/n)^2*CoefResidual.Eps b := by
  let g := Razon m n
  let b := Centrada R
  let W := nucleoPrincipal b s 0
  let H := 2*s^3*g*(g-1)/n
  have hs (i j) : W i j=W j i := cruzado_simetrico b s i j
  have hf (i) : ∑ j, W i j=0 := by
    cases i <;> simp [W,nucleoPrincipal,Fintype.sum_sum_type,b,←mul_sum,centrada_fila_cero hR hmn,
      centrada_columna_cero hR hmn]
  have hc (i) : ∑ j, W j i=0 := by simpa only [hs i] using hf i
  have ht (a t u) : W a t*W a u*W t u=0 := by
    cases a <;> cases t <;> cases u <;> simp [W,nucleoPrincipal]
  have hb3 : potenciaEntrada b 3=g*(g-1)/n := (momentos_binarios hR hmn).2.1
  have h3 : (∑ a, ∑ t, W a t^3)=H := by
    have hh := haces_principales b s 0 (k:=3) (by decide)
    rw [hb3] at hh
    exact hh.trans (by dsimp only [H]; ring)
  change suma3Lineas (momentoLibre433 W D)=18*(2*n)*D^2*H ∧ suma4Lineas (momentoLibre3333 W D)=_
  rw [contraccion_libre_433 W D hf hc ht,contraccion_libre_3333 W D hf hc ht,evaluar_haces_libres W D hs,h3]
  constructor
  · simp only [suma3Lineas,hacesSinHojas433,←mul_sum,h3,sum_const,card_univ,Fintype.card_sum,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
    ring
  · rw [show cicloCuatroLineas W=s^6*cicloMultiplicidades b from ciclo_cuatro_principal b s,
        ciclo_alternado_fisico hR hmn]
    ring

end Erdos725.Articulo2

