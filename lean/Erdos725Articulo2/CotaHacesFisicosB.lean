import Erdos725Articulo2.ErrorHacesInyectivos
import Erdos725Articulo2.ValoresHacesPrincipales
import Erdos725Articulo2.AlgebraTresLazosB
import Erdos725Articulo2.ReemplazoClaseFisica

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.CoefResidual
open private cotas_nucleo_principal from Erdos725Articulo2.ReemplazoClaseFisica
open private cruzado_simetrico from Erdos725Articulo2.CicloPrincipalEtiquetado
open private diagonal_principal from Erdos725Articulo2.PatronesPrincipales

namespace Erdos725.Articulo2

private theorem fuera_diagonal_principal {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (s d : ℝ)
    (i j : Fin n⊕Fin n) (h : i≠j) : nucleoPrincipal b s d i j=nucleoPrincipal b s 0 i j := by
  cases i <;> cases j <;> simp_all [nucleoPrincipal]

/-- Evaluación física de los soportes de tres y de cuatro líneas. Las únicas
aproximaciones en esta cota son las asignaciones que repiten una línea. -/
theorem cota_haces_fisicos_B : CotaHacesTresCuatroB := by
  intro M hM
  let A := 4*M
  have hA : 0≤A := by dsimp only [A]; linarith
  refine ⟨48*945*A^5/72+48*10395*A^6/1944,by positivity,?_⟩
  intro m n R hn hR hmn hg s hS
  let g := Razon m n
  let d := -s^2*g/n
  let b := Centrada R
  let V := nucleoPrincipal b s d
  let W := nucleoPrincipal b s 0
  let H := 2*s^3*g*(g-1)/n
  have hcard : Fintype.card (Fin n⊕Fin n)=2*n := by simp; omega
  have hs : Vᵀ=V := by simp [V,nucleoPrincipal,fromBlocks_transpose]
  have hd (i) : V i i=d := diagonal_principal b s d i
  have ho (i j) : i≠j → V i j=W i j := fuera_diagonal_principal b s d i j
  have hV (i j) : |V i j|≤A/n := cotas_nucleo_principal hmn hM hg hS i j
  let k : Fin n⊕Fin n := Sum.inl ⟨0,by omega⟩
  have hD : |d|≤A/n := (hd k) ▸ hV k k
  have hw (i j) : |W i j|≤A/n := by
    by_cases h : i=j
    · subst j
      rw [show W i i=0 from diagonal_principal b s 0 i,abs_zero]
      exact div_nonneg hA (Nat.cast_nonneg _)
    · rw [←ho i j h]
      exact hV i j
  have h := error_tres_cuatro_vertices hn hcard V W hs (cruzado_simetrico b s) hA hD hw hd ho
  obtain ⟨h3,h4⟩ := valores_libres_tres_cuatro hR hmn s d
  change suma3Lineas (momentoLibre433 W d)=18*(2*n)*d^2*H at h3
  change suma4Lineas (momentoLibre3333 W d)=108*H^2+1944*2*s^6*((g-1)/n)^2*Eps b at h4
  rw [h3,h4] at h
  dsimp only
  simpa only [V,b,d,H,g,mul_assoc] using h

end Erdos725.Articulo2

