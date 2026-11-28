import Erdos725Articulo2.CuadrilaterosFisicos
import Erdos725Articulo2.FaltasCinco
import Erdos725Articulo2.SegundoDefectoArbol
import Erdos725Articulo2.ColaPotenciasSoporte

open Finset
namespace Erdos725.Articulo2

theorem potencia_cinco {a n : ℕ} (ha : 2≤a) {G : Soporte n} (hG : G ∈ soportesRegulares a n) :
    (n:ℝ)*paseosArbol a 10 0 - ((raicesMu G).map (fun θ => θ^5)).sum ≤ 40*(a:ℝ)*ciclosCuatro G := by
  let H := grafoSoporte G
  have hd (v : VerticeSoporte n) : (H.vecinos v).card=a := grados_grafo_soporte hG v
  have hv (v : VerticeSoporte n) : (paseosArbol a 10 0 : ℝ)-H.vueltasRaiz 5 univ v ≤
      9*(a:ℝ)*H.cuadrilateros v + ∑ w ∈ H.vecinos v, (H.cuadrilateros w:ℝ) := by
    have h := H.segundo_defecto (fun u => (hd u).le) 3 univ v a le_rfl (by rw [H.iniciales,hd])
      (H.tres_niveles_completos hd (soporte_sin_triangulos G) v)
    rw [H.faltas_cuatro ha hd (soporte_sin_triangulos G),vueltasRegulares_eq_paseosArbol] at h
    have hf := faltas_cinco_vecinos ha hG v
    have hf' : (H.faltasNivel a 5 univ v a:ℝ) ≤ ∑ w ∈ H.vecinos v, (H.cuadrilateros w:ℝ) := by exact_mod_cast hf
    change (paseosArbol a 10 0:ℝ)-H.vueltasRaiz 5 univ v ≤ (((2*3+3)*a:ℕ):ℝ)*H.cuadrilateros v+H.faltasNivel a 5 univ v a at h
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h
    rw [show (2*3+3:ℝ)=9 by norm_num] at h
    exact h.trans (add_le_add le_rfl hf')
  have hsum := sum_le_sum (s:=univ) (fun v _ => hv v)
  have hC : (∑ v : VerticeSoporte n, (H.cuadrilateros v : ℝ))=8*ciclosCuatro G := by
    exact_mod_cast cuadrilateros_total G
  have hN : (∑ v : VerticeSoporte n, ∑ w ∈ H.vecinos v, (H.cuadrilateros w : ℝ)) =
      (a:ℝ)*∑ v : VerticeSoporte n, (H.cuadrilateros v:ℝ) := by
    exact_mod_cast suma_sobre_vecinos H hd H.cuadrilateros
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,
    sum_add_distrib,← mul_sum,hN,hC,Nat.cast_add] at hsum
  rw [godsil_soporte ha hG]
  change (n:ℝ)*paseosArbol a 10 0-(∑ v : VerticeSoporte n,(H.vueltasRaiz 5 univ v:ℝ))/2 ≤ _
  linarith only [hsum]

/-- Coeficientes exactos y cotas que entran en la expansión uniforme de una fila. -/
theorem potencias_para_expansion {a n : ℕ} (ha : 2≤a) {G : Soporte n} (hG : G ∈ soportesRegulares a n) :
    let p (r : ℕ) := ((raicesMu G).map (fun θ => θ^r)).sum
    let w (r : ℕ) := (paseosArbol a (2*r) 0 : ℝ)
    (∀ r ≤ 3, p r=n*w r) ∧
    (n:ℝ)*w 4-p 4=4*ciclosCuatro G ∧
    (0 ≤ (n:ℝ)*w 5-p 5 ∧ (n:ℝ)*w 5-p 5 ≤ 40*(a:ℝ)*ciclosCuatro G) ∧
    ∀ r, 0 ≤ (n:ℝ)*w r-p r ∧ (n:ℝ)*w r-p r ≤ n*(4*(a:ℝ))^r := by
  exact ⟨fun _ hr => potencias_tres_primeras ha hG hr,potencia_cuatro ha hG,
    ⟨(cola_potencias ha hG 5).1,potencia_cinco ha hG⟩,cola_potencias ha hG⟩

/-- Cota lineal para c₄ con constante uniforme en todos los soportes de grado a. -/
theorem ciclosCuatro_lineal {a n : ℕ} (ha : 2≤a) {G : Soporte n} (hG : G ∈ soportesRegulares a n) :
    (ciclosCuatro G : ℝ) ≤ n*((4*(a:ℝ))^4/4) := by
  have he := potencia_cuatro ha hG
  have hp := (potencia_le_arbol ha hG 4).1
  have hw : (paseosArbol a 8 0 : ℝ) ≤ (4*(a:ℝ))^4 := by exact_mod_cast paseosArbol_le_potencia a 4
  have hn := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [he,hp,hn]


end Erdos725.Articulo2
