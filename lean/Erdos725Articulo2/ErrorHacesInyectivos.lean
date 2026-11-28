import Erdos725Articulo2.MomentosLibresFisicos
import Erdos725Articulo2.TresVerticesMixtos
import Erdos725Articulo2.SumasLineasLibres

open Finset Matrix
open private equivalenciaInyectivas from Erdos725Articulo2.ColisionesTresLazos

namespace Erdos725.Articulo2

private theorem descartar_colisiones {ι : Type*} [Fintype ι] {n v : ℕ} (hn : 2≤n) (hv : 1≤v) (hv' : v≤4)
    (hc : Fintype.card ι=2*n) (F : (Fin v→ι)→ℝ) {C : ℝ} (hC : 0≤C)
    (h : ∀ x, |F x|≤C/(n:ℝ)^(v+2)) :
    |(∑ x : Fin v↪ι, F x)-(∑ x, F x)|≤48*C/(n:ℝ)^3 := by
  classical
  rw [abs_sub_comm,←(equivalenciaInyectivas (Fin v) ι).sum_comp (fun x : Fin v↪ι => F x)]
  exact error_colisiones_tres_lazos hn hv hv' hc F hC h

/-- Los dos términos restantes de la clase física admiten etiquetas libres con
un resto determinista y explícito de orden n⁻³, uniforme en la covarianza. -/
theorem error_tres_cuatro_vertices {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hn : 2≤n) (hcard : Fintype.card ι=2*n) (V W : Matrix ι ι ℝ) (hV : Vᵀ=V) (hW : ∀ i j, W i j=W j i)
    {D A : ℝ} (hA : 0≤A) (hD : |D|≤A/n) (hw : ∀ i j, |W i j|≤A/n)
    (hd : ∀ i, V i i=D) (ho : ∀ i j, i≠j → V i j=W i j) :
    |(contribucionTipoDos V tipoCuatroTresTres+contribucionTipoDos V tipoTresCuatroTres+
      contribucionTipoDos V tipoTresTresCuatro)-(-1/72)*suma3Lineas (momentoLibre433 W D)|+
      |contribucionTipoDos V tipoCubicos-(1/1944)*suma4Lineas (momentoLibre3333 W D)| ≤
      (48*945*A^5/72+48*10395*A^6/1944)/(n:ℝ)^3 := by
  obtain ⟨h3,h4⟩ := cotas_momentos_libres (div_nonneg hA (Nat.cast_nonneg _)) hD hw hW
  let F (f : Fin 3→ι) := momentoLibre433 W D (f 0) (f 1) (f 2)
  let G (f : Fin 4→ι) := momentoLibre3333 W D (f 0) (f 1) (f 2) (f 3)
  have h3' (f : Fin 3→ι) : |F f|≤(945*A^5)/(n:ℝ)^(3+2) := by
    exact (h3 ..).trans_eq (by rw [div_pow]; ring)
  have h4' (f : Fin 4→ι) : |G f|≤(10395*A^6)/(n:ℝ)^(4+2) := by
    exact (h4 ..).trans_eq (by rw [div_pow]; ring)
  have hh3 := descartar_colisiones hn (by decide : 1≤3) (by decide) hcard F (by positivity) h3'
  have hh4 := descartar_colisiones hn (by decide : 1≤4) (by decide) hcard G (by positivity) h4'
  have hi3 (f : Fin 3↪ι) : polWick4330 V (f 0) (f 1) (f 2) (f 2)=F f := momento_inyectivo_433 V W D hd ho f
  have hi4 (f : Fin 4↪ι) : polWick3333 V (f 0) (f 1) (f 2) (f 3)=G f := momento_inyectivo_3333 V W D hd ho f
  rw [contribucion_tres_vertices_mixtos V hV,contribucion_cuatro_cubicos_polinomica V hV,
    ←suma_funciones_3,←suma_funciones_4]
  simp only [hi3,hi4,←mul_sub,abs_mul]
  change |(-1/72:ℝ)| * |(∑ f : Fin 3↪ι,F f)-(∑ f,F f)|+
    |(1/1944:ℝ)| * |(∑ f : Fin 4↪ι,G f)-(∑ f,G f)|≤_
  norm_num only [abs_of_neg (by norm_num : (-1/72:ℝ)<0),abs_of_pos (by norm_num : (0:ℝ)<1/1944)]
  apply (add_le_add (mul_le_mul_of_nonneg_left hh3 (by norm_num)) (mul_le_mul_of_nonneg_left hh4 (by norm_num))).trans_eq
  ring

end Erdos725.Articulo2

