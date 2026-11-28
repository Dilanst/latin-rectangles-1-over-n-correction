import Erdos725Articulo2.EtiquetasOrdenadas
import Erdos725Articulo2.ComposicionesExcesoDos

open Finset Matrix Erdos725.Articulo1.Diagramas
open private uniforme elegidos elegidos_toFinset peso_uniforme patas_uniforme from Erdos725Articulo1.ExcesoConcreto
open private grados_uniformes_tipo from Erdos725Articulo2.ComposicionesExcesoDos

namespace Erdos725.Articulo2

theorem permuta_etiquetas_soporte {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℕ} (f : Fin v↪ι) :
    (elegidos (univ.map f)).Perm (List.ofFn f) := by
  apply List.perm_of_nodup_nodup_toFinset_eq (univ.nodup_toList.filter _) (List.nodup_ofFn.mpr f.injective)
  change (elegidos (univ.map f)).toFinset=_
  rw [elegidos_toFinset]
  ext a
  simp

noncomputable def patasCuatroCubicos {ι : Type*} (f : Fin 4→ι) :=
  (List.ofFn f).flatMap (List.replicate 3)

/-- Los cuatro vértices cúbicos de la clase física se convierten exactamente
en una suma sobre asignaciones inyectivas de cuatro líneas, con el factor 4!. -/
theorem contribucion_cuatro_cubicos {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) (hs : Vᵀ=V) :
    contribucionTipoDos V tipoCubicos=
      (1/1944)*∑ f : Fin 4↪ι, wick V 6 (patasCuatroCubicos f) := by
  let w (S : Finset ι) := pesoGrados (gradosTipo (j:=2) tipoCubicos S)*
    wick V 6 (patasGrados (gradosTipo (j:=2) tipoCubicos S))
  have hone (f : Fin 4↪ι) : w (univ.map f)=(1/81)*wick V 6 (patasCuatroCubicos f) := by
    let S := univ.map f
    have hc : S.card=4 := by simp [S]
    have hdeg : gradosTipo (j:=2) tipoCubicos S=uniforme S 3 :=
      grados_uniformes_tipo tipoCubicos 3 (by intro i; fin_cases i <;> rfl) S hc
    change pesoGrados (gradosTipo (j:=2) tipoCubicos S)*wick V 6 (patasGrados (gradosTipo (j:=2) tipoCubicos S))=_
    rw [hdeg,peso_uniforme,patas_uniforme,hc,primeros_phi.2.2.2.1]
    norm_num
    apply wick_permuta_patas V hs _ (List.Perm.flatMap_right (List.replicate 3) (permuta_etiquetas_soporte f))
    have hlen : (patasGrados (gradosTipo (j:=2) tipoCubicos S)).length=2*(tipoCubicos.length+2) := by
      rw [longitud_patas,suma_grados_tipo _ _ hc]
    rw [hdeg,patas_uniforme] at hlen
    exact hlen
  have he := etiquetas_soportes_ordenados 4 w
  change (∑ f : Fin 4↪ι, w (univ.map f))=(Nat.factorial 4) • contribucionTipoDos V tipoCubicos at he
  simp only [hone,←mul_sum,nsmul_eq_mul] at he
  norm_num at he
  linarith

end Erdos725.Articulo2
