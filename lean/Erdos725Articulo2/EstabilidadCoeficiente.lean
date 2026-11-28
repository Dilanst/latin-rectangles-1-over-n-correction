import Erdos725Articulo2.A17Terminos
import Erdos725Articulo2.R0DeEstabilidad

open Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

open FormaA17

/-- A.17 de I: retirar una o dos líneas cambia el coeficiente de torre en O(K⁻¹).
El coeficiente se evalúa en los dos escalados físicos. -/
theorem estabilidad_coeficiente_menor : EstabilidadCoeficienteMenor := by
  intro M γ hM hγ hg
  obtain ⟨N,H,hH,entradas⟩ := entradas_A17 hM hγ hg
  let J := 6*gradoUno H
  let T := 6*(6*gradoDos H)
  let V := sumaCubica H
  let U := (3/4:ℝ)*(6*gradoDos H)+(1/2)*V+(1/3)*(V+V)+2*V+(2/3)*V
  let C := T+(1/2)*(2*J*J)+(3/2)*J+3*U
  have hJ : 0 ≤ J := by dsimp [J,gradoUno]; positivity
  have hT : 0 ≤ T := by dsimp [T,gradoDos,gradoUno]; positivity
  have hV : 0 ≤ V := by dsimp [V,sumaCubica,gradoTres,gradoDos,gradoUno]; positivity
  have h2 : 0 ≤ gradoDos H := by dsimp [gradoDos,gradoUno]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  refine ⟨max 4 N,C,by dsimp [C]; positivity,?_⟩
  intro k K r hn hkr hr D f g hD hu hs x y hQ
  have hK0 : 0<K := by omega
  have hK : (0:ℝ)<K := by exact_mod_cast hK0
  have hkK : k ≤ K := by omega
  have hKr : K ≤ k+2 := by omega
  obtain ⟨hgap,hinput⟩ := entradas (by omega) hkr hr D f g hD hu hs x y hQ
  obtain ⟨hj,ht,hquad,hq,hi,hd,hby,hy⟩ := cotas_sumas hK0 hkK hKr hH hinput
  have hsq := hj.producto hj hK hJ hJ
  have hbase := (ht.suma (hsq.escalar (1/2:ℝ))).suma (hj.escalar (-(3/2):ℝ))
  have hinner := ((((hquad.escalar (-(3/4):ℝ)).suma (hq.escalar (1/2:ℝ))).suma
    ((hi.suma hd).escalar (-(1/3):ℝ))).suma (hby.escalar 2)).suma (hy.escalar (2/3:ℝ))
  norm_num only [abs_neg,abs_div,abs_one,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<4)] at hbase hinner
  have hinner' := hinner.prefactor (k:=(k:ℝ)) hK (Nat.cast_nonneg k)
    (by exact_mod_cast hkK) (by have hh : (K:ℝ) ≤ k+2 := by exact_mod_cast hKr
                                linarith) hU
  have hbound := (hbase.suma hinner').retenida ()
  rw [abs_sub_comm]
  rw [forma (hs.trans_lt (by linarith)),forma hgap]
  change |(_-1/12)-(_-1/12)| ≤ C/K
  rw [sub_sub_sub_cancel_right]
  simpa only [C,T,J,U,V,gradoUno,gradoDos,gradoTres,sumaCubica,Nat.zero_add,pow_one] using hbound

/-- (R0) de II, con el coeficiente de A.17 de esta sección. -/
theorem R0 : HipR0 := R0_de_estabilidad_coeficiente estabilidad_coeficiente_menor

end Erdos725.Articulo2
