import Erdos725Articulo2.ComposicionesExcesoDos

open Finset Matrix Erdos725.Articulo1.Diagramas
open private uniforme peso_uniforme patas_uniforme elegidos_dos dos_veces from Erdos725Articulo1.ExcesoConcreto
open private grados_uniformes_tipo from Erdos725Articulo2.ComposicionesExcesoDos

namespace Erdos725.Articulo2

/-- Desarrollo físico exacto de la composición (4,4); el factor 1/32 contiene
el peso cuadrático del vértice, y el cociente por dos orientaciones del soporte. -/
theorem contribucion_cuatro_cuatro {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) (hV : Vᵀ=V) :
    contribucionTipoDos V tipoCuatroCuatro =
      (1/32)*∑ a, ∑ b∈univ.erase a,
        (9*V a a^2*V b b^2+72*V a a*V a b^2*V b b+24*V a b^4) := by
  let c := tipoCuatroCuatro
  let w (S : Finset ι) := pesoGrados (gradosTipo (j:=2) c S)*wick V 4 (patasGrados (gradosTipo (j:=2) c S))
  let k (a b : ι) := 9*V a a^2*V b b^2+72*V a a*V a b^2*V b b+24*V a b^4
  have hs (a b : ι) : V b a=V a b := congrArg (fun M : Matrix ι ι ℝ => M a b) hV
  have hone (a b : ι) (hab : a≠b) : w {a,b}=(1/16)*k a b := by
    have hcard : ({a,b}:Finset ι).card=2 := by simp [hab]
    have hd : gradosTipo (j:=2) c {a,b}=uniforme {a,b} 4 :=
      grados_uniformes_tipo c 4 (by intro i; fin_cases i <;> rfl) _ hcard
    dsimp only [w]
    rw [hd,peso_uniforme,patas_uniforme,hcard,primeros_phi.2.2.2.2]
    rcases elegidos_dos a b hab with h | h
    · rw [h]
      change ((-1/4:ℚ):ℝ)^2*wick V 4 [a,a,a,a,b,b,b,b]=_
      rw [wick_cuatro_cuatro]
      dsimp only [k]; norm_num
    · rw [h]
      change ((-1/4:ℚ):ℝ)^2*wick V 4 [b,b,b,b,a,a,a,a]=_
      rw [wick_cuatro_cuatro,hs a b]
      dsimp only [k]; push_cast; ring
  have hsum := dos_veces w
  change (∑ a, ∑ b∈univ.erase a, w {a,b})=2 • contribucionTipoDos V c at hsum
  have hab : (∑ a, ∑ b∈univ.erase a, w {a,b})=(1/16)*∑ a, ∑ b∈univ.erase a, k a b := by
    simp only [mul_sum]
    exact sum_congr rfl (fun a _ => sum_congr rfl (fun b hb => hone a b (mem_erase.mp hb).1.symm))
  rw [hab,nsmul_eq_mul] at hsum
  change contribucionTipoDos V c=(1/32)*∑ a, ∑ b∈univ.erase a, k a b
  linarith

end Erdos725.Articulo2
