import Erdos725Articulo2.RecuentoCov22F2
import Erdos725Articulo2.VarianzaEspectral

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

/-- Varianza de la traza física, de orden n⁻⁵ᐟ², en todo el rango de densidad. -/
theorem var_epsilon_fisica_de_R0_F2 (hR0 : HipR0) : VarEpsilonFisica := by
  intro c hc0 hc
  obtain ⟨N,C,hC,h⟩ := varianza_energia_cov22_F2 hR0 hc0 hc
  let M := 1/(1-c)
  have hM : 0 ≤ M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  refine ⟨N+1,C*M^8,by positivity,?_⟩
  intro n m hn hm hmc e
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hs : m<n := by exact_mod_cast hmc.trans_lt hcn
  let d := (n:ℝ)-m
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hs)
  let α := (Razon m n)^2/n
  let F := fun R : Rect m n => Energia R.val
  let q := 1/d
  have hq : q ≤ M/n := by
    apply (div_le_div_iff₀ hd hn0).mpr
    dsimp only [M]; rw [one_div,←div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hc)]
    dsimp only [d]; linarith
  have he (R : Rect m n) : e R.val = α+q^4*F R := by
    dsimp only [e]; rw [traza_gram_cuadrado (mem_filter.mp R.property).2 hs]
    change α+F R/d^4=α+(1/d)^4*F R
    rw [_root_.one_div_pow]; ring
  have hmu : mediaLat m n e=α+q^4*mediaRect F := by
    rw [media_subtipo]
    change mediaRect (fun R : Rect m n => e R.val)=_
    simp_rw [he]; rw [mediaRect_sumaF2,mediaRect_constF2 hs.le,mediaRect_escalarF2]
  rw [media_subtipo]
  change mediaRect (fun R : Rect m n => (e R.val-mediaLat m n e)^2) ≤ _
  simp_rw [he,hmu]
  have hp (R) : (α+q^4*F R-(α+q^4*mediaRect F))^2=q^8*((F R-mediaRect F)*(F R-mediaRect F)) := by ring
  simp only [hp,mediaRect_escalarF2]
  change q^8*covRectFisicaF2 F F ≤ _
  have hvar : 0 ≤ covRectFisicaF2 F F := by unfold covRectFisicaF2 mediaRect; simp only [←sq]; positivity
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hh := mul_le_mul (pow_le_pow_left₀ hq0 hq 8) (h n m (by omega) hm hmc) hvar (by positivity)
  refine hh.trans_eq ?_
  have hr := Real.sqrt_pos.mpr hn0
  have hr2 := Real.sq_sqrt hn0.le
  field_simp
  nlinarith only [congrArg (fun x : ℝ => x*M^8*C) hr2]

end Erdos725.Articulo2
