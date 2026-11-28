import Erdos725Articulo2.MediaFisicaRadio
import Erdos725Articulo2.SublinealFina

open Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator
open private cierre_log calE_log_media from Erdos725Articulo1.CierreEstatica

namespace Erdos725.Articulo2

/-- Estimación estática en el régimen de radio pequeño. -/
theorem lestrella_cero : HipLestrellaCero := by
  intro M hM
  obtain ⟨N,C,A,hC,hA,hT⟩ := media_fisica_radio hM
  obtain ⟨N',hN'⟩ := exists_nat_ge (2*(A+C))
  refine ⟨max 1 (max N N'),2*(A+C)^2+C,by positivity,?_⟩
  intro n hn D hD hm hlo hρ
  let ρ := radioLineas D
  have hn0 : 0<n := by omega
  have hN : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hpos : 0≤ρ := (one_div_nonneg.mpr (Nat.cast_nonneg _)).trans hlo
  have hle : ρ≤1 := hρ.trans (by norm_num)
  obtain ⟨hf,hm'⟩ := hT n (by omega) D hD hm hlo hρ
  have hth : 2*(A*ρ+C*ρ)≤(n:ℝ) := by
    apply le_trans _ (hN'.trans (show (N':ℝ)≤n by exact_mod_cast (show N'≤n by omega)))
    nlinarith only [mul_le_of_le_one_right hA hle,mul_le_of_le_one_right hC hle]
  obtain ⟨hy,he⟩ := cierre_log hN (mul_nonneg hC hpos) hth hf hm'
  have hd := (det_normal_en_unidad D ((norma_radio hn0 D).trans_lt (hρ.trans_lt (by norm_num)))).1
  rw [calE_log_media D hn0 hd hy]
  apply he.trans (div_le_div_of_nonneg_right _ (sq_nonneg _))
  change 2*(A*ρ+C*ρ)^2+C*ρ ≤ (2*(A+C)^2+C)*ρ
  have hh : ρ^2≤ρ := by simpa only [pow_two] using mul_le_of_le_one_right hpos hle
  nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤2*(A+C)^2 by positivity)]

/-- Teorema S′, con la estimación estática de radio pequeño obtenida en este proyecto. -/
theorem teoremaSp_final : TeoremaSp := sublineal_fina_condicional lestrella_cero

end Erdos725.Articulo2
