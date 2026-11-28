import Erdos725Articulo2.CubosResolventeFisico
import Erdos725Articulo2.CruceResolventeFisico
import Erdos725Articulo2.DosLazosFisicos

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.CoefResidual
open scoped Matrix.Norms.L2Operator
open private izq_trans norm_trans cota_suma_ponderada cota_suma_cubos from Erdos725Articulo1.CoefResidual

namespace Erdos725.Articulo2

noncomputable def cotaCubosResolvente {n : ℕ} (b : Mat n) (v : ℝ) : ℝ :=
  3*((Gamma b+1)*v)^2*T b+4*cubosFueraDiagonal (B b)+
    4*((Gamma b+1)*v)*(Gamma b^2*((B b)^4).trace)

noncomputable def cotaDiagonalDos {n : ℕ} (b : Mat n) (v : ℝ) : ℝ :=
  Gamma b^2*v*((B b)^3).trace+Gamma bᵀ^2*v*((B bᵀ)^3).trace

noncomputable def cotaRestoDos {n : ℕ} (b : Mat n) (v u : ℝ) : ℝ :=
  (3/4+‖b‖/(1-‖b‖)/2)*cotaDiagonalDos b v+
  (cotaCubosResolvente b v+cotaCubosResolvente bᵀ v)/3+
  (2*u+2/3*Gamma b*v)*(Gamma b^2*((B b)^3).trace)

/-- Identifica la parte determinista de los cinco términos de Rem:
las dos diagonales de los bloques con signo negativo contribuyen −2nv³/3. -/
theorem resto_dos_lazos_cuadratico {n : ℕ} (hn : 0<n) (b : Mat n) (hr : ‖b‖ < 1)
    {q v u : ℝ} (hv : 0≤v) (hq : q/n=v) (hu : 0≤u) (hb : ∀ i j, |b i j|≤u)
    (hf : ∀ i, (b*bᵀ) i i=v) (hc : ∀ j, B b j j=v) :
    |Rem b q/n+2/3*n*v^3|≤cotaRestoDos b v u := by
  have hN : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hrt : ‖bᵀ‖ < 1 := (norm_trans b).trans_lt hr
  have hct (i) : B bᵀ i i=v := by simpa only [B,transpose_transpose] using hf i
  let d := D b q
  let S := ∑ a, d a^2
  let Z := cotaDiagonalDos b v
  let w := ‖b‖/(1-‖b‖)
  let C := Gamma b^2*((B b)^3).trace
  have hw : 0≤w := div_nonneg (norm_nonneg _) (sub_pos.mpr hr).le
  have hS0 : 0≤S := sum_nonneg (fun a _ => sq_nonneg _)
  have hq0 : 0≤Gamma b*v := mul_nonneg (gamma_pos b hr).le hv
  have hS : S≤Z := by
    have hIt := diagonales_resolvente_dos_lazos bᵀ hrt hct
    have hId := diagonales_resolvente_dos_lazos b hr hc
    dsimp only [S,d,Z,cotaDiagonalDos,D,K]
    simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₂,neg_apply,neg_neg,hq,izq_trans b hr]
    linarith
  have hc1 := cubos_resolvente_diagonal_constante b hr hv hc
  have hc2 := cubos_resolvente_diagonal_constante bᵀ hrt hv hct
  have hsum : |SumaCubo (Izq b)+SumaCubo (Der b)-2*n*v^3|≤
      cotaCubosResolvente b v+cotaCubosResolvente bᵀ v := by
    rw [izq_trans b hr,show SumaCubo (Der bᵀ)+SumaCubo (Der b)-2*n*v^3=
      (SumaCubo (Der b)-n*v^3)+(SumaCubo (Der bᵀ)-n*v^3) by ring]
    exact (abs_add_le ..).trans (add_le_add hc1 hc2)
  have hK : ‖K b‖≤w := (forma_bloques b hr) ▸ norma_resolvente_bloque b hr
  have hform : |∑ a, ∑ c, d a*K b a c*d c|≤w*Z :=
    (forma_cuadratica_le_norma (K b) d).trans (mul_le_mul hK hS hS0 hw)
  have hcros : (∑ i, ∑ j, Q b i j^2)≤C := correccion_cruzada_dos_lazos b hr
  have hmix := (cota_suma_ponderada (x:=Q b) hb).trans (mul_le_mul_of_nonneg_left hcros hu)
  have hQ := (cota_suma_cubos (entrada_correccion_cruzada b hr hv hf hc)).trans
    (mul_le_mul_of_nonneg_left hcros hq0)
  have he : Rem b q/n+2/3*n*v^3 =
      -(3/4)*S+(∑ a, ∑ c, d a*K b a c*d c)/2-
      (SumaCubo (Izq b)+SumaCubo (Der b)-2*n*v^3)/3+
      2*(∑ i, ∑ j, b i j*Q b i j^2)+(2/3)*SumaCubo (Q b) := by
    dsimp only [Rem,S,d]; field_simp; ring
  rw [he]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) le_rfl).trans
  apply (add_le_add (add_le_add (abs_sub ..) le_rfl) le_rfl).trans
  apply (add_le_add (add_le_add (add_le_add (abs_add_le ..) le_rfl) le_rfl) le_rfl).trans
  simp only [abs_mul,abs_neg,abs_div,abs_of_nonneg hS0,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<4)]
  dsimp only [cotaRestoDos]
  change 3/4*S+_/2+_/3+2*_+2/3*_≤(3/4+w/2)*Z+_+(2*u+2/3*Gamma b*v)*C
  linarith only [hS,hform,hsum,hmix,hQ]

end Erdos725.Articulo2
