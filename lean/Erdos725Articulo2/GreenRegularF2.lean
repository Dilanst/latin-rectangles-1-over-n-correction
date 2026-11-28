import Erdos725Articulo2.CasillaSegundoF2
import Erdos725Articulo1.IndicesSchurTorre
import Erdos725Articulo1.InversaHessiano

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

variable {n : ℕ}

private theorem escalar_incidencia (D : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) :
    operadorIncidencia (u • D) = u • operadorIncidencia D := by
  have hB : masaBloque (u • D) = u • masaBloque D := by ext i j; cases i <;> cases j <;> simp [masaBloque]
  unfold operadorIncidencia
  rw [hB,smul_add]
  congr 1
  ext i j
  simp [diagonal_apply,← mul_sum]

/-- El autovalor de la dirección de escala permanece en uno al escalar todos los pesos. -/
theorem inversa_hessiano_escaladoF2 (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hdet : IsUnit (hessianoAjustado D).det) {s : ℝ} (hs : s ≠ 0) :
    (hessianoAjustado (s • D))⁻¹ = s⁻¹ • (hessianoAjustado D)⁻¹ + (1-s⁻¹) • mediaSignada n := by
  let T := operadorIncidencia D
  let P := mediaSignada n
  let G := (hessianoAjustado D)⁻¹
  obtain ⟨hTG,hGT,hPT⟩ := producto_green_sin_modo hn D hdet
  change T*G=1-P at hTG
  change G*T=1-P at hGT
  change P*T=0 at hPT
  have hTP : T*P=0 := by
    have he := Matrix.mul_assoc T G T
    rw [hTG,hGT,sub_mul,mul_sub,one_mul,mul_one,hPT,sub_zero] at he
    exact sub_eq_self.mp he.symm
  have hPP : P*P=P := by
    have he := Matrix.mul_assoc P T G
    rw [hTG,hPT,zero_mul,mul_sub,mul_one] at he
    exact (sub_eq_zero.mp he.symm).symm
  have hPG : P*G=P := by
    have hi := Matrix.mul_nonsing_inv _ hdet
    change (T+P)*G=1 at hi
    rw [add_mul,hTG] at hi
    calc
      P*G = P + ((1-P)+P*G-1) := by abel
      _ = P := by rw [hi,sub_self,add_zero]
  apply Matrix.inv_eq_right_inv
  change (operadorIncidencia (s • D)+P)*(s⁻¹ • G + (1-s⁻¹) • P)=1
  rw [escalar_incidencia]
  change (s • T+P)*(s⁻¹ • G + (1-s⁻¹) • P)=1
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,hTG,hTP,hPG,hPP,smul_zero,
    smul_smul,inv_mul_cancel₀ hs,one_smul,smul_sub]
  module

noncomputable def escalaGreenF2 (d : ℕ) : ℝ := (d:ℝ)*pesoTorre (1/(d:ℝ))

theorem escalaGreen_cocienteF2 {d : ℕ} (hd : 3 ≤ d) :
    escalaGreenF2 d = ((d:ℝ)-1)/((d:ℝ)-2) := by
  have h3 : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have h0 : (d:ℝ) ≠ 0 := by linarith
  have h2 : (d:ℝ)-2 ≠ 0 := by linarith
  dsimp [escalaGreenF2,pesoTorre]
  field_simp [h0,h2]

/-- Fórmula de Green de una máscara binaria regular [momentos_c.tex, lema green]. -/
theorem green_regular_F2 {d : ℕ} (hn : 0<n) (hd : 3 ≤ d)
    (M : Fin n → Fin n → Prop) [DecidableRel M] {M₀ γ : ℝ}
    (hγ : 0<γ) (hcl : MascaraRegularClase M d M₀ γ) :
    let p := (1/(d:ℝ)) • matriz M
    let s := escalaGreenF2 d
    greenTorre p = s⁻¹ • (1-CoefResidual.K (p-U n)-(1/2:ℝ) • mediaLineas n) +
      (1-s⁻¹) • mediaSignada n := by
  intro p s
  obtain ⟨hp,_,_,_⟩ := punto_torre_regular M hd hcl
  have hgap : ‖p-U n‖ < 1 := hcl.2.2.2.trans_lt (by linarith)
  have hpdet : IsUnit (hessianoAjustado p).det := by
    rw [det_hessiano_ajustado hn hp.1]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (det_uno_menos_gram_pos _ hgap).ne')
  have h3 : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : (d:ℝ) ≠ 0 := by linarith
  have hs : s ≠ 0 := by
    dsimp only [s]; rw [escalaGreen_cocienteF2 hd]; exact div_ne_zero (by linarith) (by linarith)
  have he : p.map pesoTorre = s • p := by
    ext i j
    by_cases h : M i j
    · simp [p,s,matriz,h,escalaGreenF2]
      field_simp
    · simp [p,matriz,h,pesoTorre]
  rw [greenTorre,he,inversa_hessiano_escaladoF2 hn p hpdet hs,formula_inversa_hessiano hn hp.1 hgap]

private theorem bloque_mixto (b : Matrix (Fin n) (Fin n) ℝ) (hg : ‖b‖<1) :
    b * CoefResidual.G b = b + CoefResidual.Q b := by
  let B := CoefResidual.B b
  let G := CoefResidual.G b
  have hu : IsUnit (1-B).det := isUnit_iff_ne_zero.mpr (det_uno_menos_gram_pos b hg).ne'
  have h : (1-B)*G = 1 := Matrix.mul_nonsing_inv _ hu
  rw [sub_mul,one_mul] at h
  have he := sub_eq_iff_eq_add.mp h
  change b*G = b+b*(B*G)
  conv_lhs => rw [he,mul_add,mul_one]

/-- Entrada entre dos casillas, incluidas las que comparten ambas líneas. -/
theorem green_dos_celdas_F2 {d : ℕ} (hn : 0<n) (hd : 3 ≤ d)
    (M : Fin n → Fin n → Prop) [DecidableRel M] {M₀ γ : ℝ}
    (hγ : 0<γ) (hcl : MascaraRegularClase M d M₀ γ) (i j a t : Fin n) :
    let p := (1/(d:ℝ)) • matriz M
    let b := p-U n
    greenCasillas p (i,j) (a,t) = (escalaGreenF2 d)⁻¹ *
      (coincidencias (i,j) (a,t) - 1/(n:ℝ) + CoefResidual.Izq b i a + CoefResidual.Der b j t -
        (b i t + CoefResidual.Q b i t) - (b a j + CoefResidual.Q b a j)) := by
  intro p b
  have hg : ‖b‖<1 := hcl.2.2.2.trans_lt (by linarith)
  have HG := green_regular_F2 hn hd M hγ hcl
  change greenTorre p = _ at HG
  unfold greenCasillas
  dsimp only
  rw [HG]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mediaLineas,mediaSignada,
    Matrix.of_apply,signoLinea,Sum.elim_inl,Sum.elim_inr,Matrix.one_apply,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,if_false,CoefResidual.K,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.transpose_apply,Matrix.neg_apply,coincidencias]
  change _ = _
  dsimp only [b,p] at hg ⊢
  rw [bloque_mixto _ hg]
  simp only [Matrix.add_apply]
  ring

/-- En el soporte desaparecen los tres términos β en la diagonal de la celda. -/
theorem green_diagonal_soporteF2 {d : ℕ} (hn : 0<n) (hd : 3 ≤ d)
    (M : Fin n → Fin n → Prop) [DecidableRel M] {M₀ γ : ℝ}
    (hγ : 0<γ) (hcl : MascaraRegularClase M d M₀ γ) {i j : Fin n} (hij : M i j) :
    let p := (1/(d:ℝ)) • matriz M
    let b := p-U n
    let g := ((n:ℝ)-d)/d
    greenCasillas p (i,j) (i,j) = (escalaGreenF2 d)⁻¹ *
      (2-1/(n:ℝ) + CoefResidual.D b g (.inl i) + CoefResidual.D b g (.inr j) - 2*CoefResidual.Q b i j) := by
  intro p b g
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (show d≠0 by omega)
  have he : b i j = g/n := by
    simp [b,p,g,matriz,hij,U]
    field_simp
  rw [green_dos_celdas_F2 hn hd M hγ hcl]
  change _ * (_ - _ + CoefResidual.Izq b i i + CoefResidual.Der b j j -
      (b i j+CoefResidual.Q b i j) - (b i j+CoefResidual.Q b i j)) = _
  rw [he]
  simp only [CoefResidual.D,CoefResidual.K,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂,
    Matrix.neg_apply,neg_neg,coincidencias,if_true]
  ring

end Erdos725.Articulo2
