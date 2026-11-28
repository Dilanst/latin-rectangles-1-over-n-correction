import Erdos725Articulo2.EntradasTresLazos
import Erdos725Articulo2.EscalasGramFisico

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas Erdos725.Articulo1.CoefResidual
open scoped Matrix.Norms.L2Operator
open private resolvente izq_trans norm_trans diag_gram_derecha from Erdos725Articulo1.CoefResidual

namespace Erdos725.Articulo2

noncomputable def presupuestoMismoLado {n : ℕ} (b : Mat n) (H : ℝ) (i j : Fin n) : ℝ :=
  4*(if i=j then 0 else |B b i j|)+8*H*(((B b)^2) i i+((B b)^2) j j)

noncomputable def presupuestoCruce {n : ℕ} (b : Mat n) (H g : ℝ) (j : Fin n) : ℝ :=
  (8*H*Real.sqrt (g/n))*Real.sqrt (((B b)^2) j j)

noncomputable def presupuestoEntradaTres {n : ℕ} (b : Mat n) (H g : ℝ) :
    Fin n⊕Fin n → Fin n⊕Fin n → ℝ
  | .inl i, .inl j => presupuestoMismoLado bᵀ H i j
  | .inr i, .inr j => presupuestoMismoLado b H i j
  | .inl _, .inr j => presupuestoCruce b H g j
  | .inr j, .inl _ => presupuestoCruce b H g j

theorem diagonal_gram_dos_no_negativa {n : ℕ} (b : Mat n) (i : Fin n) : 0≤((B b)^2) i i := by
  have hs : (B b)ᵀ=B b := by simp [B]
  have hi (j : Fin n) : B b j i=B b i j := congrArg (fun M : Mat n => M i j) hs
  rw [sq,mul_apply]
  exact sum_nonneg (fun j _ => by rw [hi,←sq]; exact sq_nonneg _)

private theorem mismo_lado_escalado {n : ℕ} (b : Mat n) (s H v : ℝ) (hs : |s|≤2)
    (hr : ‖s • b‖ < 1) (hv : ∀ i, B b i i=v) (hH : Gamma (s • b)≤H) (i j : Fin n) :
    |Der (s • b) i j-(if i=j then s^2*v else 0)|≤presupuestoMismoLado b H i j := by
  let x := s • b
  let D := ((B b)^2) i i+((B b)^2) j j
  have hd : 0≤D := add_nonneg (diagonal_gram_dos_no_negativa b _) (diagonal_gram_dos_no_negativa b _)
  have hH0 := (gamma_pos x hr).le.trans hH
  have hs2 : s^2≤4 := by simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans_eq (by norm_num)
  have hs4 := (pow_le_pow_left₀ (sq_nonneg _) hs2 2).trans_eq (by norm_num : (4:ℝ)^2=16)
  have hx (r c : Fin n) : B x r c=s^2*B b r c := by rw [gram_escalado_fisico b s]; rfl
  have hp (r : Fin n) : ((B x)^2) r r=(s^2)^2*(((B b)^2) r r) := by rw [gram_escalado_fisico b s,smul_pow]; rfl
  have her := entrada_der_menos_gram x hr i j
  rw [hp,hp,←mul_add] at her
  have he : |Der x i j-B x i j|≤8*H*D := by
    exact her.trans ((div_le_div_of_nonneg_right
      (mul_le_mul hH (mul_le_mul_of_nonneg_right hs4 hd) (mul_nonneg (sq_nonneg _) hd) hH0) (by norm_num)).trans_eq (by ring))
  have hb : |B x i j-(if i=j then s^2*v else 0)|≤4*(if i=j then 0 else |B b i j|) := by
    rw [hx]
    split_ifs with hj
    · subst j; simp [hv]
    · rw [sub_zero,abs_mul,abs_of_nonneg (sq_nonneg s)]
      exact mul_le_mul_of_nonneg_right hs2 (abs_nonneg _)
  apply (abs_sub_le (Der x i j) (B x i j) _).trans
  exact (add_le_add he hb).trans_eq (by dsimp only [presupuestoMismoLado,D]; ring)

/-- Cota por entrada independiente de s para reemplazar el resolvente por el
bloque principal. Sus parámetros aleatorios son las entradas del Gram sin
escalar y sus diagonales cuadráticas. -/
theorem error_entrada_tres_lazos {m n : ℕ} {R : Fin m→Equiv.Perm (Fin n)} (hR : EsLatino R)
    (hmn : m<n) {s H : ℝ} (hs : |s|≤2) (hr : ‖s • Centrada R‖ < 1) (hH : Gamma (s • Centrada R)≤H) :
    let b := Centrada R
    let g := Razon m n
    ∀ i j, |covFisica (Normalizada R) s i j-nucleoPrincipal b s (-(s^2)*g/n) i j|≤presupuestoEntradaTres b H g i j := by
  let b := Centrada R
  let x := s • b
  let g := Razon m n
  let v := g/n
  have hG0 := (gamma_pos x hr).le
  have hH0 := hG0.trans hH
  have hv : 0≤v := div_nonneg (div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (by exact_mod_cast hmn)).le) (Nat.cast_nonneg _)
  have hGt : Gamma (s • bᵀ)≤H := by simpa only [←transpose_smul,Gamma,norm_trans] using hH
  have hrt : ‖s • bᵀ‖ < 1 := by simpa only [←transpose_smul,norm_trans] using hr
  have hbd (i) : B b i i=v := diag_gram_derecha hR hmn i
  have hbt (i) : B bᵀ i i=v := by simpa only [B,transpose_transpose] using gram_diagonal hR hmn i
  have hx (i) : (x*xᵀ) i i=s^2*v := by
    unfold x; rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←sq,smul_apply,smul_eq_mul,gram_diagonal hR hmn]
  have hCross (i j : Fin n) : |(x*G x) i j-x i j|≤presupuestoCruce b H g j := by
    have hh := congrArg (fun z : Mat n => x*z) (resolvente x hr).1
    change x*G x=x*(1+B x*G x) at hh
    rw [mul_add,mul_one] at hh
    change x*G x=x+Q x at hh
    rw [hh,add_apply,add_sub_cancel_left]
    have he := entrada_cruzada_refinada x hr i j
    have hD := diagonal_gram_dos_no_negativa b j
    have hp : ((B x)^2) j j=(s^2)^2*(((B b)^2) j j) := by rw [gram_escalado_fisico b s,smul_pow]; rfl
    rw [hx,hp] at he
    have hs2 : s^2≤4 := by simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans_eq (by norm_num)
    have hs6 := (pow_le_pow_left₀ (sq_nonneg _) hs2 3).trans_eq (by norm_num : (4:ℝ)^3=64)
    have harg : s^2*v*((s^2)^2*(((B b)^2) j j))≤64*(v*(((B b)^2) j j)) := by
      apply (le_of_eq _).trans (mul_le_mul_of_nonneg_right hs6 (mul_nonneg hv hD)); ring
    apply he.trans ((mul_le_mul hH (Real.sqrt_le_sqrt harg) (Real.sqrt_nonneg _) hH0).trans_eq _)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤64),Real.sqrt_mul hv]
    rw [show Real.sqrt (64:ℝ)=8 by norm_num]
    change H*(8*(Real.sqrt v*Real.sqrt _))=(8*H*Real.sqrt v)*Real.sqrt _
    ring
  dsimp only
  intro i j
  rw [covarianza_bloque_escalado (Normalizada R) s hr]
  change |K x i j-nucleoPrincipal b s (-(s^2)*g/n) i j|≤_
  have hval : -(s^2)*g/n = -(s^2*v) := by dsimp [v]; ring
  rw [hval]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [K,nucleoPrincipal,fromBlocks_apply₁₁,neg_apply,diagonal_apply,izq_trans x hr]
      have h := mismo_lado_escalado bᵀ s H v hs hrt hbt hGt i j
      rw [←transpose_smul] at h
      change |(-Der xᵀ i j)-(if i=j then -(s^2*v) else 0)|≤_
      rw [show -Der xᵀ i j-(if i=j then -(s^2*v) else 0)= -(Der xᵀ i j-(if i=j then s^2*v else 0)) by split_ifs <;> ring,abs_neg]
      exact h
    | inr j => exact hCross i j
  | inr i =>
    cases j with
    | inl j => exact hCross j i
    | inr j =>
      simp only [K,nucleoPrincipal,fromBlocks_apply₂₂,neg_apply,diagonal_apply]
      have h := mismo_lado_escalado b s H v hs hr hbd hH i j
      rw [show -Der x i j-(if i=j then -(s^2*v) else 0)= -(Der x i j-(if i=j then s^2*v else 0)) by split_ifs <;> ring,abs_neg]
      exact h

end Erdos725.Articulo2
