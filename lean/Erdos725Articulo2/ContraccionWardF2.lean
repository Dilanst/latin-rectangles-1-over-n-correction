import Erdos725Articulo2.ProyeccionWardF2

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

variable {n : ℕ}

/-- Norma cuadrática de q, con la traza cúbica como mayorante [momentos_d.tex, 18–25]. -/
theorem norma_Q_traza_cubicaF2 (b : Matrix (Fin n) (Fin n) ℝ) (hr : ‖b‖<1) :
    (∑ e : Fin n × Fin n, (CoefResidual.Q b e.1 e.2)^2) ≤
      CoefResidual.Gamma b ^2 * ((CoefResidual.B b)^3).trace := by
  let B := CoefResidual.B b
  let G := CoefResidual.G b
  let Q := CoefResidual.Q b
  have hg : Gᵀ = G := by simp [G,CoefResidual.G,CoefResidual.B,Matrix.transpose_nonsing_inv]
  have hb : Bᵀ = B := by simp [B,CoefResidual.B]
  have hf : (∑ e : Fin n × Fin n, (Q e.1 e.2)^2) = (Qᵀ*Q).trace := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [Matrix.trace,Matrix.mul_apply,sq]
  have hQ : Qᵀ*Q= G*(B^3*G) := by
    change (b*(B*G))ᵀ*(b*(B*G)) = _
    rw [Matrix.transpose_mul,Matrix.transpose_mul,hg,hb]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc bᵀ b]
    change G*(B*(B*(B*G)))=_
    simp [pow_succ,Matrix.mul_assoc]
  change (∑ e : Fin n × Fin n, (Q e.1 e.2)^2) ≤ _
  rw [hf,hQ,Matrix.trace_mul_comm G,Matrix.mul_assoc, ← sq]
  exact (cotas_traza_resolvente b hr 3 2).2

private theorem escala_coef_cota {d : ℕ} (hd : 3≤d) :
    let x := 1/(d:ℝ)
    |((1-x)/(2*(1-2*x)))*(2*derivPesoTorre x/escalaGreenF2 d)| ≤ 10 := by
  intro x
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx : x ≤ 1/3 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hy : 0<1-2*x := by linarith
  have h1 : (1-x)/(2*(1-2*x)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hs : 1 ≤ escalaGreenF2 d := by rw [escalaGreen_cocienteF2 hd]; exact (one_le_div₀ (by linarith)).mpr (by linarith)
  have hds : derivPesoTorre x ≤ 5 := by
    apply (div_le_iff₀ (sq_pos_of_pos hy)).mpr
    nlinarith [mul_nonneg (show 0 ≤ 1-3*x by linarith) (show 0 ≤ 4-6*x by linarith)]
  have hds0 : 0 ≤ derivPesoTorre x := div_nonneg (by nlinarith [sq_nonneg x]) (sq_nonneg _)
  have h2 : 2*derivPesoTorre x/escalaGreenF2 d ≤ 10 := (div_le_iff₀ (zero_lt_one.trans_le hs)).mpr (by linarith)
  rw [abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity))
    (div_nonneg (by positivity) (zero_le_one.trans hs)))]
  exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans_eq (one_mul _)

/-- La energía total de las correcciones Ward sobre las celdas permitidas se controla por tr(B³). -/
theorem suma_correcciones_trazaF2 {d : ℕ} (hn : 0<n) (hd : 3≤d)
    (M : Fin n → Fin n → Prop) [DecidableRel M] {M₀ γ : ℝ}
    (hγ : 0<γ) (hcl : MascaraRegularClase M d M₀ γ) :
    let p := (1/(d:ℝ)) • matriz M
    let b := p-U n
    (∑ e : Fin n × Fin n, if M e.1 e.2 then (correccionWard p e)^2 else 0) ≤
      100*(CoefResidual.Gamma b)^2 * ((CoefResidual.B b)^3).trace := by
  intro p b
  let x := 1/(d:ℝ)
  let τ := pesoTorre x
  let q (e : Fin n × Fin n) := CoefResidual.Q b e.1 e.2
  let f (e : Fin n × Fin n) := q e-proyWardF2 p q e
  let c := ((1-x)/(2*(1-2*x)))*(2*derivPesoTorre x/escalaGreenF2 d)
  have hd' : 3≤(d:ℝ) := by exact_mod_cast hd
  have hx : x ≤ 1/3 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hx' : 0<x := by dsimp only [x]; positivity
  have hτ : 0<τ := div_pos (mul_pos hx' (by linarith)) (by linarith)
  have he (a t : Fin n) : pesoTorre (p a t) = if M a t then τ else 0 := by
    by_cases h : M a t <;> simp [p,x,τ,matriz,h,pesoTorre]
  have hnn a t : 0 ≤ pesoTorre (p a t) := by rw [he]; split <;> positivity
  obtain ⟨_,_,_,hgap⟩ := punto_torre_regular M hd hcl
  have hu := isUnit_iff_ne_zero.mpr (det_hessiano_pos_de_brecha _ hγ hgap).ne'
  have hc : c^2 ≤ 100 := by
    have h : |c|≤10 := escala_coef_cota hd
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    norm_num [sq_abs] at h2
    exact h2
  have hedge (a : Fin n × Fin n) (ha : M a.1 a.2) : correccionWard p a = c*f a :=
    correction_Q_regularF2 hn hd M hγ hcl ha
  let P (a : Fin n × Fin n) := if M a.1 a.2 then (f a)^2 else 0
  have hsum (y : Fin n × Fin n → ℝ) :
      (∑ e, pesoTorre (p e.1 e.2)*(y e)^2) =
      τ * (∑ e, if M e.1 e.2 then (y e)^2 else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro e _
    rw [he]; split <;> simp
  have hp := proy_contraccion_residuoF2 p hu hnn q
  rw [hsum f,hsum q] at hp
  have hP : (∑ a, P a) ≤ ∑ a, (q a)^2 :=
    (le_of_mul_le_mul_left hp hτ).trans (sum_le_sum (by
      intro a _
      split
      · exact le_rfl
      · exact sq_nonneg _))
  have hpoint (a : Fin n × Fin n) : (if M a.1 a.2 then (correccionWard p a)^2 else 0) ≤ 100*P a := by
    by_cases ha : M a.1 a.2
    · simp only [ha,if_true,hedge a ha,mul_pow,P]
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    · simp [ha,P]
  have hg : ‖b‖<1 := hcl.2.2.2.trans_lt (by linarith)
  calc
    _ ≤ ∑ a, 100*P a := sum_le_sum fun a _ => hpoint a
    _ = _ := (mul_sum ..).symm
    _ ≤ 100*((CoefResidual.Gamma b)^2*((CoefResidual.B b)^3).trace) :=
      mul_le_mul_of_nonneg_left (hP.trans (norma_Q_traza_cubicaF2 b hg)) (by norm_num)
    _ = _ := by ring

end Erdos725.Articulo2
