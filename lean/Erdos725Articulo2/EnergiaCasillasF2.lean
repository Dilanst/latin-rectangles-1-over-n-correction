import Erdos725Articulo2.ContraccionWardF2
import Erdos725Articulo2.CasillaSegundoF2

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

/-- Error relativo de la probabilidad exacta para una celda del soporte. -/
noncomputable def thetaFisicaF2 {k : ℕ} (M : Fin (k+1) → Fin (k+1) → Prop)
    [DecidableRel M] (d : ℕ) (e : Fin (k+1) × Fin (k+1)) : ℝ :=
  (d:ℝ)*((matriz (MenorCasilla M e.1 e.2)).permanent/(matriz M).permanent)-1

/-- Control simultáneo de los errores físicos de una máscara regular [momentos_d.tex, 29–47]. -/
theorem energia_theta_de_R0F2 (hR0 : HipR0) {M₀ γ : ℝ}
    (hM : 1 ≤ M₀) (hγ : 0<γ) (hg : γ≤1) :
    ∃ N C, 0 ≤ C ∧ ∀ k d : ℕ, N ≤ k+2 → 3 ≤ d →
      ∀ (M : Fin (k+2) → Fin (k+2) → Prop) [DecidableRel M],
      MascaraRegularClase M d M₀ γ →
      let b := (1/(d:ℝ)) • matriz M - U (k+2)
      (∑ e : Fin (k+2) × Fin (k+2), if M e.1 e.2 then (thetaFisicaF2 M d e)^2 else 0) ≤
        200*(CoefResidual.Gamma b)^2 * ((CoefResidual.B b)^3).trace + C/((k:ℝ)+2)^2 := by
  obtain ⟨N,A,hA,h⟩ := casilla_segundo_de_R0 hR0 hM hγ hg
  refine ⟨N,2*A^2, by positivity, ?_⟩
  intro k d hk hd M inst hcl b
  let p := (1/(d:ℝ)) • matriz M
  let n := (k:ℝ)+2
  have hn : 0<n := by dsimp [n]; positivity
  let c (e : Fin (k+2) × Fin (k+2)) := if M e.1 e.2 then (correccionWard p e)^2 else 0
  have hcell (e : Fin (k+2) × Fin (k+2)) :
      (if M e.1 e.2 then (thetaFisicaF2 M d e)^2 else 0) ≤ 2*c e + 2*(A/n^2)^2 := by
    by_cases he : M e.1 e.2
    · have hres : |thetaFisicaF2 M d e - correccionWard p e| ≤ A/n^2 := by
        convert h k d hk M hcl e.1 e.2 he using 2
        unfold thetaFisicaF2
        ring
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hres 2
      rw [sq_abs] at hsq
      simp only [c,he,if_true]
      nlinarith [sq_nonneg (thetaFisicaF2 M d e-2*correccionWard p e)]
    · simp [he,c]; positivity
  have htr : (∑ e, c e) ≤ 100*CoefResidual.Gamma b^2*((CoefResidual.B b)^3).trace :=
    suma_correcciones_trazaF2 (by omega) hd M hγ hcl
  calc
    _ ≤ ∑ e, (2*c e+2*(A/n^2)^2) := sum_le_sum fun e _ => hcell e
    _ = 2*(∑ e, c e) + (2*A^2)/n^2 := by
      simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_prod,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
      change _ + 2*((n*n)*(A/n^2)^2) = _
      field_simp
    _ ≤ _ := by dsimp only [n]; linarith

/-- El error absoluto agregado por fila se acota por el grado y la energía de todas las celdas. -/
theorem suma_filas_thetaF2 {n d : ℕ} (M : Fin n → Fin n → Prop) [DecidableRel M]
    (hrow : ∀ i, (univ.filter (M i)).card = d) (θ : Fin n × Fin n → ℝ) :
    (∑ i, (∑ s ∈ univ.filter (M i), |θ (i,s)|)^2) ≤
      (d:ℝ)*(∑ e : Fin n × Fin n, if M e.1 e.2 then (θ e)^2 else 0) := by
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_filter]
  simpa only [sq_abs,hrow] using
    (sq_sum_le_card_mul_sum_sq (s := univ.filter (M i)) (f := fun s => |θ (i,s)|))

end Erdos725.Articulo2
