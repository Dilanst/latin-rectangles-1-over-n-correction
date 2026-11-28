import Erdos725Articulo1.CoefResidual

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.CoefResidual
open scoped Matrix.Norms.L2Operator
open private resolvente frob_traza mixtos exceso_cotas izq_trans norm_trans from Erdos725Articulo1.CoefResidual

namespace Erdos725.Articulo2

/-- La primera traza del resolvente se aproxima por la traza cuadrática, con
un resto de signo determinado y controlado por la traza cúbica. -/
theorem traza_resolvente_dos_lazos {n : ℕ} (b : Mat n) (hr : ‖b‖ < 1) :
    0≤T b-Eps b ∧ T b-Eps b≤Gamma b*((B b)^3).trace := by
  have he := congrArg (fun M : Mat n => (B b)^2*M) (resolvente b hr).1
  change (B b)^2*G b=(B b)^2*(1+B b*G b) at he
  rw [mul_add,mul_one,←Matrix.mul_assoc,←pow_succ] at he
  have ht : T b-Eps b=((B b)^3*G b).trace := by
    rw [T,he,trace_add,Eps,add_sub_cancel_left]
  rw [ht]
  refine ⟨?_,?_⟩
  · have h0 := (cotas_traza_resolvente b hr 2 1).1
    change ((B b)^2).trace≤((B b)^2*(G b)^1).trace at h0
    rw [pow_one,he,trace_add] at h0
    linarith
  · simpa only [pow_one] using (cotas_traza_resolvente b hr 3 1).2

/-- El bloque cruzado corregido tiene cuadrado de Frobenius de orden tr B³. -/
theorem correccion_cruzada_dos_lazos {n : ℕ} (b : Mat n) (hr : ‖b‖ < 1) :
    (∑ i, ∑ j, Q b i j^2) ≤ Gamma b^2*((B b)^3).trace := by
  rw [frob_traza,(mixtos b hr).2]
  exact (cotas_traza_resolvente b hr 3 2).2

/-- Cauchy–Schwarz entre las columnas i de b y de bB. -/
theorem cuadrado_diagonal_gram_dos {n : ℕ} (b : Mat n) (i : Fin n) :
    (((B b)^2) i i)^2 ≤ B b i i*(((B b)^3) i i) := by
  let x := b*(B b)
  have h1 : bᵀ*x=(B b)^2 := by unfold x; rw [←Matrix.mul_assoc,sq]; rfl
  have h2 : xᵀ*x=(B b)^3 := by
    simp only [x,transpose_mul,transpose_transpose,pow_succ,pow_zero,one_mul,B,Matrix.mul_assoc]
  have he := sum_mul_sq_le_sq_mul_sq univ (fun k => b k i) (fun k => x k i)
  have hh (a d : Mat n) : (∑ k, a k i*d k i)=(aᵀ*d) i i := rfl
  simp only [sq (b _ i),sq (x _ i)] at he
  rw [hh,hh,hh,h1,h2] at he
  exact he

/-- La suma de los cuadrados de los errores diagonales depende únicamente de
la traza cúbica y de la diagonal constante del Gram. -/
theorem diagonales_resolvente_dos_lazos {n : ℕ} (b : Mat n) (hr : ‖b‖ < 1)
    {v : ℝ} (hv : ∀ i, B b i i=v) :
    (∑ i, (Der b i i-v)^2) ≤ Gamma b^2*v*((B b)^3).trace := by
  calc
    _ ≤ ∑ i, Gamma b^2*v*(((B b)^3) i i) := by
      apply sum_le_sum
      intro i _
      obtain ⟨h0,h1⟩ := exceso_cotas b hr i
      rw [hv] at h0 h1
      calc
        _ ≤ (Gamma b*(((B b)^2) i i))^2 := pow_le_pow_left₀ h0 h1 _
        _ ≤ _ := by
          rw [mul_pow,mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          simpa only [hv] using cuadrado_diagonal_gram_dos b i
    _ = _ := by rw [←mul_sum]; rfl

end Erdos725.Articulo2
