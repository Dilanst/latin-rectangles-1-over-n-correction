import Erdos725Articulo1.MenoresBiyectivos
import Erdos725Articulo2.PesoIntegral

open Finset Matrix Erdos725.Articulo1 MeasureTheory Set

namespace Erdos725.Articulo2

/-- Matriz de las dos casillas prohibidas por columna. El primer índice
designa el símbolo, en la convención de sumaMenores. -/
noncomputable def prohibidasDos {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun s i => if s=i ∨ s=σ i then 1 else 0

/-- Polinomio de torres con signo y potencias t^(n-j) [apoyo.tex, 21–26]. -/
noncomputable def polinomioTorresDos {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℝ) : ℝ :=
  ∑ I : Finset (Fin n), (-1:ℝ)^I.card * sumaMenores (prohibidasDos σ) I * t^(n-I.card)

theorem polinomioTorresDos_por_menores {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℝ) :
    polinomioTorresDos σ t = ∑ I : Finset (Fin n), (-1:ℝ)^I.card *
      (∑ V : Finset (Fin n), permanenteMenor (prohibidasDos σ) I V) * t^(n-I.card) := by
  simp only [polinomioTorresDos,sumaMenores_eq_permanentes]

private theorem indicador_evitar {n : ℕ} (σ π : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, (1-prohibidasDos σ (π i) i)) =
      if ∀ i, π i ≠ i ∧ π i ≠ σ i then 1 else 0 := by
  by_cases h : ∀ i, π i ≠ i ∧ π i ≠ σ i
  · simp [prohibidasDos,h]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi⟩ := h
    apply prod_eq_zero (mem_univ i)
    have hv : π i=i ∨ π i=σ i := by tauto
    simp [prohibidasDos,hv]

/-- Inclusión y exclusión sobre las columnas; el factorial cuenta todas las
extensiones de cada conjunto de torres a una permutación. -/
theorem filas_eq_suma_torres {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (filasAdmisibles σ : ℝ) = ∑ I : Finset (Fin n), (-1:ℝ)^I.card *
      sumaMenores (prohibidasDos σ) I * (n-I.card).factorial := by
  have hi (π : Equiv.Perm (Fin n)) :
      (∏ i : Fin n, (1-prohibidasDos σ (π i) i)) =
      ∑ I : Finset (Fin n), (-1:ℝ)^I.card * ∏ i ∈ I, prohibidasDos σ (π i) i := by
    simpa using prod_sub (fun _ : Fin n => (1:ℝ)) (fun i => prohibidasDos σ (π i) i) univ
  calc
    _ = ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, (1-prohibidasDos σ (π i) i) := by
      simp [indicador_evitar,filasAdmisibles]
    _ = _ := by
      simp_rw [hi]
      rw [sum_comm]
      apply sum_congr rfl
      intro I _
      rw [← mul_sum, sumaMenores]
      have hf : ((n-I.card).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp

/-- Integral física de las extensiones de un tablero de dos filas,
antes de la factorización del polinomio por ciclos. -/
theorem filas_eq_integral_torres {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (filasAdmisibles σ : ℝ) = ∫ t in Ioi (0:ℝ), Real.exp (-t)*polinomioTorresDos σ t := by
  let a (I : Finset (Fin n)) := (-1:ℝ)^I.card*sumaMenores (prohibidasDos σ) I
  have hG (k : ℕ) : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^k) (Ioi 0) := by
    simpa only [add_sub_cancel_right,Real.rpow_natCast] using
      Real.GammaIntegral_convergent (show (0:ℝ) < k+1 by positivity)
  have hγ (k : ℕ) : (∫ t in Ioi (0:ℝ), Real.exp (-t)*t^k) = k.factorial := by
    have h := Real.Gamma_eq_integral (show (0:ℝ) < k+1 by positivity)
    rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right] at h
    simpa only [Real.rpow_natCast] using h.symm
  have he (t : ℝ) : Real.exp (-t)*polinomioTorresDos σ t =
      ∑ I : Finset (Fin n), a I*(Real.exp (-t)*t^(n-I.card)) := by
    rw [polinomioTorresDos,mul_sum]
    apply sum_congr rfl
    intro I _
    dsimp [a]
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun I _ => (hG _).const_mul (a I)),filas_eq_suma_torres]
  simp only [integral_const_mul,hγ,a]

end Erdos725.Articulo2
