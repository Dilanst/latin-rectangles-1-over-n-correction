import Erdos725Articulo2.Leyes

open Finset Erdos725.Articulo1
open scoped BigOperators

namespace Erdos725.Articulo2

/-- Covarianza de dos observables bajo la ley uniforme sobre los soportes. -/
noncomputable def covarianzaUniforme {n : ℕ} (a : ℕ) (f g : Soporte n → ℝ) : ℝ :=
  mediaUniforme a (fun G => f G * g G) - mediaUniforme a f * mediaUniforme a g

/-- Ponderar la ley uniforme por el número de realizaciones da la ley latina. -/
theorem mediaLatina_eq_media_producto {a n : ℕ} (ha : a ≤ n) (f : Soporte n → ℝ) :
    mediaLatina a f = mediaUniforme a (fun G => (realizaSoporte a G : ℝ) * f G) /
      mediaUniforme (n := n) a (fun G => (realizaSoporte a G : ℝ)) := by
  have hB : (numeroSoportes a n : ℝ) ≠ 0 := by exact_mod_cast (numeroSoportes_pos ha).ne'
  unfold mediaLatina mediaUniforme
  rw [← Nat.cast_sum, suma_realizaSoporte]
  rw [div_div_div_cancel_right₀ hB]

/-- Las dos medias que aparecen en el denominador del lema de desacoplamiento son positivas. -/
theorem medias_corte_positivas {a b n : ℕ} (hk : a+b ≤ n) :
    0 < mediaUniforme (n := n) a (fun G => (realizaSoporte a G : ℝ)) ∧
      0 < mediaUniforme (n := n) a (fun G => (evitaSoporte b G : ℝ)) := by
  have ha : a ≤ n := by omega
  have hB : 0 < (numeroSoportes a n : ℝ) := by exact_mod_cast numeroSoportes_pos ha
  simp only [mediaUniforme, ← Nat.cast_sum, suma_realizaSoporte]
  constructor
  · apply div_pos _ hB
    exact_mod_cast L_pos a n ha
  · apply div_pos _ hB
    exact_mod_cast suma_evita_pos hk

/-- Primera razón de esperanzas uniformes de cuadrado.tex, línea 11. -/
theorem Q_eq_producto_medias {a b n : ℕ} (hk : a+b ≤ n) :
    Q a b n = mediaUniforme (n := n) a (fun G => (realizaSoporte a G : ℝ) * evitaSoporte b G) /
      (mediaUniforme (n := n) a (fun G => (realizaSoporte a G : ℝ)) *
       mediaUniforme (n := n) a (fun G => (evitaSoporte b G : ℝ))) := by
  rw [Q_eq_cociente_medias hk, mediaLatina_eq_media_producto (by omega), div_div]

/-- Forma de covarianza del lema de desacoplamiento [cuadrado.tex, 11–12]. -/
theorem Q_eq_uno_mas_covarianza {a b n : ℕ} (hk : a+b ≤ n) :
    Q a b n = 1 + covarianzaUniforme (n := n) a
        (fun G => (realizaSoporte a G : ℝ)) (fun G => (evitaSoporte b G : ℝ)) /
      (mediaUniforme (n := n) a (fun G => (realizaSoporte a G : ℝ)) *
       mediaUniforme (n := n) a (fun G => (evitaSoporte b G : ℝ))) := by
  obtain ⟨hA,hF⟩ := medias_corte_positivas hk
  rw [Q_eq_producto_medias hk, covarianzaUniforme, sub_div, div_self (mul_pos hA hF).ne']
  ring

end Erdos725.Articulo2
