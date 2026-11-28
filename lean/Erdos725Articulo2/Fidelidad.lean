import Erdos725Articulo2.Soporte
import Erdos725Articulo2.Lineal

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Dos columnas en orden creciente y un subconjunto de dos símbolos comunes
determinan las cuatro celdas de un ciclo [apoyo_b.tex, 3–5, 85–91]. -/
theorem ciclosCuatro_eq_pares {n : ℕ} (G : Soporte n) :
    ciclosCuatro G =
      ∑ i : Fin n, ∑ j ∈ univ.filter (fun j => i < j), ((G i ∩ G j).powersetCard 2).card := by
  simp [ciclosCuatro]

/-- En el soporte de filas se recuperan exactamente los codegrados del artículo 1. -/
theorem ciclosCuatro_eq_codigo {a n : ℕ} (σ : Fin a → Equiv.Perm (Fin n)) :
    ciclosCuatro (Simbolos σ) =
      ∑ i : Fin n, ∑ j ∈ univ.filter (fun j => i < j), (Codigo σ i j).choose 2 := rfl

/-- La traslación por una unidad es un desarreglo en todo orden al menos dos. -/
theorem desarreglos_no_vacio {n : ℕ} (hn : 2 ≤ n) : (desarreglos n).Nonempty := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨Equiv.addRight (1 : Fin (m + 2)), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  intro i hi
  change i + 1 = i at hi
  have h : i + 1 = i + 0 := by simpa only [add_zero] using hi
  have hz := congrArg Fin.val (add_left_cancel h)
  simp at hz

/-- Denominador de la ley ponderada de ciclos de apoyo.tex, 3–8. -/
theorem masa_desarreglos_pos {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : 0 < w) :
    0 < ∑ σ ∈ desarreglos n, w ^ σ.cycleType.card := by
  obtain ⟨σ, hσ⟩ := desarreglos_no_vacio hn
  exact sum_pos' (fun π _ => (pow_pos hw π.cycleType.card).le) ⟨σ, hσ, pow_pos hw _⟩

/-- Con peso uno, se promedia uniformemente sobre los desarreglos. -/
theorem mediaDesarreglos_uno (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ) :
    mediaDesarreglos n 1 f = (∑ σ ∈ desarreglos n, f σ) / (desarreglos n).card := by
  simp [mediaDesarreglos]

/-- Coeficientes de las filas, en las variables de intro.tex, 30–34. -/
theorem coeficientes_fila {x : ℝ} (hx : x < 1) :
    psi x = (gg x ^ 2 - gg x) / 6 ∧
    psi x = -x * (1 - 2*x) / (6*(1-x)^2) ∧
    psiUno x = (gg x ^ 3 - 3*gg x) / 12 ∧
    eDos x = -(x^2) * (3-x) / (4*(1-x)^3) := by
  have h : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  refine ⟨?_, ?_, rfl, ?_⟩ <;> simp only [psi, f0, gg, eDos] <;> field_simp [h] <;> ring

/-- Se pueden sacar las dos potencias de n de las sumas por filas. -/
theorem sumas_fila_reescritas (n k : ℕ) :
    sumaPsi n k = (∑ m ∈ range k, psi ((m : ℝ)/n)) / n ∧
    sumaFilaDos n k = sumaPsi n k + (∑ m ∈ range k, psiUno ((m : ℝ)/n)) / (n : ℝ)^2 := by
  constructor
  · simp [sumaPsi, sum_div]
  · simp [sumaFilaDos, sumaPsi, sum_add_distrib, sum_div]

/-- Residuo rectangular por debajo del cuadrado [cuadrado.tex, 43–44]. -/
noncomputable def residuoRectangular (k n : ℕ) : ℝ :=
  Real.log (L k n : ℝ) - Real.log (Rprima k n) - (k : ℝ) / (12*((n : ℝ)-1))

theorem residuoRectangular_eq_log {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    residuoRectangular k n =
      Real.log ((L k n : ℝ) / Rprima k n) - (k : ℝ) / (12*((n : ℝ)-1)) := by
  have hL : (0 : ℝ) < L k n := by exact_mod_cast L_pos k n hk.le
  rw [residuoRectangular, Real.log_div hL.ne' (Rprima_pos k n hk.le hn).ne']

/-- El residuo del cuadrado es el logaritmo del cociente con su normalización positiva. -/
theorem residuoCuadrado_eq_log {n : ℕ} (hn : 2 ≤ n) :
    residuoCuadrado n = Real.log ((L n n : ℝ) / (Real.exp (1/12) * Rprima (n-1) n)) := by
  have hL : (0 : ℝ) < L n n := by exact_mod_cast L_pos n n le_rfl
  have hR := Rprima_pos (n-1) n (Nat.sub_le _ _) hn
  rw [residuoCuadrado, Real.log_div hL.ne' (mul_pos (Real.exp_pos _) hR).ne',
    Real.log_mul (Real.exp_pos _).ne' hR.ne', Real.log_exp]
  ring

theorem densidadCM_pos {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    0 < densidadCM n j := by
  have hj : (0 : ℝ) < j := by exact_mod_cast hj0
  have hlt : (j : ℝ) < n := by exact_mod_cast hjn
  have hn := hj.trans hlt
  have h1 := sub_pos.mpr ((div_lt_one hn).mpr hlt)
  exact div_pos (mul_pos (div_pos hj hn) h1) (by norm_num)

theorem factorCM_pos {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n) : 0 < factorCM n j := by
  have hN : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hbase := sub_pos.mpr ((div_lt_one (lt_trans zero_lt_one hN)).mpr hN)
  have hjn : j*n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_right n hj
  have hnum : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have hden : (0 : ℝ) < (n^2).choose (j*n) := by exact_mod_cast Nat.choose_pos hjn
  exact mul_pos (div_pos (pow_pos hnum _) hden) (pow_pos hbase _)

theorem deltaCM_normalizado {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    deltaCM n j / (densidadCM n j * (n : ℝ)^2) =
      Real.log ((numeroSoportes j n : ℝ) / factorCM n j) - 1/2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hj0.trans hjn
  unfold deltaCM
  field_simp [(densidadCM_pos hj0 hjn).ne', hn.ne']

/-- Ecuación exacta que define Δ, para todas las densidades interiores [cuadrado.tex, 26–34]. -/
theorem numeroSoportes_eq_factorCM_exp {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    (numeroSoportes j n : ℝ) =
      factorCM n j * Real.exp (1/2 + deltaCM n j / (densidadCM n j * (n : ℝ)^2)) := by
  have hB : (0 : ℝ) < numeroSoportes j n := by exact_mod_cast numeroSoportes_pos hjn.le
  have hF := factorCM_pos (show 2 ≤ n by omega) hjn.le
  have he (x : ℝ) : 1/2 + (x - 1/2) = x := by ring
  rw [deltaCM_normalizado hj0 hjn, he, Real.exp_log (div_pos hB hF)]
  field_simp

end Erdos725.Articulo2
