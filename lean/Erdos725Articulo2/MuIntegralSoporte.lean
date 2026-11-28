import Erdos725Articulo1.MenoresBiyectivos
import Erdos725Articulo2.Cuadrado

open Finset Matrix Erdos725.Articulo1 MeasureTheory Set
namespace Erdos725.Articulo2

/-- Biyecciones entre dos conjuntos de extremos cuyas aristas están en G. -/
def emparejamientosMenor {n : ℕ} (G : Soporte n) (I V : Finset (Fin n)) : Finset (↥I ≃ ↥V) :=
  univ.filter fun e => ∀ i : I, (e i).val ∈ G i

/-- Número de emparejamientos de tamaño k del grafo bipartito físico. -/
def numeroEmparejamientos {n : ℕ} (G : Soporte n) (k : ℕ) : ℕ :=
  ∑ I ∈ univ.filter (fun I : Finset (Fin n) => I.card=k),
    ∑ V : Finset (Fin n), (emparejamientosMenor G I V).card

noncomputable def polinomioMu {n : ℕ} (G : Soporte n) (t : ℝ) : ℝ :=
  ∑ k ∈ range (n+1), (-1:ℝ)^k * numeroEmparejamientos G k * t^(n-k)

def incidenciaSoporte {n : ℕ} (G : Soporte n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun s i => if s ∈ G i then 1 else 0

private theorem sumaMenores_fisica {n : ℕ} (G : Soporte n) (I : Finset (Fin n)) :
    sumaMenores (incidenciaSoporte G) I =
      ∑ V : Finset (Fin n), ((emparejamientosMenor G I V).card : ℝ) := by
  rw [sumaMenores_eq_permanentes]
  apply sum_congr rfl
  intro V _
  have he (e : ↥I ≃ ↥V) : (∏ i : I, incidenciaSoporte G (e i).val i.val) =
      if ∀ i : I, (e i).val ∈ G i then 1 else 0 := by
    by_cases h : ∀ i : I, (e i).val ∈ G i
    · simp [incidenciaSoporte,h]
    · rw [if_neg h]
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ i) (by simp [incidenciaSoporte,hi])
  unfold permanenteMenor
  simp_rw [he]
  simp [emparejamientosMenor]

theorem polinomioMu_menores {n : ℕ} (G : Soporte n) (t : ℝ) :
    polinomioMu G t = ∑ I : Finset (Fin n), (-1:ℝ)^I.card * sumaMenores (incidenciaSoporte G) I * t^(n-I.card) := by
  have hcard (I : Finset (Fin n)) (_ : I ∈ Finset.univ) : I.card ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ I))
  rw [← sum_fiberwise_of_maps_to hcard,polinomioMu]
  apply sum_congr rfl
  intro k _
  simp only [numeroEmparejamientos,Nat.cast_sum,mul_sum,sum_mul]
  apply sum_congr rfl
  intro I hI
  rw [(mem_filter.mp hI).2,sumaMenores_fisica,mul_sum,sum_mul]

theorem evita_una_permutaciones {n : ℕ} (G : Soporte n) :
    evitaSoporte 1 G = (univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π i ∉ G i)).card := by
  let T := univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π i ∉ G i)
  let S := (Lat 1 n).filter fun R => ∀ k i, R k i ∉ G i
  let e : ↥T ≃ ↥S := {
    toFun := fun π => ⟨fun _ => π.val, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      fun k j h => (h (Subsingleton.elim k j)).elim⟩, fun _ => (mem_filter.mp π.property).2⟩⟩
    invFun := fun R => ⟨R.val 0, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp R.property).2 0⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun R => Subtype.ext (funext fun k => congrArg R.val (Subsingleton.elim 0 k)) }
  simpa only [Fintype.card_coe] using (Fintype.card_congr e).symm

theorem evita_una_suma_menores {n : ℕ} (G : Soporte n) :
    (evitaSoporte 1 G : ℝ) = ∑ I : Finset (Fin n), (-1:ℝ)^I.card *
      sumaMenores (incidenciaSoporte G) I * (n-I.card).factorial := by
  have hi (π : Equiv.Perm (Fin n)) :
      (∏ i : Fin n, (1-incidenciaSoporte G (π i) i)) =
      ∑ I : Finset (Fin n), (-1:ℝ)^I.card * ∏ i ∈ I, incidenciaSoporte G (π i) i := by
    simpa using prod_sub (fun _ : Fin n => (1:ℝ)) (fun i => incidenciaSoporte G (π i) i) univ
  have he (π : Equiv.Perm (Fin n)) : (∏ i : Fin n, (1-incidenciaSoporte G (π i) i)) =
      if ∀ i, π i ∉ G i then 1 else 0 := by
    by_cases h : ∀ i, π i ∉ G i
    · simp [incidenciaSoporte,h]
    · rw [if_neg h]
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ i) (by simp [incidenciaSoporte,not_not.mp hi])
  calc
    _ = ∑ π : Equiv.Perm (Fin n), ∏ i : Fin n, (1-incidenciaSoporte G (π i) i) := by
      simp [he,evita_una_permutaciones]
    _ = _ := by
      simp_rw [hi]
      rw [sum_comm]
      apply sum_congr rfl
      intro I _
      rw [← mul_sum, sumaMenores]
      have hf : ((n-I.card).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp

/-- Lema μ(a). La identidad vale para cualquier soporte, incluso sin regularidad. -/
theorem evita_una_integral_mu {n : ℕ} (G : Soporte n) :
    (evitaSoporte 1 G : ℝ) = ∫ t in Ioi (0:ℝ), Real.exp (-t)*polinomioMu G t := by
  let b (I : Finset (Fin n)) := (-1:ℝ)^I.card*sumaMenores (incidenciaSoporte G) I
  have hG (k : ℕ) : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^k) (Ioi 0) := by
    simpa only [add_sub_cancel_right,Real.rpow_natCast] using
      Real.GammaIntegral_convergent (show (0:ℝ) < k+1 by positivity)
  have hγ (k : ℕ) : (∫ t in Ioi (0:ℝ), Real.exp (-t)*t^k) = k.factorial := by
    have h := Real.Gamma_eq_integral (show (0:ℝ) < k+1 by positivity)
    rw [Real.Gamma_nat_eq_factorial,add_sub_cancel_right] at h
    simpa only [Real.rpow_natCast] using h.symm
  have he (t : ℝ) : Real.exp (-t)*polinomioMu G t =
      ∑ I : Finset (Fin n), b I*(Real.exp (-t)*t^(n-I.card)) := by
    rw [polinomioMu_menores,mul_sum]
    apply sum_congr rfl
    intro I _
    dsimp [b]
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun I _ => (hG _).const_mul (b I)),evita_una_suma_menores]
  simp only [integral_const_mul,hγ,b]

end Erdos725.Articulo2
