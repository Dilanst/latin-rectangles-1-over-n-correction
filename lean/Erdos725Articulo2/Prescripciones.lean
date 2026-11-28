import Erdos725Articulo2.Leyes

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Probabilidad de E en una población finita con la ley uniforme. Se usa con población positiva. -/
noncomputable def proporcion {α : Type*} [DecidableEq α] (E población : Finset α) : ℝ :=
  ((E ∩ población).card : ℝ) / población.card

/-- Identidad antes y después de imponer cuatro observaciones; admite sitios ya fijados. -/
theorem condicion_cuatro {α : Type*} [DecidableEq α] (Ω : Finset α)
    (valida : α → Prop) [DecidablePred valida]
    (obs : Fin 4 → α → Prop) [DecidablePred (fun ω => ∀ i, obs i ω)]
    (hp : ∃ ω ∈ Ω, ∀ i, obs i ω) (hs : ∃ ω ∈ Ω, valida ω) :
    let P := Ω.filter fun ω => ∀ i, obs i ω
    let S := Ω.filter valida
    proporcion P S = proporcion P Ω * proporcion S P / proporcion S Ω := by
  classical
  dsimp only
  let P := Ω.filter fun ω => ∀ i, obs i ω
  let S := Ω.filter valida
  change proporcion P S = proporcion P Ω * proporcion S P / proporcion S Ω
  have hp' : 0 < P.card := Finset.card_pos.mpr (by
    obtain ⟨ω, hω, h⟩ := hp
    exact ⟨ω, mem_filter.mpr ⟨hω, h⟩⟩)
  have hs' : 0 < S.card := Finset.card_pos.mpr (by
    obtain ⟨ω, hω, h⟩ := hs
    exact ⟨ω, mem_filter.mpr ⟨hω, h⟩⟩)
  have hP : P ⊆ Ω := Finset.filter_subset .. 
  have hS : S ⊆ Ω := Finset.filter_subset ..
  have eqn := condicion_finita Ω P S hP hS hp' hs'
  unfold proporcion
  rw [Finset.inter_eq_left.mpr hP, Finset.inter_eq_left.mpr hS]
  exact eqn

/-- Una prescripción de cuatro entradas de permutaciones, con fila, columna y símbolo. -/
def observaFila {a n : ℕ} (u : Fin 4 → Fin a × Fin n × Fin n) (i : Fin 4)
    (σ : Fin a → Equiv.Perm (Fin n)) : Prop := σ (u i).1 (u i).2.1 = (u i).2.2

/-- Una arista marcada prescribe la pareja de puntos en la biyección de los an puntos. -/
def observaPuntos {a n : ℕ} (u : Fin 4 → (Fin n × Fin a) × (Fin n × Fin a))
    (i : Fin 4) (π : Equiv.Perm (Fin n × Fin a)) : Prop := π (u i).1 = (u i).2

/-- Dos puntos distintos de una columna tienen extremos en símbolos distintos. -/
def emparejamientoSimple {a n : ℕ} (π : Equiv.Perm (Fin n × Fin a)) : Prop :=
  ∀ j : Fin n, Function.Injective fun i : Fin a => (π (j,i)).1

/-- Condicionamiento sobre cuatro entradas en la familia de filas etiquetadas. -/
theorem cuatro_filas_latinas {a n : ℕ} (u : Fin 4 → Fin a × Fin n × Fin n)
    (hp : ∃ σ : Fin a → Equiv.Perm (Fin n), ∀ i, observaFila u i σ) (ha : a ≤ n) :
    let Ω : Finset (Fin a → Equiv.Perm (Fin n)) := univ
    let P := Ω.filter fun σ => ∀ i, σ (u i).1 (u i).2.1 = (u i).2.2
    proporcion P (Lat a n) = proporcion P Ω * proporcion (Lat a n) P / proporcion (Lat a n) Ω := by
  classical
  have hs := card_pos.mp (L_pos a n ha)
  obtain ⟨σ, hσ⟩ := hs
  simpa only [Erdos725.Articulo1.Lat] using
    (condicion_cuatro (Ω := (univ : Finset (Fin a → Equiv.Perm (Fin n)))) EsLatino
      (fun i r => r (u i).1 (u i).2.1 = (u i).2.2)
      (by obtain ⟨r, hr⟩ := hp; exact ⟨r, mem_univ _, hr⟩)
      ⟨σ, mem_univ _, (mem_filter.mp hσ).2⟩)

/-- Condicionamiento sobre cuatro parejas marcadas en la ley de biyecciones. -/
theorem cuatro_pares_simples {a n : ℕ} (u : Fin 4 → (Fin n × Fin a) × (Fin n × Fin a))
    (hp : ∃ π : Equiv.Perm (Fin n × Fin a), ∀ i, observaPuntos u i π)
    (hs : ∃ π : Equiv.Perm (Fin n × Fin a), emparejamientoSimple π) :
    let Ω : Finset (Equiv.Perm (Fin n × Fin a)) := univ
    let P := Ω.filter fun π => ∀ i, π (u i).1 = (u i).2
    let S := Ω.filter fun π => ∀ j : Fin n, ∀ x y : Fin a,
      (π (j,x)).1 = (π (j,y)).1 → x = y
    proporcion P S = proporcion P Ω * proporcion S P / proporcion S Ω := by
  classical
  let simple := fun (π : Equiv.Perm (Fin n × Fin a)) => ∀ j : Fin n, ∀ x y : Fin a,
    (π (j,x)).1 = (π (j,y)).1 → x = y
  apply condicion_cuatro (Ω := (univ : Finset (Equiv.Perm (Fin n × Fin a)))) simple
    (fun i π => π (u i).1 = (u i).2)
  · obtain ⟨π, h⟩ := hp
    exact ⟨π, mem_univ _, h⟩
  · obtain ⟨π, h⟩ := hs
    exact ⟨π, mem_univ _, fun j _ _ hxy => h j hxy⟩

end Erdos725.Articulo2
