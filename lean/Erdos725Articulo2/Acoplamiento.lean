import Erdos725Articulo2.Cuadrado

open Finset

namespace Erdos725.Articulo2

/-- Las restricciones anteriores al paso son los valores de ρ en S. -/
def permutacionesPrescritas {m : ℕ} (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) :=
  univ.filter fun π : Equiv.Perm (Fin m) => ∀ i ∈ S, π i = ρ i

/-- Intercambiar los dos orígenes fuerza la imagen de u y sólo cambia esos dos lugares. -/
def imponerImagen {m : ℕ} (u v : Fin m) (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  (Equiv.swap u (π.symm v)).trans π

theorem imponerImagen_en_destino {m : ℕ} (u v : Fin m) (π : Equiv.Perm (Fin m)) :
    imponerImagen u v π = π.trans (Equiv.swap v (π u)) := by
  ext i
  by_cases hi : i = u
  · simp [imponerImagen, hi]
  by_cases hz : i = π.symm v
  · simp [imponerImagen, hz]
  have hiv : π i ≠ v := fun h => hz (π.eq_symm_apply.mpr h)
  simp [imponerImagen, Equiv.swap_apply_of_ne_of_ne hi hz,
    Equiv.swap_apply_of_ne_of_ne hiv (π.injective.ne hi)]

/-- T es el suceso observado después del paso y Z el conjunto de valores posibles de la preimagen. -/
def fibraImagenPrescrita {m : ℕ} (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) (u : Fin m)
    (T : Finset (Equiv.Perm (Fin m))) (Z : Finset (Fin m)) :=
  (permutacionesPrescritas S ρ).filter fun π => imponerImagen u (ρ u) π ∈ T ∧ π.symm (ρ u) ∈ Z

private theorem preimagen_libre {m : ℕ} {S : Finset (Fin m)} {ρ π : Equiv.Perm (Fin m)}
    {u : Fin m} (hu : u ∉ S) (hπ : π ∈ permutacionesPrescritas S ρ) : π.symm (ρ u) ∉ S := by
  intro hz
  have he : ρ u = ρ (π.symm (ρ u)) :=
    (π.apply_symm_apply _).symm.trans ((mem_filter.mp hπ).2 _ hz)
  exact hu ((ρ.injective he).symm ▸ hz)

theorem imponerImagen_mem_prescritas {m : ℕ} {S : Finset (Fin m)} {ρ π : Equiv.Perm (Fin m)}
    {u : Fin m} (hu : u ∉ S) (hπ : π ∈ permutacionesPrescritas S ρ) :
    imponerImagen u (ρ u) π ∈ permutacionesPrescritas (insert u S) ρ := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · simp [imponerImagen]
  · have hz := preimagen_libre hu hπ
    simpa [imponerImagen, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi hu)
      (ne_of_mem_of_not_mem hi hz)] using (mem_filter.mp hπ).2 i hi

private theorem deshacer_preserva {m : ℕ} {S : Finset (Fin m)} {ρ σ : Equiv.Perm (Fin m)}
    {u z : Fin m} (hu : u ∉ S) (hz : z ∉ S) (hσ : σ ∈ permutacionesPrescritas (insert u S) ρ) :
    (Equiv.swap u z).trans σ ∈ permutacionesPrescritas S ρ := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro i hi
  have h := (mem_filter.mp hσ).2 i (mem_insert_of_mem hi)
  simpa [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi hu) (ne_of_mem_of_not_mem hi hz)] using h

private theorem preimagen_deshacer {m : ℕ} {σ : Equiv.Perm (Fin m)} {u v : Fin m}
    (hσ : σ u = v) (z : Fin m) : ((Equiv.swap u z).trans σ).symm v = z := by
  simp [← hσ]

private theorem doble_intercambio {m : ℕ} (π : Equiv.Perm (Fin m)) (u z : Fin m) :
    (Equiv.swap u z).trans ((Equiv.swap u z).trans π) = π := by
  ext i
  simp

/-- Toda permutación observada tiene una preimagen por cada origen disponible [apoyo_b.tex, 69–74].
Tomar T como la fibra de una continuación determinista permite condicionar por el resultado final. -/
theorem card_fibraImagenPrescrita {m : ℕ} (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) {u : Fin m}
    (hu : u ∉ S) (T : Finset (Equiv.Perm (Fin m))) (hT : T ⊆ permutacionesPrescritas (insert u S) ρ)
    (Z : Finset (Fin m)) : (fibraImagenPrescrita S ρ u T Z).card = T.card * (Sᶜ ∩ Z).card := by
  let e : ↥(fibraImagenPrescrita S ρ u T Z) ≃ ↥T × ↥(Sᶜ ∩ Z) := {
    toFun := fun π =>
      (⟨imponerImagen u (ρ u) π.val, (mem_filter.mp π.property).2.1⟩,
       ⟨π.val.symm (ρ u), mem_inter.mpr ⟨mem_compl.mpr (preimagen_libre hu (mem_filter.mp π.property).1),
         (mem_filter.mp π.property).2.2⟩⟩)
    invFun := fun p => by
      let σ := p.1.val
      let z := p.2.val
      have hσ := hT p.1.property
      have hz := mem_inter.mp p.2.property
      have htarget : σ u = ρ u := (mem_filter.mp hσ).2 u (mem_insert_self ..)
      have he := preimagen_deshacer htarget z
      refine ⟨(Equiv.swap u z).trans σ, mem_filter.mpr ⟨deshacer_preserva hu (mem_compl.mp hz.1) hσ, ?_, ?_⟩⟩
      · simpa only [imponerImagen, he, doble_intercambio] using p.1.property
      · simpa only [he] using hz.2
    left_inv := fun π => Subtype.ext (doble_intercambio π.val u (π.val.symm (ρ u)))
    right_inv := fun p => by
      have hσ : p.1.val u = ρ u := (mem_filter.mp (hT p.1.property)).2 u (mem_insert_self ..)
      have he := preimagen_deshacer hσ p.2.val
      apply Prod.ext
      · apply Subtype.ext
        change imponerImagen u (ρ u) ((Equiv.swap u p.2.val).trans p.1.val) = p.1.val
        rw [imponerImagen, he, doble_intercambio]
      · exact Subtype.ext he }
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_congr e

/-- Cota para un valor concreto al paso k, válida hasta la última imagen prescrita. -/
theorem cota_preimagen_prescrita {m k : ℕ} (S : Finset (Fin m)) (hk : S.card + 1 = k)
    (ρ : Equiv.Perm (Fin m)) {u : Fin m} (hu : u ∉ S) (T : Finset (Equiv.Perm (Fin m)))
    (hT : T ⊆ permutacionesPrescritas (insert u S) ρ) (z : Fin m) :
    ((fibraImagenPrescrita S ρ u T {z}).card : ℝ) / (fibraImagenPrescrita S ρ u T univ).card ≤
      1 / ((m-k+1 : ℕ) : ℝ) := by
  have hd : 0 < m-S.card := by
    simpa only [card_compl, Fintype.card_fin] using (card_pos.mpr ⟨u, mem_compl.mpr hu⟩ : 0 < Sᶜ.card)
  have he : m-k+1 = m-S.card := by omega
  rw [card_fibraImagenPrescrita S ρ hu T hT, card_fibraImagenPrescrita S ρ hu T hT,
    inter_univ, card_compl, Fintype.card_fin, he, Nat.cast_mul, Nat.cast_mul]
  by_cases h : T.card = 0
  · simp [h]
  have hT' : (T.card : ℝ) ≠ 0 := by exact_mod_cast h
  rw [mul_div_mul_left _ _ hT']
  have hz : (Sᶜ ∩ {z}).card ≤ 1 := by simpa only [card_singleton] using
    (card_le_card (inter_subset_right : Sᶜ ∩ {z} ⊆ {z}))
  gcongr
  exact_mod_cast hz

/-- La misma cota dada la observación de cualquier continuación f, en particular los pasos restantes.
El denominador cuenta las permutaciones iniciales compatibles con esa observación. -/
theorem cota_preimagen_dado_resultado_final {m k : ℕ} (S : Finset (Fin m)) (hk : S.card + 1 = k)
    (ρ : Equiv.Perm (Fin m)) {u : Fin m} (hu : u ∉ S) {β : Type*} [DecidableEq β]
    (f : Equiv.Perm (Fin m) → β) (y : β) (z : Fin m) :
    let T := (permutacionesPrescritas (insert u S) ρ).filter fun σ => f σ = y
    ((fibraImagenPrescrita S ρ u T {z}).card : ℝ) / (fibraImagenPrescrita S ρ u T univ).card ≤
      1 / ((m-k+1 : ℕ) : ℝ) :=
  cota_preimagen_prescrita S hk ρ hu _ (filter_subset _ _) z

end Erdos725.Articulo2
