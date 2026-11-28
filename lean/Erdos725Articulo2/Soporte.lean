import Erdos725Articulo2.Cuadrado

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Un rectángulo de filas permutadas ocupa igual número de casillas en cada columna y símbolo. -/
theorem simbolos_mem_soportesRegulares {a n : ℕ} {σ : Fin a → Equiv.Perm (Fin n)}
    (hσ : EsLatino σ) : Simbolos σ ∈ soportesRegulares a n :=
  mem_filter.mpr ⟨mem_univ _, card_simbolos hσ, card_columnas_simbolo hσ⟩

theorem numeroSoportes_pos {a n : ℕ} (ha : a ≤ n) : 0 < numeroSoportes a n := by
  obtain ⟨σ, hσ⟩ := card_pos.mp (L_pos a n ha)
  exact card_pos.mpr ⟨Simbolos σ, simbolos_mem_soportesRegulares (mem_filter.mp hσ).2⟩

/-- La partición por el soporte cuenta todos los rectángulos, incluidas las familias vacías. -/
theorem suma_realizaSoporte (a n : ℕ) :
    (∑ G ∈ soportesRegulares a n, realizaSoporte a G) = L a n := by
  classical
  have hmap : (Lat a n : Set _).MapsTo (@Simbolos a n) (soportesRegulares a n : Set _) := by
    intro σ hσ
    exact simbolos_mem_soportesRegulares (σ := σ) (mem_filter.mp (show σ ∈ Lat a n from hσ)).2
  simpa only [L, realizaSoporte, funext_iff] using (card_eq_sum_card_fiberwise hmap).symm

/-- Complemento en cada columna, con el alfabeto completo `Fin n`. -/
def complementoSoporte {n : ℕ} (G : Soporte n) : Soporte n := fun i => (G i)ᶜ

theorem complementoSoporte_involutivo {n : ℕ} (G : Soporte n) :
    complementoSoporte (complementoSoporte G) = G := by
  funext i
  simp [complementoSoporte]

theorem complementoSoporte_mem {a n : ℕ} {G : Soporte n} (hG : G ∈ soportesRegulares a n) :
    complementoSoporte G ∈ soportesRegulares (n-a) n := by
  obtain ⟨hcol, hsimb⟩ := (mem_filter.mp hG).2
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro i
    simp [complementoSoporte, card_compl, hcol i]
  · intro s
    have he : (univ.filter fun i => s ∈ complementoSoporte G i) =
        (univ.filter fun i => s ∈ G i)ᶜ := by
      ext i
      simp [complementoSoporte]
    rw [he, card_compl, Fintype.card_fin, hsimb s]

/-- Biyectividad del complemento entre los soportes de grados `n-j` y `j`. -/
def equivComplementoSoportes {j n : ℕ} (hj : j ≤ n) :
    ↥(soportesRegulares (n-j) n) ≃ ↥(soportesRegulares j n) where
  toFun G := ⟨complementoSoporte G.val,
    by simpa only [Nat.sub_sub_self hj] using complementoSoporte_mem G.property⟩
  invFun H := ⟨complementoSoporte H.val, complementoSoporte_mem H.property⟩
  left_inv G := Subtype.ext (complementoSoporte_involutivo G.val)
  right_inv H := Subtype.ext (complementoSoporte_involutivo H.val)

theorem numeroSoportes_complemento {j n : ℕ} (hj : j ≤ n) :
    numeroSoportes (n-j) n = numeroSoportes j n := by
  simpa only [numeroSoportes, Fintype.card_coe] using Fintype.card_congr (equivComplementoSoportes hj)

/-- En un corte completo, las filas que evitan el soporte inicial ocupan todo su complemento. -/
theorem evitaSoporte_eq_realiza_complemento {j n : ℕ} (hj : j ≤ n) {G : Soporte n}
    (hG : G ∈ soportesRegulares (n-j) n) :
    evitaSoporte j G = realizaSoporte j (complementoSoporte G) := by
  unfold evitaSoporte realizaSoporte
  congr 1
  apply filter_congr
  intro σ hσ
  have hlat : EsLatino σ := (mem_filter.mp hσ).2
  have hcomp : complementoSoporte G ∈ soportesRegulares j n :=
    by simpa only [Nat.sub_sub_self hj] using complementoSoporte_mem hG
  constructor
  · intro he i
    apply eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨r, _, rfl⟩ := mem_image.mp hs
      exact mem_compl.mpr (he r i)
    · rw [card_simbolos hlat, (mem_filter.mp hcomp).2.1 i]
  · intro hr r i
    have hs : σ r i ∈ Simbolos σ i := mem_image_of_mem _ (mem_univ r)
    rw [hr i] at hs
    exact mem_compl.mp hs

theorem suma_evitaSoporte_completo {j n : ℕ} (hj : j ≤ n) :
    (∑ G ∈ soportesRegulares (n-j) n, evitaSoporte j G) = L j n := by
  let e := equivComplementoSoportes hj
  calc
    _ = ∑ G ∈ soportesRegulares (n-j) n, realizaSoporte j (complementoSoporte G) :=
      sum_congr rfl fun _ hG => evitaSoporte_eq_realiza_complemento hj hG
    _ = ∑ G : ↥(soportesRegulares (n-j) n), realizaSoporte j (e G).val :=
      (sum_coe_sort _ (fun G => realizaSoporte j (complementoSoporte G))).symm
    _ = ∑ H : ↥(soportesRegulares j n), realizaSoporte j H.val :=
      e.sum_comp (fun H : ↥(soportesRegulares j n) => realizaSoporte j H.val)
    _ = _ := by rw [sum_coe_sort, suma_realizaSoporte]

end Erdos725.Articulo2
