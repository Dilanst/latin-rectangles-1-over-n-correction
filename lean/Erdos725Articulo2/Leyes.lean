import Erdos725Articulo2.Corte
import Erdos725Articulo2.Enunciados

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Un rectángulo de a+b filas proporciona un sumando positivo en el corte. -/
theorem suma_evita_pos {a b n : ℕ} (hk : a+b ≤ n) :
    0 < ∑ G ∈ soportesRegulares a n, evitaSoporte b G := by
  classical
  by_contra! h
  have hz (G : Soporte n) (hG : G ∈ soportesRegulares a n) : evitaSoporte b G = 0 := by
    have hh : evitaSoporte b G ≤ ∑ U ∈ soportesRegulares a n, evitaSoporte b U :=
      Finset.single_le_sum (f := fun U => evitaSoporte b U) (fun _ _ => Nat.zero_le _) hG
    omega
  have hc := L_pos (a+b) n hk
  rw [suma_producto_corte] at hc
  have hs : ∑ G ∈ soportesRegulares a n, realizaSoporte a G * evitaSoporte b G = 0 :=
    Finset.sum_eq_zero fun G hG => by rw [hz G hG, Nat.mul_zero]
  omega

/-- Identificación de los tres recuentos de la proposición de corte [cuadrado.tex:7–20]. -/
theorem identidades_corte : IdentidadesCorte := by
  refine ⟨fun a b n _ => suma_producto_corte a b n, fun a n _ => (suma_realizaSoporte a n).symm, ?_⟩
  intro j n hj
  unfold Q
  rw [Nat.sub_add_cancel hj, numeroSoportes_complemento hj, suma_evitaSoporte_completo hj]

/-- En el corte completo se pueden intercambiar las dos alturas. -/
theorem Q_corte_simetrico {j n : ℕ} (hj : j ≤ n) :
    Q (n-j) j n = Q j (n-j) n := by
  have h1 := identidades_corte.2.2 j n hj
  have h2 := identidades_corte.2.2 (n-j) n (Nat.sub_le ..)
  have hsub : n - (n-j) = j := by omega
  rw [hsub, numeroSoportes_complemento hj, mul_comm (L j n : ℝ)] at h2
  exact h1.trans h2.symm

/-- La normalización de ambas medidas es uno cuando a ≤ n. -/
theorem masas_soportes_uno {a n : ℕ} (ha : a ≤ n) :
    mediaUniforme (n := n) a (fun _ => 1) = 1 ∧ mediaLatina (n := n) a (fun _ => 1) = 1 := by
  classical
  have hB : (numeroSoportes a n : ℝ) ≠ 0 := by exact_mod_cast (numeroSoportes_pos ha).ne'
  have hL : (L a n : ℝ) ≠ 0 := by exact_mod_cast (L_pos a n ha).ne'
  constructor
  · unfold mediaUniforme
    simpa [numeroSoportes] using (div_self hB)
  · unfold mediaLatina
    simp only [mul_one, ← Nat.cast_sum]
    rw [suma_realizaSoporte, div_self hL]

/-- Fibras del mapa que asigna a cada rectángulo su soporte. -/
theorem mediaLatina_eq_media_rectangulos (a n : ℕ) (f : Soporte n → ℝ) :
    mediaLatina a f = mediaLat a n (fun σ => f (Simbolos σ)) := by
  classical
  unfold mediaLatina mediaLat
  congr 1
  calc
    _ = ∑ G ∈ soportesRegulares a n,
          ∑ σ ∈ (Lat a n).filter (fun σ => Simbolos σ = G), f (Simbolos σ) := by
      apply Finset.sum_congr rfl
      intro G hG
      have hr : ((Lat a n).filter fun σ => Simbolos σ = G) =
          ((Lat a n).filter fun σ => ∀ i, Simbolos σ i = G i) := by
        ext σ
        simp only [mem_filter]
        constructor
        · rintro ⟨hm, h⟩
          exact ⟨hm, fun i => congrFun h i⟩
        · rintro ⟨hm, h⟩
          exact ⟨hm, funext h⟩
      rw [show (realizaSoporte a G : ℝ) =
        (((Lat a n).filter fun σ => Simbolos σ = G).card : ℝ) by rw [hr]; rfl]
      rw [← nsmul_eq_mul]
      rw [← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [(mem_filter.mp hσ).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun σ hσ =>
      simbolos_mem_soportesRegulares (mem_filter.mp hσ).2) _

/-- Las dos leyes dan el cociente de conteos de un corte etiquetado [cuadrado.tex:14–17]. -/
theorem Q_eq_cociente_medias {a b n : ℕ} (hk : a+b ≤ n) :
    Q a b n =
      mediaLatina (n := n) a (fun G => (evitaSoporte b G : ℝ)) /
        mediaUniforme (n := n) a (fun G => (evitaSoporte b G : ℝ)) := by
  have ha : a ≤ n := by omega
  have hB : (numeroSoportes a n : ℝ) ≠ 0 := by exact_mod_cast (numeroSoportes_pos ha).ne'
  have hL : (L a n : ℝ) ≠ 0 := by exact_mod_cast (L_pos a n ha).ne'
  have hF : ((∑ G ∈ soportesRegulares a n, evitaSoporte b G : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (suma_evita_pos hk).ne'
  have hp := congrArg (fun z : ℕ => (z : ℝ)) (suma_producto_corte a b n)
  push_cast at hp
  unfold Q mediaLatina mediaUniforme
  rw [← hp, ← Nat.cast_sum]
  field_simp

/-- Bayes en un espacio finito uniforme, para dos eventos de masa positiva. -/
theorem condicion_finita {α : Type*} [DecidableEq α] (Ω P S : Finset α)
    (hP : P ⊆ Ω) (_hS : S ⊆ Ω) (hp : 0 < P.card) (hs : 0 < S.card) :
    ((P ∩ S).card : ℝ)/S.card =
      ((P.card : ℝ)/Ω.card) * (((S ∩ P).card : ℝ)/P.card) / ((S.card : ℝ)/Ω.card) := by
  have hω := lt_of_lt_of_le hp (Finset.card_le_card hP)
  have hω' : (Ω.card : ℝ) ≠ 0 := by exact_mod_cast hω.ne'
  have hp' : (P.card : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hs' : (S.card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [Finset.inter_comm S P]
  field_simp

end Erdos725.Articulo2
