import Erdos725Articulo2.IntegralTorresDos

open Finset Set Erdos725.Articulo1

namespace Erdos725.Articulo2

variable {n : ℕ}

private theorem cuenta_prescripciones (I : Finset (Fin n)) (f : Fin n → Fin n) :
    (univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i ∈ I, π i = f i)).card =
    if Set.InjOn f I then (n-I.card).factorial else 0 := by
  classical
  split_ifs with h
  · let e : ↥I ≃ ↥(I.image f) := Equiv.ofBijective
      (fun i : ↥I => (⟨f i,mem_image_of_mem f i.property⟩ : ↥(I.image f)))
      ⟨fun i j he => Subtype.ext (h i.property j.property (congrArg Subtype.val he)), fun y => by
        obtain ⟨i,hi,he⟩ := mem_image.mp y.property
        exact ⟨⟨i,hi⟩,Subtype.ext he⟩⟩
    let ρ := e.extendSubtype
    have hρ (i : Fin n) (hi : i ∈ I) : ρ i = f i := e.extendSubtype_apply_of_mem i hi
    calc
      _ = (permsOfFinset Iᶜ).card := by
        apply card_bij (fun π _ => π.trans ρ.symm)
        · intro π hπ
          rw [mem_perms_of_finset_iff]
          intro i hmove
          apply mem_compl.mpr
          intro hi
          apply hmove
          change ρ.symm (π i) = i
          rw [(mem_filter.mp hπ).2 i hi, ← hρ i hi, ρ.symm_apply_apply]
        · intro π _ τ _ he
          exact Equiv.ext (fun i => ρ.symm.injective (congrArg (fun g : Equiv.Perm (Fin n) => g i) he))
        · intro π hπ
          refine ⟨π.trans ρ,mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩,?_⟩
          · have hfix : π i = i := by
              by_contra hm
              exact (mem_compl.mp (mem_perms_of_finset_iff.mp hπ hm)) hi
            change ρ (π i) = f i
            rw [hfix,hρ i hi]
          · ext i; simp
      _ = _ := by rw [card_perms_of_finset,card_compl,Fintype.card_fin]
  · apply card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
    intro π _ hp
    exact h (fun i hi j hj hij => π.injective ((hp i hi).trans (hij.trans (hp j hj).symm)))

private def asigna (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) (i : Fin n) :=
  if i ∈ B then σ i else i

private theorem asigna_inyectiva (σ : Equiv.Perm (Fin n)) {B I : Finset (Fin n)} (hB : B ⊆ I) :
    Set.InjOn (asigna σ B) I ↔ Disjoint (I\B) (B.image σ) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h j hj hs
    obtain ⟨i,hi,he⟩ := mem_image.mp hs
    have hij : asigna σ B i = asigna σ B j := by simp [asigna,hi,(mem_sdiff.mp hj).2,he]
    exact (mem_sdiff.mp hj).2 (h (hB hi) (mem_sdiff.mp hj).1 hij ▸ hi)
  · intro h i hi j hj he
    by_cases hib : i ∈ B <;> by_cases hjb : j ∈ B
    · exact σ.injective (by simpa [asigna,hib,hjb] using he)
    · have hij : σ i = j := by simpa [asigna,hib,hjb] using he
      exact (h (mem_sdiff.mpr ⟨hj,hjb⟩) (mem_image.mpr ⟨i,hib,hij⟩)).elim
    · have hij : i = σ j := by simpa [asigna,hib,hjb] using he
      exact (h (mem_sdiff.mpr ⟨hi,hib⟩) (mem_image.mpr ⟨j,hjb,hij.symm⟩)).elim
    · simpa [asigna,hib,hjb] using he

private theorem producto_indicadores (A : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    (∏ i ∈ A, if p i then (1:ℝ) else 0) = if ∀ i ∈ A, p i then 1 else 0 := by
  by_cases h : ∀ i ∈ A,p i
  · rw [if_pos h]
    exact prod_eq_one (fun i hi => if_pos (h i hi))
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi,h⟩ := h
    exact prod_eq_zero hi (if_neg h)

/-- En un menor de columnas I, B marca la segunda arista de cada torre.
Las imágenes de B deben evitar las torres colocadas en la diagonal. -/
theorem sumaMenores_dos_orientaciones (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i)
    (I : Finset (Fin n)) : sumaMenores (prohibidasDos σ) I =
    ∑ B ∈ I.powerset, if Disjoint (I\B) (B.image σ) then (1:ℝ) else 0 := by
  classical
  have hentry (π : Equiv.Perm (Fin n)) (i : Fin n) : prohibidasDos σ (π i) i =
      (if π i = σ i then (1:ℝ) else 0) + (if π i=i then (1:ℝ) else 0) := by
    by_cases hi : π i=σ i
    · simp [prohibidasDos,hi,hσ i]
    · by_cases he : π i=i
      · simp [prohibidasDos,he,(hσ i).symm]
      · simp [prohibidasDos,hi,he]
  have hterm (π : Equiv.Perm (Fin n)) (B : Finset (Fin n)) (hB : B ⊆ I) :
      ((∏ i ∈ B, if π i=σ i then (1:ℝ) else 0) *
       ∏ i ∈ I\B, if π i=i then (1:ℝ) else 0) =
      if ∀ i ∈ I, π i=asigna σ B i then 1 else 0 := by
    have he : (∀ i ∈ I, π i=asigna σ B i) ↔
        (∀ i ∈ B, π i=σ i) ∧ ∀ i ∈ I\B, π i=i := by
      constructor
      · intro h
        exact ⟨fun i hi => by simpa [asigna,hi] using h i (hB hi),
          fun i hi => by simpa [asigna,(mem_sdiff.mp hi).2] using h i (mem_sdiff.mp hi).1⟩
      · intro h i hi
        by_cases h' : i ∈ B
        · simpa [asigna,h'] using h.1 i h'
        · simpa [asigna,h'] using h.2 i (mem_sdiff.mpr ⟨hi,h'⟩)
    simp only [producto_indicadores,he]
    split_ifs <;> simp_all
  unfold sumaMenores
  simp_rw [hentry,Finset.prod_add]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro B hB
  have hs := mem_powerset.mp hB
  simp_rw [hterm _ B hs]
  simp only [sum_boole,cuenta_prescripciones,asigna_inyectiva σ hs]
  have hf : ((n-I.card).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  split_ifs <;> simp [hf]

private theorem suma_superconjuntos (B : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    (∑ I ∈ univ.filter (fun I : Finset (Fin n) => B ⊆ I), f I) =
      ∑ A ∈ Bᶜ.powerset, f (A ∪ B) := by
  apply sum_bij' (fun I _ => I\B) (fun A _ => A ∪ B)
  · intro I _; exact mem_powerset.mpr (fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2)
  · intro A _; exact mem_filter.mpr ⟨mem_univ _, subset_union_right⟩
  · intro I hi; exact sdiff_union_of_subset (mem_filter.mp hi).2
  · intro A hA
    ext i
    have hnB (hi : i ∈ A) : i ∉ B := mem_compl.mp (mem_powerset.mp hA hi)
    simp only [mem_sdiff,Finset.mem_union]
    tauto
  · intro I hi; rw [sdiff_union_of_subset (mem_filter.mp hi).2]

/-- Peso binario: B son las segundas aristas seleccionadas; las columnas
fuera de B conservan o pierden la posibilidad de seleccionar la diagonal. -/
noncomputable def pesoOrientacion (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) (t : ℝ) :=
  (-1:ℝ)^B.card * ∏ i ∈ Bᶜ, (t - if i ∉ B.image σ then 1 else 0)

theorem polinomioTorresDos_orientado (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) (t : ℝ) :
    polinomioTorresDos σ t = ∑ B : Finset (Fin n), pesoOrientacion σ B t := by
  classical
  let F (I B : Finset (Fin n)) := (-1:ℝ)^I.card *
    (if Disjoint (I\B) (B.image σ) then 1 else 0) * t^(n-I.card)
  have hs (I : Finset (Fin n)) : (-1:ℝ)^I.card * sumaMenores (prohibidasDos σ) I * t^(n-I.card) =
      ∑ B : Finset (Fin n), if B ⊆ I then F I B else 0 := by
    rw [sumaMenores_dos_orientaciones σ hσ, mul_sum, sum_mul, ← sum_filter]
    have hset : univ.filter (fun B : Finset (Fin n) => B ⊆ I) = I.powerset := by ext; simp
    rw [hset]
  unfold polinomioTorresDos
  simp_rw [hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [← sum_filter,suma_superconjuntos B (fun I => F I B),pesoOrientacion, Finset.prod_sub, mul_sum]
  apply sum_congr rfl
  intro A hA
  have hsub := mem_powerset.mp hA
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun i h => mem_compl.mp (hsub h)
  have hdiff : (A∪B)\B = A := by ext i; simp only [mem_sdiff,Finset.mem_union]; exact
    ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h,Finset.disjoint_left.mp hdis h⟩⟩
  have hdiff' : (Bᶜ\A).card = n-(A.card+B.card) := by
    rw [card_sdiff_of_subset hsub,card_compl,Fintype.card_fin]
    omega
  dsimp only [F]
  rw [card_union_of_disjoint hdis, hdiff, prod_const, hdiff', producto_indicadores, pow_add]
  simp only [← Finset.disjoint_left]
  ring

end Erdos725.Articulo2
