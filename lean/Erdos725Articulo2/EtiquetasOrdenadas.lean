import Erdos725Articulo2.ColisionesTresLazos

open Finset

namespace Erdos725.Articulo2

private noncomputable def etiquetarSoporte {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℕ} (S : Finset ι)
    (e : Fin v ≃ S) : Fin v ↪ ι := e.toEmbedding.trans (Function.Embedding.subtype (·∈S))

private theorem imagen_etiquetas {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℕ} (S : Finset ι)
    (e : Fin v ≃ S) : univ.map (etiquetarSoporte S e)=S := by
  ext x
  simp only [mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩; exact (e i).property
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩

private theorem numero_etiquetas_soporte {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℕ}
    (S : Finset ι) (hS : S.card=v) :
    (univ.filter (fun f : Fin v ↪ ι => univ.map f=S)).card=v.factorial := by
  let T := univ.filter (fun f : Fin v ↪ ι => univ.map f=S)
  let F (e : Fin v ≃ S) : T := ⟨etiquetarSoporte S e,mem_filter.mpr ⟨mem_univ _,imagen_etiquetas S e⟩⟩
  have hi : Function.Injective F := by
    intro e d h
    ext i
    exact congrArg (fun z : T => z.val i) h
  have hs : Function.Surjective F := by
    intro f
    have hf := (mem_filter.mp f.property).2
    let g (i : Fin v) : S := ⟨f.val i, hf ▸ (mem_map.mpr ⟨i,mem_univ _,rfl⟩ : f.val i∈univ.map f.val)⟩
    have hgi : Function.Injective g := fun i j h => f.val.injective (congrArg Subtype.val h)
    have hgs : Function.Surjective g := by
      intro y
      have hm : y.val∈univ.map f.val := by rw [hf]; exact y.property
      obtain ⟨j,_,hj⟩ := mem_map.mp hm
      exact ⟨j,Subtype.ext hj⟩
    refine ⟨Equiv.ofBijective g ⟨hgi,hgs⟩,Subtype.ext ?_⟩
    ext i; rfl
  let e := Equiv.ofBijective F ⟨hi,hs⟩
  have hcard := Fintype.card_congr e
  have hbase : Fin v ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS) : S ≃ Fin v).symm
  rw [Fintype.card_equiv hbase,Fintype.card_fin,Fintype.card_coe] at hcard
  exact hcard.symm

/-- Para una función de soporte, la suma sobre asignaciones ordenadas
inyectivas cuenta cada soporte exactamente v! veces. -/
theorem etiquetas_soportes_ordenados {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ℕ)
    {G : Type*} [AddCommMonoid G] (w : Finset ι→G) :
    (∑ f : Fin v ↪ ι, w (univ.map f))=v.factorial • ∑ S∈(univ : Finset ι).powersetCard v, w S := by
  classical
  have hh (f : Fin v↪ι) (_ : f∈univ) : univ.map f∈(univ : Finset ι).powersetCard v := by
    simp
  rw [←sum_fiberwise_of_maps_to' hh w,Finset.smul_sum]
  apply sum_congr rfl
  intro S hS
  rw [sum_const,numero_etiquetas_soporte S (mem_powersetCard.mp hS).2]

end Erdos725.Articulo2
