import Erdos725Articulo2.EmparejamientosBorrado
import Erdos725Articulo2.MuIntegralSoporte

open Finset
namespace Erdos725.Articulo2

abbrev VerticeSoporte (n : ℕ) := Fin n ⊕ Fin n

def aristaSoporte {n : ℕ} (i s : Fin n) : Finset (VerticeSoporte n) := {Sum.inl i,Sum.inr s}

theorem aristaSoporte_igual {n : ℕ} {i s j t : Fin n} :
    aristaSoporte i s=aristaSoporte j t ↔ i=j ∧ s=t := by
  constructor
  · intro h
    have hi : Sum.inl i ∈ aristaSoporte j t := h ▸ mem_insert_self _ _
    have hs : Sum.inr s ∈ aristaSoporte j t := by rw [← h]; simp [aristaSoporte]
    simpa [aristaSoporte] using And.intro hi hs
  · rintro ⟨rfl,rfl⟩
    rfl

def grafoSoporte {n : ℕ} (G : Soporte n) : GrafoAristas (VerticeSoporte n) where
  aristas := (univ.filter (fun p : Fin n × Fin n => p.2 ∈ G p.1)).image (fun p => aristaSoporte p.1 p.2)
  dos := by
    intro p hp
    obtain ⟨⟨i,s⟩,_,rfl⟩ := mem_image.mp hp
    simp [aristaSoporte]

theorem arista_en_grafo {n : ℕ} (G : Soporte n) (i s : Fin n) :
    aristaSoporte i s ∈ (grafoSoporte G).aristas ↔ s ∈ G i := by
  simp [grafoSoporte,aristaSoporte_igual]

private abbrev Parcial {n : ℕ} (G : Soporte n) :=
  Σ I : Finset (Fin n), Σ V : Finset (Fin n), ↥(emparejamientosMenor G I V)

private def envia {n : ℕ} {G : Soporte n} (p : Parcial G) :
    Finset (Finset (VerticeSoporte n)) :=
  univ.image (fun i : p.1 => aristaSoporte i.val (p.2.2.val i).val)

private theorem envia_iff {n : ℕ} {G : Soporte n} (p : Parcial G) (i s : Fin n) :
    aristaSoporte i s ∈ envia p ↔ ∃ h : i ∈ p.1, (p.2.2.val ⟨i,h⟩).val=s := by
  constructor
  · intro hh
    obtain ⟨j,_,he⟩ := mem_image.mp hh
    obtain ⟨rfl,hs⟩ := aristaSoporte_igual.mp he
    exact ⟨j.property,hs⟩
  · rintro ⟨hi,rfl⟩
    exact mem_image_of_mem _ (mem_univ (⟨i,hi⟩ : p.1))

private theorem envia_card {n : ℕ} {G : Soporte n} (p : Parcial G) : (envia p).card=p.1.card := by
  rw [envia,card_image_of_injective _ (fun i j h => Subtype.ext (aristaSoporte_igual.mp h).1)]
  simp

private theorem envia_valida {n : ℕ} {G : Soporte n} (p : Parcial G) :
    envia p ∈ (grafoSoporte G).emparejamientos univ := by
  rw [GrafoAristas.emparejamientos_iff]
  refine ⟨?_,fun _ _ => subset_univ _,?_⟩
  · intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact (arista_en_grafo _ _ _).mpr ((mem_filter.mp p.2.2.property).2 j)
  · intro e he f hf hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    apply Finset.disjoint_left.mpr
    rintro (k|s) hi hj
    · simp [aristaSoporte] at hi hj
      have h : i=j := Subtype.ext (hi.symm.trans hj)
      exact hne (congrArg (fun t : p.1 => aristaSoporte t.val (p.2.2.val t).val) h)
    · simp [aristaSoporte] at hi hj
      have h : i=j := p.2.2.val.injective (Subtype.ext (hi.symm.trans hj))
      exact hne (congrArg (fun t : p.1 => aristaSoporte t.val (p.2.2.val t).val) h)

private theorem envia_inyectiva {n : ℕ} {G : Soporte n} : Function.Injective (envia (G:=G)) := by
  rintro ⟨I,V,e⟩ ⟨J,W,f⟩ hh
  have h (i s : Fin n) : (∃ hi : i ∈ I, (e.val ⟨i,hi⟩).val=s) ↔
      ∃ hj : i ∈ J, (f.val ⟨i,hj⟩).val=s := by
    rw [← envia_iff (p:=⟨I,V,e⟩),← envia_iff (p:=⟨J,W,f⟩),hh]
  have hI : I=J := by
    ext i
    exact ⟨fun hi => ((h i _).mp ⟨hi,rfl⟩).choose,fun hj => ((h i _).mpr ⟨hj,rfl⟩).choose⟩
  subst J
  have hV : V=W := by
    ext s
    constructor
    · intro hs
      obtain ⟨i,hi⟩ := e.val.surjective ⟨s,hs⟩
      obtain ⟨_,ht⟩ := (h i s).mp ⟨i.property,congrArg Subtype.val hi⟩
      exact ht ▸ (f.val i).property
    · intro hs
      obtain ⟨i,hi⟩ := f.val.surjective ⟨s,hs⟩
      obtain ⟨_,ht⟩ := (h i s).mpr ⟨i.property,congrArg Subtype.val hi⟩
      exact ht ▸ (e.val i).property
  subst W
  have hef : e=f := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact Subtype.ext (((h i _).mp ⟨i.property,rfl⟩).choose_spec.symm)
  subst f
  rfl

private theorem envia_sobreyectiva {n : ℕ} {G : Soporte n} (M : Finset (Finset (VerticeSoporte n)))
    (hM : M ∈ (grafoSoporte G).emparejamientos univ) : ∃ p : Parcial G, envia p=M := by
  classical
  obtain ⟨hA,_,hD⟩ := (GrafoAristas.emparejamientos_iff _ _ _).mp hM
  have h1 (i s t : Fin n) (hs : aristaSoporte i s ∈ M) (ht : aristaSoporte i t ∈ M) : s=t := by
    by_contra h
    exact Finset.disjoint_left.mp (hD _ hs _ ht (fun hh => h (aristaSoporte_igual.mp hh).2))
      (mem_insert_self _ _) (mem_insert_self _ _)
  have h2 (s i j : Fin n) (hi : aristaSoporte i s ∈ M) (hj : aristaSoporte j s ∈ M) : i=j := by
    by_contra h
    exact Finset.disjoint_left.mp (hD _ hi _ hj (fun hh => h (aristaSoporte_igual.mp hh).1))
      (show Sum.inr s ∈ aristaSoporte i s by simp [aristaSoporte]) (by simp [aristaSoporte])
  let I := univ.filter fun i : Fin n => ∃ s, aristaSoporte i s ∈ M
  let V := univ.filter fun s : Fin n => ∃ i, aristaSoporte i s ∈ M
  have hex (i : I) : ∃ s, aristaSoporte i s ∈ M := (mem_filter.mp i.property).2
  let f (i : I) : V := ⟨(hex i).choose,mem_filter.mpr ⟨mem_univ _,i,(hex i).choose_spec⟩⟩
  have hf (i : I) : aristaSoporte i (f i) ∈ M := (hex i).choose_spec
  let e : ↥I ≃ ↥V := Equiv.ofBijective f ⟨fun i j hj => Subtype.ext (h2 _ _ _ (hf i) (hj ▸ hf j)),by
    intro s
    obtain ⟨i,hi⟩ := (mem_filter.mp s.property).2
    let j : I := ⟨i,mem_filter.mpr ⟨mem_univ _,s,hi⟩⟩
    exact ⟨j,Subtype.ext (h1 _ _ _ (hf j) hi)⟩⟩
  have he : e ∈ emparejamientosMenor G I V := mem_filter.mpr ⟨mem_univ _, fun i =>
    (arista_en_grafo G _ _).mp (hA (hf i))⟩
  let p : Parcial G := ⟨I,V,e,he⟩
  refine ⟨p,?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hf i
  · intro ha
    obtain ⟨⟨i,s⟩,_,rfl⟩ := mem_image.mp (hA ha)
    let j : I := ⟨i,mem_filter.mpr ⟨mem_univ _,s,ha⟩⟩
    exact (envia_iff p i s).mpr ⟨j.property,h1 _ _ _ (hf j) ha⟩

private noncomputable def equivalenciaFisica {n : ℕ} (G : Soporte n) :
    Parcial G ≃ ↥((grafoSoporte G).emparejamientos univ) :=
  Equiv.ofBijective (fun p => ⟨envia p,envia_valida p⟩) ⟨fun _ _ h => envia_inyectiva (congrArg Subtype.val h),
    fun M => by obtain ⟨p,hp⟩ := envia_sobreyectiva M.val M.property; exact ⟨p,Subtype.ext hp⟩⟩

/-- Función μ sobre cualquier anillo de coeficientes, con los mismos conteos físicos. -/
def evaluaMu {K : Type*} [CommRing K] {n : ℕ} (G : Soporte n) (t : K) : K :=
  ∑ k ∈ range (n+1), (-1:K)^k * numeroEmparejamientos G k * t^(n-k)

theorem suma_card_emparejamientos {K : Type*} [CommSemiring K] {n : ℕ} (G : Soporte n) (w : ℕ → K) :
    (∑ M ∈ (grafoSoporte G).emparejamientos univ, w M.card) =
      ∑ k ∈ range (n+1), (numeroEmparejamientos G k : K)*w k := by
  classical
  have hcard (I : Finset (Fin n)) (_ : I ∈ univ) : I.card ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ I))
  calc
    _ = ∑ M : ↥((grafoSoporte G).emparejamientos univ), w M.val.card := (sum_coe_sort _ _).symm
    _ = ∑ p : Parcial G, w p.1.card := by
      rw [← (equivalenciaFisica G).sum_comp]
      exact sum_congr rfl (fun p _ => congrArg w (envia_card p))
    _ = ∑ I : Finset (Fin n), ∑ V : Finset (Fin n), ((emparejamientosMenor G I V).card : K)*w I.card := by
      rw [Fintype.sum_sigma]
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_sigma,Fintype.card_coe,Nat.cast_sum,sum_mul]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hcard]
      apply sum_congr rfl
      intro k _
      simp only [numeroEmparejamientos,Nat.cast_sum,sum_mul]
      apply sum_congr rfl
      intro I hi
      rw [(mem_filter.mp hi).2]


theorem funcion_grafo_cuadrado {K : Type*} [CommRing K] {n : ℕ} (G : Soporte n) (x : K) :
    (grafoSoporte G).funcion univ x = evaluaMu G (x^2) := by
  classical
  let w (k : ℕ) := (-1:K)^k*(x^2)^(n-k)
  calc
    _ = ∑ M ∈ (grafoSoporte G).emparejamientos univ, w M.card := by
      apply sum_congr rfl
      intro M hM
      have h := (grafoSoporte G).dos_card_le hM
      simp only [card_univ,Fintype.card_sum,Fintype.card_fin] at h
      simp only [GrafoAristas.peso,card_univ,Fintype.card_sum,Fintype.card_fin,w,← pow_mul]
      rw [show n+n-2*M.card=2*(n-M.card) by omega]
    _ = _ := by
      rw [suma_card_emparejamientos,evaluaMu]
      apply sum_congr rfl
      intro k _
      dsimp [w]
      ring

private theorem arista_grafica {n : ℕ} (G : Soporte n) (p : Finset (VerticeSoporte n)) (hp : p ∈ (grafoSoporte G).aristas) :
    ∃ i s, p=aristaSoporte i s := by
  obtain ⟨⟨i,s⟩,_,rfl⟩ := mem_image.mp hp
  exact ⟨i,s,rfl⟩

theorem vecinos_columna {n : ℕ} (G : Soporte n) (i : Fin n) :
    (grafoSoporte G).vecinos (.inl i)=(G i).image Sum.inr := by
  ext v
  cases v with
  | inr s => simpa [GrafoAristas.vecinos_iff] using arista_en_grafo G i s
  | inl j =>
    simp only [GrafoAristas.vecinos_iff,mem_image,Sum.inr_ne_inl,and_false,exists_false,iff_false]
    rintro ⟨_,hp⟩
    obtain ⟨k,s,hh⟩ := arista_grafica G _ hp
    have hf : Sum.inr s ∈ ({Sum.inl i,Sum.inl j}:Finset (VerticeSoporte n)) := by rw [hh]; simp [aristaSoporte]
    simp at hf

theorem vecinos_simbolo {n : ℕ} (G : Soporte n) (s : Fin n) :
    (grafoSoporte G).vecinos (.inr s)=(univ.filter fun i => s ∈ G i).image Sum.inl := by
  ext v
  cases v with
  | inl i =>
    rw [GrafoAristas.vecinos_iff,pair_comm]
    simpa using arista_en_grafo G i s
  | inr t =>
    simp only [GrafoAristas.vecinos_iff,mem_image,Sum.inl_ne_inr,and_false,exists_false,iff_false]
    rintro ⟨_,hp⟩
    obtain ⟨k,q,hh⟩ := arista_grafica G _ hp
    have hf : Sum.inl k ∈ ({Sum.inr s,Sum.inr t}:Finset (VerticeSoporte n)) := by rw [hh]; simp [aristaSoporte]
    simp at hf

theorem grados_grafo_soporte {a n : ℕ} {G : Soporte n} (hG : G ∈ soportesRegulares a n)
    (v : VerticeSoporte n) : ((grafoSoporte G).vecinos v).card=a := by
  obtain ⟨hcol,hsim⟩ := (mem_filter.mp hG).2
  cases v with
  | inl i => rw [vecinos_columna,card_image_of_injective _ Sum.inr_injective,hcol]
  | inr s => rw [vecinos_simbolo,card_image_of_injective _ Sum.inl_injective,hsim]

theorem numeroEmparejamientos_cero {n : ℕ} (G : Soporte n) : numeroEmparejamientos G 0=1 := by
  classical
  have h (V : Finset (Fin n)) : (emparejamientosMenor G ∅ V).card = if V=∅ then 1 else 0 := by
    by_cases hv : V=∅
    · subst V
      simp [emparejamientosMenor]
    · rw [if_neg hv,card_eq_zero,eq_empty_iff_forall_notMem]
      intro e _
      have he := Fintype.card_congr e
      exact hv (by simpa using he.symm)
  have h0 : (univ.filter fun I : Finset (Fin n) => I.card=0) = {∅} := by ext I; simp
  simp only [numeroEmparejamientos,h0,sum_singleton,h]
  simp


end Erdos725.Articulo2
