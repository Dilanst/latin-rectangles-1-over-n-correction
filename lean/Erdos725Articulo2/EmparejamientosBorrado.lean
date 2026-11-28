import Erdos725Articulo2.RaicesBorradoSoporte

open Finset
namespace Erdos725.Articulo2

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Aristas como pares no orientados de vértices. -/
structure GrafoAristas (V : Type*) where
  aristas : Finset (Finset V)
  dos : ∀ p ∈ aristas, p.card=2

namespace GrafoAristas

def vecinos (G : GrafoAristas V) (v : V) : Finset V :=
  univ.filter fun w => w≠v ∧ {v,w} ∈ G.aristas

theorem vecinos_iff (G : GrafoAristas V) (v w : V) :
    w ∈ G.vecinos v ↔ w ≠ v ∧ {v,w} ∈ G.aristas := by simp [vecinos]

theorem simetria (G : GrafoAristas V) {v w : V} (h : w ∈ G.vecinos v) : v ∈ G.vecinos w := by
  obtain ⟨hne,he⟩ := (G.vecinos_iff _ _).mp h
  exact (G.vecinos_iff _ _).mpr ⟨hne.symm,by simpa only [pair_comm] using he⟩

def emparejamientos (G : GrafoAristas V) (S : Finset V) : Finset (Finset (Finset V)) :=
  G.aristas.powerset.filter fun M => (∀ p ∈ M, p ⊆ S) ∧
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint p q

theorem emparejamientos_iff (G : GrafoAristas V) (S : Finset V) (M : Finset (Finset V)) :
    M ∈ G.emparejamientos S ↔ M ⊆ G.aristas ∧ (∀ p ∈ M, p ⊆ S) ∧
      ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint p q := by simp [emparejamientos]

theorem dos_card_le (G : GrafoAristas V) {S M} (hM : M ∈ G.emparejamientos S) :
    2*M.card ≤ S.card := by
  obtain ⟨hE,hS,hdis⟩ := (G.emparejamientos_iff _ _).mp hM
  have h := card_biUnion (s:=M) (t:=id) (fun p hp q hq h => hdis p hp q hq h)
  have he := sum_congr (s₁:=M) rfl (fun p hp => G.dos p (hE hp))
  simp only [sum_const,nsmul_eq_mul] at he
  change (M.biUnion id).card=∑ p ∈ M,p.card at h
  change (∑ p ∈ M,p.card)=M.card*2 at he
  rw [mul_comm,← he,← h]
  apply card_le_card
  intro i hi
  obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
  exact hS p hp hi

variable (G : GrafoAristas V)

def peso {K : Type*} [CommRing K] (x : K) (S : Finset V) (M : Finset (Finset V)) : K :=
  (-1)^M.card * x^(S.card-2*M.card)

def funcion {K : Type*} [CommRing K] (S : Finset V) (x : K) : K :=
  ∑ M ∈ G.emparejamientos S, peso x S M

private theorem emp_vacio : G.emparejamientos ∅ = {∅} := by
  ext M
  rw [G.emparejamientos_iff,mem_singleton]
  constructor
  · rintro ⟨hE,hS,_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have h := G.dos e (hE he)
    have h0 := subset_empty.mp (hS e he)
    simp [h0] at h
  · rintro rfl
    simp

theorem funcion_vacia {K : Type*} [CommRing K] (x : K) : G.funcion ∅ x=1 := by
  simp [funcion,G.emp_vacio,peso]

variable {G}
theorem emp_libres (S : Finset V) (v : V) :
    (G.emparejamientos S).filter (fun M => ∀ e ∈ M, v ∉ e) = G.emparejamientos (S.erase v) := by
  ext M
  simp only [mem_filter,G.emparejamientos_iff]
  constructor
  · rintro ⟨⟨hE,hS,hD⟩,hv⟩
    exact ⟨hE,fun e he i hi => mem_erase.mpr ⟨fun h => hv e he (h ▸ hi),hS e he hi⟩,hD⟩
  · rintro ⟨hE,hS,hD⟩
    exact ⟨⟨hE,fun e he => (hS e he).trans (erase_subset _ _),hD⟩,
      fun e he hv => notMem_erase v S (hS e he hv)⟩

private theorem nuevo_par {S : Finset V} {v w : V} {M : Finset (Finset V)}
    (hM : M ∈ G.emparejamientos ((S.erase v).erase w)) :
    {v,w} ∉ M := by
  intro hp
  have hv := ((G.emparejamientos_iff _ _).mp hM).2.1 {v,w} hp (mem_insert_self _ _)
  exact notMem_erase v S (mem_of_mem_erase hv)

private theorem emp_con_par {S : Finset V} {v w : V} (hv : v ∈ S)
    (hw : w ∈ G.vecinos v ∩ S.erase v) :
    (G.emparejamientos S).filter (fun M => {v,w} ∈ M) =
      (G.emparejamientos ((S.erase v).erase w)).image (insert {v,w}) := by
  have hE := ((G.vecinos_iff _ _).mp (mem_inter.mp hw).1).2
  have hwS := mem_of_mem_erase (mem_inter.mp hw).2
  ext M
  simp only [mem_filter,mem_image]
  constructor
  · rintro ⟨hM,hp⟩
    obtain ⟨hA,hS,hD⟩ := (G.emparejamientos_iff _ _).mp hM
    refine ⟨M.erase {v,w},(G.emparejamientos_iff _ _).mpr ⟨(erase_subset _ _).trans hA,?_,?_⟩,insert_erase hp⟩
    · intro e he i hi
      obtain ⟨hne,he⟩ := mem_erase.mp he
      have hd := Finset.disjoint_left.mp (hD e he {v,w} hp hne) hi
      exact mem_erase.mpr ⟨fun h => hd (by simp [h]),mem_erase.mpr ⟨fun h => hd (by simp [h]),hS e he hi⟩⟩
    · exact fun e he f hf => hD e (mem_of_mem_erase he) f (mem_of_mem_erase hf)
  · rintro ⟨M,hM,rfl⟩
    obtain ⟨hA,hS,hD⟩ := (G.emparejamientos_iff _ _).mp hM
    refine ⟨(G.emparejamientos_iff _ _).mpr ⟨insert_subset hE hA,?_,?_⟩,mem_insert_self _ _⟩
    · intro e he
      rcases mem_insert.mp he with rfl|he
      · exact insert_subset hv (singleton_subset_iff.mpr hwS)
      · exact (hS e he).trans ((erase_subset _ _).trans (erase_subset _ _))
    · have hd (e : Finset V) (he : e ∈ M) : Disjoint {v,w} e := by
        apply Finset.disjoint_left.mpr
        intro i hif hie
        obtain ⟨hiw,hiv,_⟩ := (show i≠w ∧ i≠v ∧ i ∈ S by simpa using hS e he hie)
        simp [hiw,hiv] at hif
      intro e he f hf hef
      rcases mem_insert.mp he with rfl|he <;> rcases mem_insert.mp hf with rfl|hf
      · exact (hef rfl).elim
      · exact hd f hf
      · exact (hd e he).symm
      · exact hD e he f hf hef

private theorem vecino_unico {S : Finset V} {v : V} {M : Finset (Finset V)}
    (hM : M ∈ G.emparejamientos S) (hn : ¬ ∀ e ∈ M, v ∉ e) :
    ∃ w ∈ G.vecinos v ∩ S.erase v, {v,w} ∈ M ∧ ∀ u, {v,u} ∈ M → u=w := by
  obtain ⟨hA,hS,hD⟩ := (G.emparejamientos_iff _ _).mp hM
  push_neg at hn
  obtain ⟨e,he,hv⟩ := hn
  obtain ⟨x,y,hxy,heq⟩ := card_eq_two.mp (G.dos e (hA he))
  obtain ⟨w,hw,rfl⟩ : ∃ w, w≠v ∧ e={v,w} := by
    rw [heq] at hv ⊢
    rcases mem_insert.mp hv with rfl|hh
    · exact ⟨y,hxy.symm,rfl⟩
    · obtain rfl := mem_singleton.mp hh
      exact ⟨x,hxy,pair_comm _ _⟩
  refine ⟨w,mem_inter.mpr ⟨(G.vecinos_iff _ _).mpr ⟨hw,hA he⟩,
    mem_erase.mpr ⟨hw,hS _ he (by simp)⟩⟩,he,?_⟩
  intro u hu
  have heq : ({v,u}:Finset V)={v,w} := by
    by_contra hn
    exact Finset.disjoint_left.mp (hD _ hu _ he hn) (mem_insert_self _ _) (mem_insert_self _ _)
  have huw : w ∈ ({v,u}:Finset V) := by rw [heq]; simp
  simpa [hw,eq_comm] using huw

theorem funcion_borrado {K : Type*} [CommRing K] {S : Finset V} {v : V} (G : GrafoAristas V)
    (hv : v ∈ S) (x : K) : G.funcion S x =
      x * G.funcion (S.erase v) x - ∑ w ∈ G.vecinos v ∩ S.erase v, G.funcion ((S.erase v).erase w) x := by
  classical
  let T := G.vecinos v ∩ S.erase v
  have hpart (M : Finset (Finset V)) (hM : M ∈ G.emparejamientos S) :
      peso x S M = (if ∀ e ∈ M, v ∉ e then peso x S M else 0) +
        ∑ w ∈ T, if {v,w} ∈ M then peso x S M else 0 := by
    by_cases h : ∀ e ∈ M, v ∉ e
    · have hnp (w : V) : {v,w} ∉ M := fun hh => h _ hh (mem_insert_self _ _)
      rw [if_pos h]
      simp only [if_neg (hnp _),sum_const_zero,add_zero]
    · obtain ⟨w,hw,hp,hu⟩ := vecino_unico hM h
      rw [if_neg h,zero_add,sum_eq_single w,if_pos hp]
      · intro u _ huw
        exact if_neg (fun hpu => huw (hu u hpu))
      · intro hn
        exact (hn hw).elim
  have hlib : (∑ M ∈ (G.emparejamientos S).filter (fun M => ∀ e ∈ M, v ∉ e), peso x S M) =
      x*G.funcion (S.erase v) x := by
    rw [emp_libres,funcion,mul_sum]
    apply sum_congr rfl
    intro M hM
    have hsp := Finset.card_pos.mpr ⟨v,hv⟩
    have hs := card_erase_of_mem hv
    have hm := G.dos_card_le hM
    have he : S.card-2*M.card = ((S.erase v).card-2*M.card)+1 := by omega
    simp only [peso,he,pow_succ]
    ring
  have hsum (w : V) (hw : w ∈ T) :
      (∑ M ∈ (G.emparejamientos S).filter (fun M => {v,w} ∈ M), peso x S M) =
      -G.funcion ((S.erase v).erase w) x := by
    rw [emp_con_par hv hw,sum_image,funcion,← sum_neg_distrib]
    · apply sum_congr rfl
      intro M hM
      have hs := card_erase_of_mem hv
      have ht := card_erase_of_mem (mem_inter.mp hw).2
      have hm := G.dos_card_le hM
      have hc := card_insert_of_notMem (nuevo_par hM)
      have he : S.card-2*(M.card+1) = ((S.erase v).erase w).card-2*M.card := by omega
      simp only [peso,hc,he,pow_succ,mul_neg_one,neg_mul]
    · intro M hM N hN h
      simpa only [erase_insert (nuevo_par hM),erase_insert (nuevo_par hN)] using
        congrArg (fun L : Finset (Finset V) => L.erase {v,w}) h
  calc
    _ = ∑ M ∈ G.emparejamientos S, ((if ∀ e ∈ M, v ∉ e then peso x S M else 0) +
        ∑ w ∈ T, if {v,w} ∈ M then peso x S M else 0) := sum_congr rfl hpart
    _ = (∑ M ∈ (G.emparejamientos S).filter (fun M => ∀ e ∈ M, v ∉ e), peso x S M) +
        ∑ w ∈ T, ∑ M ∈ (G.emparejamientos S).filter (fun M => {v,w} ∈ M), peso x S M := by
      rw [sum_add_distrib,sum_comm (s:=G.emparejamientos S) (t:=T)]
      simp only [sum_filter]
    _ = _ := by rw [hlib,sum_congr rfl hsum,sum_neg_distrib,sub_eq_add_neg]

theorem suma_borrado {K : Type*} [AddCommMonoid K] {S : Finset V} {v : V} (G : GrafoAristas V)
    (hv : v ∈ S) (f : Finset (Finset V) → K) : (∑ M ∈ G.emparejamientos S, f M) =
      (∑ M ∈ G.emparejamientos (S.erase v), f M) + ∑ w ∈ G.vecinos v ∩ S.erase v,
        ∑ M ∈ G.emparejamientos ((S.erase v).erase w), f (insert {v,w} M) := by
  classical
  let T := G.vecinos v ∩ S.erase v
  have hpart (M : Finset (Finset V)) (hM : M ∈ G.emparejamientos S) :
      f M = (if ∀ e ∈ M, v ∉ e then f M else 0) +
        ∑ w ∈ T, if {v,w} ∈ M then f M else 0 := by
    by_cases h : ∀ e ∈ M, v ∉ e
    · have hnp (w : V) : {v,w} ∉ M := fun hh => h _ hh (mem_insert_self _ _)
      rw [if_pos h]
      simp only [if_neg (hnp _),sum_const_zero,add_zero]
    · obtain ⟨w,hw,hp,hu⟩ := vecino_unico hM h
      rw [if_neg h,zero_add,sum_eq_single w,if_pos hp]
      · intro u _ huw
        exact if_neg (fun hpu => huw (hu u hpu))
      · intro hn
        exact (hn hw).elim
  calc
    _ = ∑ M ∈ G.emparejamientos S, ((if ∀ e ∈ M, v ∉ e then f M else 0) +
        ∑ w ∈ T, if {v,w} ∈ M then f M else 0) := sum_congr rfl hpart
    _ = (∑ M ∈ (G.emparejamientos S).filter (fun M => ∀ e ∈ M, v ∉ e), f M) +
        ∑ w ∈ T, ∑ M ∈ (G.emparejamientos S).filter (fun M => {v,w} ∈ M), f M := by
      rw [sum_add_distrib,sum_comm (s:=G.emparejamientos S) (t:=T)]
      simp only [sum_filter]
    _ = _ := by
      rw [emp_libres]
      congr 1
      apply sum_congr rfl
      intro w hw
      rw [emp_con_par hv hw,sum_image]
      intro M hM N hN he
      simpa only [erase_insert (nuevo_par hM),erase_insert (nuevo_par hN)] using
        congrArg (fun L : Finset (Finset V) => L.erase {v,w}) he

/-- Serie de emparejamientos, con el signo de cada emparejamiento incorporado. -/
def reverso {K : Type*} [CommRing K] (G : GrafoAristas V) (S : Finset V) (y : K) : K :=
  ∑ M ∈ G.emparejamientos S, (-y)^M.card

theorem reverso_borrado {K : Type*} [CommRing K] {S : Finset V} {v : V} (G : GrafoAristas V)
    (hv : v ∈ S) (y : K) : G.reverso S y = G.reverso (S.erase v) y -
      y * ∑ w ∈ G.vecinos v ∩ S.erase v, G.reverso ((S.erase v).erase w) y := by
  unfold reverso
  rw [G.suma_borrado hv,sub_eq_add_neg,← neg_mul,mul_sum]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [mul_sum]
  apply sum_congr rfl
  intro M hM
  rw [card_insert_of_notMem (nuevo_par hM),pow_succ,mul_comm]

def sistema (G : GrafoAristas V) (K : Type*) [CommRing K] : SistemaBorrado V K where
  vecinos := G.vecinos
  simetria := G.simetria
  P := G.funcion
  vacio := G.funcion_vacia
  borrado := G.funcion_borrado

end GrafoAristas
end Erdos725.Articulo2
