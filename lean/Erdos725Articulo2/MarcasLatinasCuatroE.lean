import Erdos725Articulo2.PasoLeyLatinaE
import Erdos725Articulo2.Prescripciones
import Erdos725Articulo2.AlturaFija

open Finset Filter Topology Erdos725.Articulo1

namespace Erdos725.Articulo2

variable {a n : ℕ}

def columnasMarcadasE (P : Finset (Fin a×Fin n)) (i : Fin a) := univ.filter (fun x => (i,x)∈P)

theorem card_columnasMarcadasE (P : Finset (Fin a×Fin n)) (i : Fin a) :
    (columnasMarcadasE P i).card ≤ P.card := by
  apply card_le_card_of_injOn (fun x => (i,x))
  · intro x hx
    change x∈univ.filter (fun z => (i,z)∈P) at hx
    exact (mem_filter.mp hx).2
  · exact fun x _ y _ h => congrArg Prod.snd h

theorem columna_insertarE (P : Finset (Fin a×Fin n)) (r : Fin a) (u : Fin n) :
    columnasMarcadasE (insert (r,u) P)=agregarMarcaE (columnasMarcadasE P) r u := by
  funext i
  by_cases hi : i=r
  · subst i; ext x; simp [columnasMarcadasE,agregarMarcaE]
  · ext x; simp [columnasMarcadasE,agregarMarcaE,hi]

/-- Las cuatro prescripciones alteran la probabilidad física de no tener coincidencias en
a lo sumo 16a/(n-4), contando también las coincidencias que desaparecen. -/
theorem acoplamiento_cuatro_latinoE (P : Finset (Fin a×Fin n)) (ρ : Fin a→Equiv.Perm (Fin n))
    (hn : 4<n) (hcard : P.card ≤ 4) (hc : compatiblesFilasE (columnasMarcadasE P) ρ) :
    |leyLatinaMarcadaE (columnasMarcadasE P) ρ-leyLatinaMarcadaE (fun _ => ∅) ρ| ≤ (P.card:ℝ)*((a:ℝ)*(4/((n-4:ℕ):ℝ))) := by
  induction P using Finset.induction_on with
  | empty =>
    have he : columnasMarcadasE (∅ : Finset (Fin a×Fin n))=fun _ => ∅ := by funext i; simp [columnasMarcadasE]
    simp [he]
  | @insert p P hp ih =>
    obtain ⟨r,u⟩ := p
    have hs : (r,u)∉P := hp
    have hP : P.card ≤ 4 := (card_le_card (subset_insert _ _)).trans hcard
    have hmono (i : Fin a) : columnasMarcadasE P i ⊆ columnasMarcadasE (insert (r,u) P) i :=
      fun _ hx => mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem (mem_filter.mp hx).2⟩
    have hcP : compatiblesFilasE (columnasMarcadasE P) ρ := fun i j hij x hx hy => hc i j hij x (hmono i hx) (hmono j hy)
    have hIH := ih hP hcP
    have hu : u∉columnasMarcadasE P r := fun h => hs (mem_filter.mp h).2
    have hstep := paso_ley_latinaE (columnasMarcadasE P) ρ r hu hn
      (by intro i; rw [←columna_insertarE]; exact (card_columnasMarcadasE _ _).trans hcard) (columna_insertarE P r u ▸ hc)
    rw [←columna_insertarE,abs_sub_comm] at hstep
    exact (abs_sub_le _ (leyLatinaMarcadaE (columnasMarcadasE P) ρ) _).trans
      ((add_le_add hstep hIH).trans_eq (by rw [card_insert_of_notMem hp,Nat.cast_succ]; ring))

def muestraMarcadaE (P : Finset (Fin a×Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) :=
  univ.filter (fun R : Fin a→Equiv.Perm (Fin n) => ∀ i, ∀ x∈columnasMarcadasE P i, R i x=ρ i x)

def familia_equiv_muestraE (P : Finset (Fin a×Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) :
    FamiliaMarcadaE (columnasMarcadasE P) ρ ≃ ↥(muestraMarcadaE P ρ) where
  toFun R := ⟨fun i => (R i).val,mem_filter.mpr ⟨mem_univ _,fun i => (mem_filter.mp (R i).property).2⟩⟩
  invFun R := fun i => ⟨R.val i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp R.property).2 i⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem proporcion_latina_condicionadaE (P : Finset (Fin a×Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) :
    leyLatinaMarcadaE (columnasMarcadasE P) ρ = proporcion (Lat a n) (muestraMarcadaE P ρ) := by
  classical
  unfold leyLatinaMarcadaE
  rw [promedio_equivE (familia_equiv_muestraE P ρ)]
  let M := muestraMarcadaE P ρ
  have he (R : ↥M) : latinasMarcadasE ((familia_equiv_muestraE P ρ).symm R) ↔ R.val∈Lat a n := by
    simp only [Erdos725.Articulo1.Lat,mem_filter,mem_univ,true_and]; rfl
  change promedioFinE (fun R : ↥M => if latinasMarcadasE ((familia_equiv_muestraE P ρ).symm R) then 1 else 0)=_
  simp only [he,promedioFinE,Fintype.card_coe]
  unfold proporcion
  congr 1
  change (∑ x ∈ M.attach, (if x.val∈Lat a n then (1:ℝ) else 0)) = _
  rw [Finset.sum_attach M (fun R => if R∈Lat a n then (1:ℝ) else 0)]
  simp only [sum_boole,Nat.cast_inj]
  congr 1
  ext x
  simp [M,and_comm]

end Erdos725.Articulo2
