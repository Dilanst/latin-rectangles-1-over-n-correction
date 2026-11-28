import Erdos725Articulo2.EspacioPrescritoE

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

variable {a n : ℕ}

abbrev FamiliaMarcadaE (S : Fin a→Finset (Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) :=
  ∀ i, PermMarcadaE (S i) (ρ i)

def agregarMarcaE (S : Fin a→Finset (Fin n)) (r : Fin a) (u : Fin n) : Fin a→Finset (Fin n) :=
  Function.update S r (insert u (S r))

def compatiblesFilasE (S : Fin a→Finset (Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, i≠j → ∀ x, x∈S i → x∈S j → ρ i x≠ρ j x

def latinasMarcadasE {S : Fin a→Finset (Fin n)} {ρ : Fin a→Equiv.Perm (Fin n)} (R : FamiliaMarcadaE S ρ) : Prop :=
  EsLatino (fun i => (R i).val)

noncomputable def leyLatinaMarcadaE (S : Fin a→Finset (Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) : ℝ := by
  classical
  exact promedioFinE (fun R : FamiliaMarcadaE S ρ => if latinasMarcadasE R then 1 else 0)

private def adelante (S : Fin a→Finset (Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) (r : Fin a) {u : Fin n} (hu : u∉S r)
    (R : FamiliaMarcadaE S ρ) : FamiliaMarcadaE (agregarMarcaE S r u) ρ := fun i =>
  ⟨Function.update (fun j => (R j).val) r (imponerImagen u (ρ r u) (R r).val) i,by
    by_cases he : i=r
    · subst i; simpa only [agregarMarcaE,Function.update_self] using imponerImagen_mem_prescritas hu (R r).property
    · simpa only [agregarMarcaE,Function.update_of_ne he] using (R i).property⟩

private def atras (S : Fin a→Finset (Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) (r : Fin a) {u : Fin n} (hu : u∉S r)
    (T : FamiliaMarcadaE (agregarMarcaE S r u) ρ) (z : OrigenLibreE (S r)) : FamiliaMarcadaE S ρ := fun i =>
  ⟨Function.update (fun j => (T j).val) r ((Equiv.swap u z.val).trans (T r).val) i,by
    by_cases he : i=r
    · subst i; rw [Function.update_self]
      refine mem_filter.mpr ⟨mem_univ _,fun x hx => ?_⟩
      have ht := (mem_filter.mp (T r).property).2
      simp only [agregarMarcaE,Function.update_self] at ht
      by_cases hxu : x=u
      · subst x
        exact False.elim (hu hx)
      · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hxu (ne_of_mem_of_not_mem hx (mem_compl.mp z.property))]
        exact ht _ (mem_insert_of_mem hx)
    · simpa only [agregarMarcaE,Function.update_of_ne he] using (T i).property⟩

/-- Paso de prescripción para todas las filas simultáneamente. Cada familia final tiene
un antecedente por cada origen libre de la fila modificada. -/
def separarFamiliaE (S : Fin a→Finset (Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) (r : Fin a) {u : Fin n} (hu : u∉S r) :
    FamiliaMarcadaE S ρ ≃ FamiliaMarcadaE (agregarMarcaE S r u) ρ × OrigenLibreE (S r) where
  toFun R := (adelante S ρ r hu R,(separarPasoE (S r) (ρ r) hu (R r)).2)
  invFun p := atras S ρ r hu p.1 p.2
  left_inv R := by
    funext i; apply Subtype.ext
    by_cases he : i=r
    · subst i; ext x; simp [atras,adelante,separarPasoE,imponerImagen]
    · simp [atras,adelante,Function.update_of_ne he]
  right_inv p := by
    obtain ⟨T,z⟩ := p
    have he := (mem_filter.mp (T r).property).2
    have hT : (T r).val u=ρ r u := he u (by simp [agregarMarcaE])
    apply Prod.ext
    · funext i; apply Subtype.ext
      by_cases hi : i=r
      · subst i; ext x; simp [adelante,atras,imponerImagen,←hT]
      · simp [adelante,atras,Function.update_of_ne hi]
    · apply Subtype.ext; simp [separarPasoE,atras,←hT]

theorem deshacer_familiaE (S : Fin a→Finset (Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) (r : Fin a) {u : Fin n} (hu : u∉S r)
    (T : FamiliaMarcadaE (agregarMarcaE S r u) ρ) (z : OrigenLibreE (S r)) (i : Fin a) :
    (((separarFamiliaE S ρ r hu).symm (T,z)) i).val =
      Function.update (fun j => (T j).val) r ((Equiv.swap u z.val).trans (T r).val) i := rfl

theorem probabilidad_coincidenciaE (S : Fin a→Finset (Fin n)) (ρ : Fin a→Equiv.Perm (Fin n))
    {r b : Fin a} (hrb : r≠b) (x : Fin n) (hx : x∉S r) :
    promedioFinE (fun T : FamiliaMarcadaE S ρ => if (T r).val x=(T b).val x then (1:ℝ) else 0) ≤
      1/((n-(S r).card:ℕ):ℝ) := by
  let e := Equiv.piSplitAt r (fun i => PermMarcadaE (S i) (ρ i))
  rw [promedio_equivE e,promedio_equivE (Equiv.prodComm ..),promedio_prodE]
  let b' : {i : Fin a // i≠r} := ⟨b,hrb.symm⟩
  apply (promedio_monoE (g:=fun _ => 1/((n-(S r).card:ℕ):ℝ)) _).trans_eq (promedio_constE _)
  intro T
  have hp (π : PermMarcadaE (S r) (ρ r)) :
      (if (e.symm (π,T) r).val x=(e.symm (π,T) b).val x then (1:ℝ) else 0) =
      (if π.val x=(T b').val x then 1 else 0) := by
    simp [e,Equiv.piSplitAt,b',hrb.symm]
  simpa only [Equiv.prodComm_symm,Equiv.prodComm_apply,Prod.swap_prod_mk,hp] using
    probabilidad_imagen_marcadaE (S r) (ρ r) hx ((T b').val x)

end Erdos725.Articulo2
