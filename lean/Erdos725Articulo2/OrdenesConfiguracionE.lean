import Erdos725Articulo2.ConfiguracionPuntosE

open Finset

namespace Erdos725.Articulo2

variable {a n : ℕ}

abbrev ColumnasDeSimboloE (G : Soporte n) (s : Fin n) := ↥(univ.filter (fun i => s∈G i))
abbrev OrdenFuenteE (a : ℕ) (G : Soporte n) := ∀ i, Fin a ≃ ↥(G i)
abbrev OrdenDestinoE (a : ℕ) (G : Soporte n) := ∀ s, Fin a ≃ ColumnasDeSimboloE G s
abbrev IncidenciaSoporteE (G : Soporte n) := {p : Fin n×Fin n // p.2∈G p.1}

def enumFuenteE {G : Soporte n} (u : OrdenFuenteE a G) : PuntoConfigE n a ≃ IncidenciaSoporteE G where
  toFun p := ⟨(p.1,(u p.1 p.2).val),(u p.1 p.2).property⟩
  invFun q := (q.val.1,(u q.val.1).symm ⟨q.val.2,q.property⟩)
  left_inv p := by obtain ⟨i,x⟩ := p; simp
  right_inv p := by obtain ⟨⟨i,s⟩,hs⟩ := p; apply Subtype.ext; simp

def enumDestinoE {G : Soporte n} (v : OrdenDestinoE a G) : PuntoConfigE n a ≃ IncidenciaSoporteE G where
  toFun p := ⟨((v p.1 p.2).val,p.1),(mem_filter.mp (v p.1 p.2).property).2⟩
  invFun q := (q.val.2,(v q.val.2).symm ⟨q.val.1,mem_filter.mpr ⟨mem_univ _,q.property⟩⟩)
  left_inv p := by obtain ⟨s,y⟩ := p; simp
  right_inv p := by obtain ⟨⟨i,s⟩,hs⟩ := p; apply Subtype.ext; simp

def configuracionDeOrdenesE {G : Soporte n} (u : OrdenFuenteE a G) (v : OrdenDestinoE a G) : BiyConfigE n a :=
  (enumFuenteE u).trans (enumDestinoE v).symm

theorem soporte_de_ordenesE {G : Soporte n} (u : OrdenFuenteE a G) (v : OrdenDestinoE a G) :
    soporteConfigE (configuracionDeOrdenesE u v)=G := by
  funext i; ext s
  change s∈univ.image (fun x : Fin a => (u i x).val) ↔ _
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨x,rfl⟩; exact (u i x).property
  · intro hs; obtain ⟨x,he⟩ := (u i).surjective ⟨s,hs⟩
    exact ⟨x,congrArg Subtype.val he⟩

theorem simple_de_ordenesE {G : Soporte n} (u : OrdenFuenteE a G) (v : OrdenDestinoE a G) :
    emparejamientoSimple (configuracionDeOrdenesE u v) := fun i _ _ he => (u i).injective (Subtype.ext he)

abbrev FibraConfigE (a : ℕ) (G : Soporte n) := {π : BiyConfigE n a // emparejamientoSimple π ∧ soporteConfigE π=G}

private noncomputable def fuenteFis (G : Soporte n) (p : FibraConfigE a G) (i : Fin n) : Fin a ≃ ↥(G i) :=
  Equiv.ofBijective (fun x => ⟨(p.val (i,x)).1,by
    exact (congrArg (fun H : Soporte n => (p.val (i,x)).1∈H i) p.property.2).mp (mem_image_of_mem _ (mem_univ x))⟩)
    ⟨fun _ _ he => p.property.1 i (congrArg Subtype.val he),fun s => by
      have hs : s.val∈soporteConfigE p.val i := (congrArg (fun H : Soporte n => s.val∈H i) p.property.2).mpr s.property
      obtain ⟨x,_,hx⟩ := mem_image.mp hs
      exact ⟨x,Subtype.ext hx⟩⟩

private noncomputable def destinoFis (G : Soporte n) (p : FibraConfigE a G) (s : Fin n) : Fin a ≃ ColumnasDeSimboloE G s :=
  Equiv.ofBijective (fun y => ⟨(p.val.symm (s,y)).1,by
    apply (congrArg (fun H : Soporte n => (p.val.symm (s,y)).1∈univ.filter (fun i => s∈H i)) p.property.2).mp
    rw [columnas_soporteConfigE]; exact mem_image_of_mem _ (mem_univ y)⟩)
    ⟨fun x y he => by
      let j := (p.val.symm (s,x)).1
      let u := (p.val.symm (s,x)).2
      let v := (p.val.symm (s,y)).2
      have he' : (p.val.symm (s,x)).1=(p.val.symm (s,y)).1 := congrArg Subtype.val he
      have hx : p.val (j,u)=(s,x) := p.val.apply_symm_apply _
      have hy : p.val (j,v)=(s,y) := by dsimp only [j,v]; rw [he']; exact p.val.apply_symm_apply _
      have huv : u=v := p.property.1 j (by dsimp only; rw [hx,hy])
      rw [huv] at hx
      exact congrArg Prod.snd (hx.symm.trans hy),
     fun j => by
      have hj : j.val∈univ.filter (fun i => s∈soporteConfigE p.val i) := (congrArg (fun H : Soporte n => j.val∈univ.filter (fun i => s∈H i)) p.property.2).mpr j.property
      rw [columnas_soporteConfigE] at hj
      obtain ⟨x,_,hx⟩ := mem_image.mp hj
      exact ⟨x,Subtype.ext hx⟩⟩

/-- Etiquetar los puertos en los dos lados da exactamente todas las biyecciones simples
que inducen el soporte fijado. -/
noncomputable def fibra_config_equivE (G : Soporte n) :
    FibraConfigE a G ≃ OrdenFuenteE a G × OrdenDestinoE a G where
  toFun p := (fuenteFis G p,destinoFis G p)
  invFun q := ⟨configuracionDeOrdenesE q.1 q.2,simple_de_ordenesE q.1 q.2,soporte_de_ordenesE q.1 q.2⟩
  left_inv p := by
    apply Subtype.ext; apply Equiv.ext; intro z
    change (enumDestinoE (destinoFis G p)).symm (enumFuenteE (fuenteFis G p) z)=p.val z
    apply (enumDestinoE (destinoFis G p)).symm_apply_eq.mpr
    apply Subtype.ext; apply Prod.ext
    · change z.1=(p.val.symm (p.val z)).1
      rw [p.val.symm_apply_apply]
    · rfl
  right_inv q := by
    apply Prod.ext <;> funext i <;> apply Equiv.ext <;> intro x <;> apply Subtype.ext <;> rfl

end Erdos725.Articulo2
