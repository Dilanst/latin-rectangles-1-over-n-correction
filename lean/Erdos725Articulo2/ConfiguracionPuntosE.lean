import Erdos725Articulo2.Prescripciones
import Erdos725Articulo2.Cuadrado

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

abbrev PuntoConfigE (n a : ℕ) := Fin n × Fin a
abbrev BiyConfigE (n a : ℕ) := Equiv.Perm (PuntoConfigE n a)

noncomputable def configuracionesSimplesE (a n : ℕ) : Finset (BiyConfigE n a) := by
  classical
  exact univ.filter emparejamientoSimple

/-- Única información externa de O'Neil utilizada al pasar a la ley uniforme sobre soportes. -/
def HipONeilSimpleE : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ δ : ℝ, 0<δ ∧ ∃ N : ℕ, ∀ n ≥ N, δ ≤ proporcion (configuracionesSimplesE a n) univ

def soporteConfigE {a n : ℕ} (π : BiyConfigE n a) : Soporte n :=
  fun j => univ.image (fun x : Fin a => (π (j,x)).1)

private theorem inyectivo_atras {a n : ℕ} (π : BiyConfigE n a) (hπ : emparejamientoSimple π) (s : Fin n) :
    Function.Injective (fun y : Fin a => (π.symm (s,y)).1) := by
  intro x y he
  dsimp only at he
  let j := (π.symm (s,x)).1
  let u := (π.symm (s,x)).2
  let v := (π.symm (s,y)).2
  have hx : π (j,u)=(s,x) := π.apply_symm_apply _
  have hy : π (j,v)=(s,y) := by dsimp only [j,v]; rw [he]; exact π.apply_symm_apply _
  have huv : u=v := hπ j (by dsimp only; rw [hx,hy])
  rw [huv] at hx
  exact congrArg Prod.snd (hx.symm.trans hy)

theorem columnas_soporteConfigE {a n : ℕ} (π : BiyConfigE n a) (s : Fin n) :
    (univ.filter fun j => s∈soporteConfigE π j)=univ.image (fun y : Fin a => (π.symm (s,y)).1) := by
  ext j
  simp only [soporteConfigE,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨x,hx⟩
    let y := (π (j,x)).2
    have he : π (j,x)=(s,y) := Prod.ext hx rfl
    exact ⟨y,by rw [←he,π.symm_apply_apply]⟩
  · rintro ⟨y,hy⟩
    let x := (π.symm (s,y)).2
    have he : π.symm (s,y)=(j,x) := Prod.ext hy rfl
    exact ⟨x,by rw [←he,π.apply_symm_apply]⟩

theorem soporte_regular_configE {a n : ℕ} (π : BiyConfigE n a) (hπ : emparejamientoSimple π) :
    soporteConfigE π∈soportesRegulares a n := by
  apply mem_filter.mpr; refine ⟨mem_univ _,?_,?_⟩
  · intro j; simp only [soporteConfigE,card_image_of_injective _ (hπ j),card_univ,Fintype.card_fin]
  · intro s; rw [columnas_soporteConfigE]; simp only [card_image_of_injective _ (inyectivo_atras π hπ s),card_univ,Fintype.card_fin]

end Erdos725.Articulo2
