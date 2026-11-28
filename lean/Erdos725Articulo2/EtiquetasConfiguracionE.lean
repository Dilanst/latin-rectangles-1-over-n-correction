import Erdos725Articulo2.ChoqueDePuntosE

open Finset

namespace Erdos725.Articulo2

variable {a n : ℕ}

abbrev etiquetaPuntoE (n a : ℕ) : PuntoConfigE n a ≃ Fin (n*a) := finProdFinEquiv

def grupoPuntoE (n a : ℕ) (i : Fin (n*a)) : Fin n := ((etiquetaPuntoE n a).symm i).1

def etiquetaConfigE (n a : ℕ) : BiyConfigE n a ≃ Equiv.Perm (Fin (n*a)) := (etiquetaPuntoE n a).permCongr

theorem etiquetaConfig_aplicaE (π : BiyConfigE n a) (p : PuntoConfigE n a) :
    etiquetaConfigE n a π (etiquetaPuntoE n a p)=etiquetaPuntoE n a (π p) := by simp [etiquetaConfigE,Equiv.permCongr_apply]

theorem grupo_etiquetaE (p : PuntoConfigE n a) : grupoPuntoE n a (etiquetaPuntoE n a p)=p.1 := by simp [grupoPuntoE]

theorem card_grupo_puntoE (s : Fin n) :
    (univ.filter (fun x => grupoPuntoE n a x=s)).card=a := by
  let e := etiquetaPuntoE n a
  have he : (univ.filter (fun x => grupoPuntoE n a x=s))=univ.image (fun y : Fin a => e (s,y)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hx; refine ⟨(e.symm x).2,?_⟩
      calc
        e (s,(e.symm x).2) = e (e.symm x) := congrArg e (Prod.ext hx.symm rfl)
        _ = x := e.apply_symm_apply _
    · rintro ⟨y,rfl⟩; exact grupo_etiquetaE _
  rw [he,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (e.injective h)),card_univ,Fintype.card_fin]

theorem simple_bajo_etiquetaE (π : BiyConfigE n a) :
    simpleParticionE (grupoPuntoE n a) (etiquetaConfigE n a π) ↔ emparejamientoSimple π := by
  let e := etiquetaPuntoE n a
  constructor
  · intro h i r s he
    by_contra hrs
    exact h (e (i,r)) (e (i,s)) (fun eq => hrs (congrArg Prod.snd (e.injective eq))) (by simp [e,grupo_etiquetaE])
      (by simpa only [e,etiquetaConfig_aplicaE,grupo_etiquetaE] using he)
  · intro h x y hxy hgrp he
    obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨j,s⟩,rfl⟩ := e.surjective y
    change grupoPuntoE n a (e (i,r))=grupoPuntoE n a (e (j,s)) at hgrp
    simp only [e,grupo_etiquetaE] at hgrp
    subst j
    simp only [e,etiquetaConfig_aplicaE,grupo_etiquetaE] at he
    exact hxy (congrArg (fun u => e (i,u)) (h i he))

theorem proporcion_equivE {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (e : X≃Y)
    (P M : Finset X) (Q T : Finset Y) (hP : ∀ x, x∈P ↔ e x∈Q) (hM : ∀ x, x∈M ↔ e x∈T) :
    proporcion P M=proporcion Q T := by
  have hcard (A : Finset X) (B : Finset Y) (h : ∀ x, x∈A ↔ e x∈B) : A.card=B.card :=
    card_bij (fun x _ => e x) (fun x hx => (h x).mp hx) (fun _ _ _ _ he => e.injective he)
      (fun y hy => ⟨e.symm y,(h _).mpr (by simpa using hy),e.apply_symm_apply y⟩)
  unfold proporcion
  rw [hcard M T hM,hcard (P∩M) (Q∩T) (by intro x; simp only [mem_inter,hP,hM])]

end Erdos725.Articulo2
