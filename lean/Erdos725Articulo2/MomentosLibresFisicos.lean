import Erdos725Articulo2.ContraccionEtiquetasLibres
import Erdos725Articulo2.ColisionesTresLazos

open Finset Matrix Erdos725.Articulo1.Diagramas

namespace Erdos725.Articulo2

private noncomputable def covarianzaPosiciones {ι : Type*} (W : ι→ι→ℝ) (D : ℝ) (f : Fin 4→ι) :
    Matrix (Fin 4) (Fin 4) ℝ := fun i j => if i=j then D else W (f i) (f j)

private theorem auxiliar_posiciones {ι : Type*} (W : ι→ι→ℝ) (D : ℝ) (hs : ∀ a b, W a b=W b a)
    (f : Fin 4→ι) :
    let V := covarianzaPosiciones W D f
    wick V 5 (patasCuatroLineas 0 1 2 3 4 3 3 0)=momentoLibre433 W D (f 0) (f 1) (f 2) ∧
    wick V 6 (patasCuatroLineas 0 1 2 3 3 3 3 3)=momentoLibre3333 W D (f 0) (f 1) (f 2) (f 3) := by
  let V := covarianzaPosiciones W D f
  have hsym : Vᵀ=V := by
    ext i j
    by_cases he : i=j
    · subst j; rfl
    · simpa [V,covarianzaPosiciones,he,Ne.symm he] using hs (f j) (f i)
  obtain ⟨h3,h4⟩ := wick_cuatro_lineas V hsym 0 1 2 3
  change wick V 5 _=_ ∧ wick V 6 _=_
  rw [h3,h4]
  constructor
  · simp (disch := decide) only [V,covarianzaPosiciones,polWick4330,momentoLibre433,if_pos,if_neg]
    ring
  · simp (disch := decide) only [V,covarianzaPosiciones,polWick3333,momentoLibre3333,if_pos,if_neg]
    ring

theorem cotas_momentos_libres {ι : Type*} {W : ι→ι→ℝ} {D M : ℝ} (hM : 0≤M)
    (hD : |D|≤M) (hW : ∀ a b, |W a b|≤M) (hs : ∀ a b, W a b=W b a) :
    (∀ a b c, |momentoLibre433 W D a b c|≤945*M^5) ∧
    (∀ a b c d, |momentoLibre3333 W D a b c d|≤10395*M^6) := by
  have hc (f : Fin 4→ι) (i j) : |covarianzaPosiciones W D f i j|≤M := by
    dsimp only [covarianzaPosiciones]
    split_ifs
    · exact hD
    · exact hW _ _
  constructor
  · intro a b c
    let f : Fin 4→ι := ![a,b,c,c]
    have hw := (auxiliar_posiciones W D hs f).1
    have h := cota_wick_fisica _ hM (hc f) 5 (patasCuatroLineas 0 1 2 3 4 3 3 0) (by decide)
    rw [hw] at h
    exact h
  · intro a b c d
    let f : Fin 4→ι := ![a,b,c,d]
    have hw := (auxiliar_posiciones W D hs f).2
    have h := cota_wick_fisica _ hM (hc f) 6 (patasCuatroLineas 0 1 2 3 3 3 3 3) (by decide)
    rw [hw] at h
    exact h

theorem momento_inyectivo_433 {ι : Type*} (V W : ι→ι→ℝ) (D : ℝ)
    (hd : ∀ i, V i i=D) (hf : ∀ i j, i≠j → V i j=W i j) (f : Fin 3↪ι) :
    polWick4330 V (f 0) (f 1) (f 2) (f 2)=momentoLibre433 W D (f 0) (f 1) (f 2) := by
  unfold polWick4330 momentoLibre433
  rw [hd,hf (f 0) (f 1) (f.injective.ne (by decide)),
    hf (f 0) (f 2) (f.injective.ne (by decide)),
    hf (f 1) (f 2) (f.injective.ne (by decide))]
  simp_rw [hd]
  ring

theorem momento_inyectivo_3333 {ι : Type*} (V W : ι→ι→ℝ) (D : ℝ)
    (hd : ∀ i, V i i=D) (hf : ∀ i j, i≠j → V i j=W i j) (f : Fin 4↪ι) :
    polWick3333 V (f 0) (f 1) (f 2) (f 3)=momentoLibre3333 W D (f 0) (f 1) (f 2) (f 3) := by
  unfold polWick3333 momentoLibre3333
  rw [hd,hf (f 0) (f 1) (f.injective.ne (by decide)),
    hf (f 0) (f 2) (f.injective.ne (by decide)),
    hf (f 0) (f 3) (f.injective.ne (by decide)),
    hf (f 1) (f 2) (f.injective.ne (by decide)),
    hf (f 1) (f 3) (f.injective.ne (by decide)),
    hf (f 2) (f 3) (f.injective.ne (by decide))]
  simp_rw [hd]
  ring

end Erdos725.Articulo2

