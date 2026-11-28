import Erdos725Articulo2.SumasLineasLibres
import Erdos725Articulo2.CicloAlternado

open Finset Matrix

namespace Erdos725.Articulo2

noncomputable def cicloCuatroLineas {ι : Type*} [Fintype ι] (W : ι→ι→ℝ) : ℝ :=
  suma4Lineas (fun a b c d => (W a b)^2*(W a c)*(W b d)*(W c d)^2)

private noncomputable def productoHaces {ι : Type*} [Fintype ι] (W : ι→ι→ℝ) : ℝ :=
  suma4Lineas (fun a b c d => (W a b)^3*(W c d)^3)

theorem evaluar_haces_libres {ι : Type*} [Fintype ι] (W : ι→ι→ℝ) (D : ℝ)
    (hs : ∀ i j, W i j=W j i) :
    suma4Lineas (hacesSinHojas3333 W D)=108*(∑ a, ∑ b, W a b^3)^2+1944*cicloCuatroLineas W := by
  have h0 : (∑ f : Fin 4→ι, (W (f 0) (f 1))^3*(W (f 2) (f 3))^3)=productoHaces W := by
    have hh := permuta_suma_cuatro (fun a b c d => (W a b)^3*(W c d)^3) ![0,1,2,3] (by decide)
    apply (sum_congr rfl _).trans hh
    intro f _
    change (W (f 0) (f 1))^3*(W (f 2) (f 3))^3=(W (f 0) (f 1))^3*(W (f 2) (f 3))^3
    rfl
  have h1 : (∑ f : Fin 4→ι, (W (f 0) (f 1))^2*(W (f 0) (f 2))*(W (f 1) (f 3))*(W (f 2) (f 3))^2)=cicloCuatroLineas W := by
    have hh := permuta_suma_cuatro (fun a b c d => (W a b)^2*(W a c)*(W b d)*(W c d)^2) ![0,1,2,3] (by decide)
    apply (sum_congr rfl _).trans hh
    intro f _
    change (W (f 0) (f 1))^2*(W (f 0) (f 2))*(W (f 1) (f 3))*(W (f 2) (f 3))^2=(W (f 0) (f 1))^2*(W (f 0) (f 2))*(W (f 1) (f 3))*(W (f 2) (f 3))^2
    rfl
  have h2 : (∑ f : Fin 4→ι, (W (f 0) (f 1))^2*(W (f 0) (f 3))*(W (f 1) (f 2))*(W (f 2) (f 3))^2)=cicloCuatroLineas W := by
    have hh := permuta_suma_cuatro (fun a b c d => (W a b)^2*(W a c)*(W b d)*(W c d)^2) ![0,1,3,2] (by decide)
    apply (sum_congr rfl _).trans hh
    intro f _
    change (W (f 0) (f 1))^2*(W (f 0) (f 3))*(W (f 1) (f 2))*(W (f 2) (f 3))^2=(W (f 0) (f 1))^2*(W (f 0) (f 3))*(W (f 1) (f 2))*(W (f 3) (f 2))^2
    simp only [hs (f 3) (f 2),mul_assoc,mul_left_comm,mul_comm]
  have h3 : (∑ f : Fin 4→ι, (W (f 0) (f 1))*(W (f 0) (f 2))^2*(W (f 1) (f 3))^2*(W (f 2) (f 3)))=cicloCuatroLineas W := by
    have hh := permuta_suma_cuatro (fun a b c d => (W a b)^2*(W a c)*(W b d)*(W c d)^2) ![0,2,1,3] (by decide)
    apply (sum_congr rfl _).trans hh
    intro f _
    change (W (f 0) (f 1))*(W (f 0) (f 2))^2*(W (f 1) (f 3))^2*(W (f 2) (f 3))=(W (f 0) (f 2))^2*(W (f 0) (f 1))*(W (f 2) (f 3))*(W (f 1) (f 3))^2
    ring
  have h4 : (∑ f : Fin 4→ι, (W (f 0) (f 1))*(W (f 0) (f 3))^2*(W (f 1) (f 2))^2*(W (f 2) (f 3)))=cicloCuatroLineas W := by
    have hh := permuta_suma_cuatro (fun a b c d => (W a b)^2*(W a c)*(W b d)*(W c d)^2) ![0,3,1,2] (by decide)
    apply (sum_congr rfl _).trans hh
    intro f _
    change (W (f 0) (f 1))*(W (f 0) (f 3))^2*(W (f 1) (f 2))^2*(W (f 2) (f 3))=(W (f 0) (f 3))^2*(W (f 0) (f 1))*(W (f 3) (f 2))*(W (f 1) (f 2))^2
    rw [hs (f 3) (f 2)]
    ring
  have h5 : (∑ f : Fin 4→ι, (W (f 0) (f 2))^3*(W (f 1) (f 3))^3)=productoHaces W := by
    have hh := permuta_suma_cuatro (fun a b c d => (W a b)^3*(W c d)^3) ![0,2,1,3] (by decide)
    apply (sum_congr rfl _).trans hh
    intro f _
    change (W (f 0) (f 2))^3*(W (f 1) (f 3))^3=(W (f 0) (f 2))^3*(W (f 1) (f 3))^3
    rfl
  have h6 : (∑ f : Fin 4→ι, (W (f 0) (f 2))^2*(W (f 0) (f 3))*(W (f 1) (f 2))*(W (f 1) (f 3))^2)=cicloCuatroLineas W := by
    have hh := permuta_suma_cuatro (fun a b c d => (W a b)^2*(W a c)*(W b d)*(W c d)^2) ![0,2,3,1] (by decide)
    apply (sum_congr rfl _).trans hh
    intro f _
    change (W (f 0) (f 2))^2*(W (f 0) (f 3))*(W (f 1) (f 2))*(W (f 1) (f 3))^2=(W (f 0) (f 2))^2*(W (f 0) (f 3))*(W (f 2) (f 1))*(W (f 3) (f 1))^2
    rw [hs (f 2) (f 1),hs (f 3) (f 1)]
  have h7 : (∑ f : Fin 4→ι, (W (f 0) (f 2))*(W (f 0) (f 3))^2*(W (f 1) (f 2))^2*(W (f 1) (f 3)))=cicloCuatroLineas W := by
    have hh := permuta_suma_cuatro (fun a b c d => (W a b)^2*(W a c)*(W b d)*(W c d)^2) ![0,3,2,1] (by decide)
    apply (sum_congr rfl _).trans hh
    intro f _
    change (W (f 0) (f 2))*(W (f 0) (f 3))^2*(W (f 1) (f 2))^2*(W (f 1) (f 3))=(W (f 0) (f 3))^2*(W (f 0) (f 2))*(W (f 3) (f 1))*(W (f 2) (f 1))^2
    rw [hs (f 3) (f 1),hs (f 2) (f 1)]
    ring
  have h8 : (∑ f : Fin 4→ι, (W (f 0) (f 3))^3*(W (f 1) (f 2))^3)=productoHaces W := by
    have hh := permuta_suma_cuatro (fun a b c d => (W a b)^3*(W c d)^3) ![0,3,1,2] (by decide)
    apply (sum_congr rfl _).trans hh
    intro f _
    change (W (f 0) (f 3))^3*(W (f 1) (f 2))^3=(W (f 0) (f 3))^3*(W (f 1) (f 2))^3
    rfl
  have hprod : productoHaces W=(∑ a, ∑ b, W a b^3)^2 := by
    simp only [productoHaces,suma4Lineas,←mul_sum,←sum_mul,sq]
  rw [←suma_funciones_4]
  simp only [hacesSinHojas3333,show ∀ a b c d, 36*(W a b)^3*(W c d)^3=36*((W a b)^3*(W c d)^3) by intros; ring,
    show ∀ a b c d, 324*(W a b)^2*(W a c)*(W b d)*(W c d)^2=324*((W a b)^2*(W a c)*(W b d)*(W c d)^2) by intros; ring,
    show ∀ a b c d, 324*(W a b)^2*(W a d)*(W b c)*(W c d)^2=324*((W a b)^2*(W a d)*(W b c)*(W c d)^2) by intros; ring,
    show ∀ a b c d, 324*(W a b)*(W a c)^2*(W b d)^2*(W c d)=324*((W a b)*(W a c)^2*(W b d)^2*(W c d)) by intros; ring,
    show ∀ a b c d, 324*(W a b)*(W a d)^2*(W b c)^2*(W c d)=324*((W a b)*(W a d)^2*(W b c)^2*(W c d)) by intros; ring,
    show ∀ a b c d, 324*(W a c)^2*(W a d)*(W b c)*(W b d)^2=324*((W a c)^2*(W a d)*(W b c)*(W b d)^2) by intros; ring,
    show ∀ a b c d, 324*(W a c)*(W a d)^2*(W b c)^2*(W b d)=324*((W a c)*(W a d)^2*(W b c)^2*(W b d)) by intros; ring,
    sum_add_distrib,←mul_sum,h0,h1,h2,h3,h4,h5,h6,h7,h8,hprod]
  ring

end Erdos725.Articulo2

