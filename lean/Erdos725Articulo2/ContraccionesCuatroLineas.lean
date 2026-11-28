import Erdos725Articulo2.CuatroVerticesCubicos
import Erdos725Articulo2.PolinomiosCuatroLineas

open Finset Matrix MvPolynomial Erdos725.Articulo1.Diagramas

namespace Erdos725.Articulo2

noncomputable def patasCuatroLineas {ι : Type*} (a b c d : ι) (i j k l : ℕ) :=
  List.replicate i a++List.replicate j b++List.replicate k c++List.replicate l d

theorem wick_cuatro_lineas {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) (hs : Vᵀ=V)
    (a b c d : ι) :
    wick V 5 (patasCuatroLineas a b c d 4 3 3 0)=polWick4330 V a b c d ∧
    wick V 6 (patasCuatroLineas a b c d 3 3 3 3)=polWick3333 V a b c d := by
  obtain ⟨L,h1,hL⟩ := existe_funcional_wick V hs
  have hm (i j k l) : monomioLista (R:=ℝ) (patasCuatroLineas a b c d i j k l)=
      monomioCuatroLineas a b c d i j k l := by
    simp [patasCuatroLineas,monomioLista,monomioCuatroLineas,mul_assoc]
  obtain ⟨h433,h3333⟩ := momentos_433_3333 V L h1 hL a b c d
  rw [←isserlis_par V L h1 hL 5 _ (by simp [patasCuatroLineas]),
      ←isserlis_par V L h1 hL 6 _ (by simp [patasCuatroLineas]),hm,hm]
  exact ⟨h433,h3333⟩

theorem contribucion_cuatro_cubicos_polinomica {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (hs : Vᵀ=V) :
    contribucionTipoDos V tipoCubicos=(1/1944)*∑ f : Fin 4↪ι, polWick3333 V (f 0) (f 1) (f 2) (f 3) := by
  rw [contribucion_cuatro_cubicos V hs]
  congr 1
  apply sum_congr rfl
  intro f _
  exact (wick_cuatro_lineas V hs (f 0) (f 1) (f 2) (f 3)).2

end Erdos725.Articulo2

