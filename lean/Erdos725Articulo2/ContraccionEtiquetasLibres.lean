import Erdos725Articulo2.CancelacionHojas

open Finset

namespace Erdos725.Articulo2

noncomputable def momentoLibre433 {ι : Type*} (W : ι→ι→ℝ) (D : ℝ) (a b c : ι) : ℝ :=
  27*D^4*(W b c)+
  18*D^2*(W b c)^3+
  108*D^2*(W a b)^2*(W b c)+
  108*D^3*(W a b)*(W a c)+
  216*D*(W a b)*(W a c)*(W b c)^2+
  108*D^2*(W a c)^2*(W b c)+
  72*D*(W a b)^3*(W a c)+
  216*(W a b)^2*(W a c)^2*(W b c)+
  72*D*(W a b)*(W a c)^3

noncomputable def hacesSinHojas433 {ι : Type*} (W : ι→ι→ℝ) (D : ℝ) (_a b c : ι) : ℝ :=
  18*D^2*(W b c)^3

/-- Al sumar los vértices libres, las filas y columnas centradas anulan las hojas.
La bipartición anula cada triángulo. -/
theorem contraccion_libre_433 {ι : Type*} [Fintype ι] (W : ι→ι→ℝ) (D : ℝ)
    (hf : ∀ x, ∑ y, W x y=0) (hc : ∀ x, ∑ y, W y x=0)
    (ht : ∀ x y z, W x y*W x z*W y z=0) :
    suma3Lineas (momentoLibre433 W D)=suma3Lineas (hacesSinHojas433 W D) := by
  let P10 (a c : ι) := 108*D^3*(W a c)+
    72*D*(W a c)^3
  have h10 := suma3_hoja_1 (fun x y => W y x) hf (fun a _c => a) P10
  let P12 (a c : ι) := 27*D^4+
    108*D^2*(W a c)^2
  have h12 := suma3_hoja_1 (W) hc (fun _a c => c) P12
  let P20 (a b : ι) := 72*D*(W a b)^3
  have h20 := suma3_hoja_2 (fun x y => W y x) hf (fun a _b => a) P20
  let P21 (a b : ι) := 108*D^2*(W a b)^2
  have h21 := suma3_hoja_2 (fun x y => W y x) hf (fun _a b => b) P21
  have he (a b c : ι) : momentoLibre433 W D a b c=
      W a b*P10 a c+
      W b c*P12 a c+
      W a c*P20 a b+
      W b c*P21 a b+
      hacesSinHojas433 W D a b c := by
    dsimp only [momentoLibre433,hacesSinHojas433,P10,P12,P20,P21]
    linear_combination (216*D*(W b c))*ht a b c+(216*(W a b)*(W a c))*ht a b c
  unfold suma3Lineas
  dsimp only [suma3Lineas] at h10 h12 h20 h21
  simp only [he,sum_add_distrib,h10,h12,h20,h21,zero_add,add_zero]

noncomputable def momentoLibre3333 {ι : Type*} (W : ι→ι→ℝ) (D : ℝ) (a b c d : ι) : ℝ :=
  81*D^4*(W a b)*(W c d)+
  54*D^2*(W a b)*(W c d)^3+
  162*D^2*(W a b)*(W b c)^2*(W c d)+
  162*D^3*(W a b)*(W b c)*(W b d)+
  324*D*(W a b)*(W b c)*(W b d)*(W c d)^2+
  162*D^2*(W a b)*(W b d)^2*(W c d)+
  162*D^3*(W a c)*(W b c)*(W c d)+
  81*D^4*(W a c)*(W b d)+
  162*D^2*(W a c)*(W b d)*(W c d)^2+
  162*D^2*(W a c)*(W b c)^2*(W b d)+
  324*D*(W a c)*(W b c)*(W b d)^2*(W c d)+
  54*D^2*(W a c)*(W b d)^3+
  81*D^4*(W a d)*(W b c)+
  162*D^2*(W a d)*(W b c)*(W c d)^2+
  162*D^3*(W a d)*(W b d)*(W c d)+
  54*D^2*(W a d)*(W b c)^3+
  324*D*(W a d)*(W b c)^2*(W b d)*(W c d)+
  162*D^2*(W a d)*(W b c)*(W b d)^2+
  54*D^2*(W a b)^3*(W c d)+
  36*(W a b)^3*(W c d)^3+
  324*D*(W a b)^2*(W a c)*(W b c)*(W c d)+
  162*D^2*(W a b)^2*(W a c)*(W b d)+
  324*(W a b)^2*(W a c)*(W b d)*(W c d)^2+
  162*D^2*(W a b)^2*(W a d)*(W b c)+
  324*(W a b)^2*(W a d)*(W b c)*(W c d)^2+
  324*D*(W a b)^2*(W a d)*(W b d)*(W c d)+
  162*D^2*(W a b)*(W a c)^2*(W c d)+
  324*D*(W a b)*(W a c)^2*(W b c)*(W b d)+
  324*(W a b)*(W a c)^2*(W b d)^2*(W c d)+
  162*D^3*(W a b)*(W a c)*(W a d)+
  324*D*(W a b)*(W a c)*(W a d)*(W c d)^2+
  324*D*(W a b)*(W a c)*(W a d)*(W b c)^2+
  1296*(W a b)*(W a c)*(W a d)*(W b c)*(W b d)*(W c d)+
  324*D*(W a b)*(W a c)*(W a d)*(W b d)^2+
  162*D^2*(W a b)*(W a d)^2*(W c d)+
  324*(W a b)*(W a d)^2*(W b c)^2*(W c d)+
  324*D*(W a b)*(W a d)^2*(W b c)*(W b d)+
  54*D^2*(W a c)^3*(W b d)+
  36*(W a c)^3*(W b d)^3+
  162*D^2*(W a c)^2*(W a d)*(W b c)+
  324*D*(W a c)^2*(W a d)*(W b d)*(W c d)+
  324*(W a c)^2*(W a d)*(W b c)*(W b d)^2+
  324*D*(W a c)*(W a d)^2*(W b c)*(W c d)+
  162*D^2*(W a c)*(W a d)^2*(W b d)+
  324*(W a c)*(W a d)^2*(W b c)^2*(W b d)+
  54*D^2*(W a d)^3*(W b c)+
  36*(W a d)^3*(W b c)^3

noncomputable def hacesSinHojas3333 {ι : Type*} (W : ι→ι→ℝ) (_D : ℝ) (a b c d : ι) : ℝ :=
  36*(W a b)^3*(W c d)^3+
  324*(W a b)^2*(W a c)*(W b d)*(W c d)^2+
  324*(W a b)^2*(W a d)*(W b c)*(W c d)^2+
  324*(W a b)*(W a c)^2*(W b d)^2*(W c d)+
  324*(W a b)*(W a d)^2*(W b c)^2*(W c d)+
  36*(W a c)^3*(W b d)^3+
  324*(W a c)^2*(W a d)*(W b c)*(W b d)^2+
  324*(W a c)*(W a d)^2*(W b c)^2*(W b d)+
  36*(W a d)^3*(W b c)^3

/-- Al sumar los vértices libres, las filas y columnas centradas anulan las hojas.
La bipartición anula cada triángulo. -/
theorem contraccion_libre_3333 {ι : Type*} [Fintype ι] (W : ι→ι→ℝ) (D : ℝ)
    (hf : ∀ x, ∑ y, W x y=0) (hc : ∀ x, ∑ y, W y x=0)
    (ht : ∀ x y z, W x y*W x z*W y z=0) :
    suma4Lineas (momentoLibre3333 W D)=suma4Lineas (hacesSinHojas3333 W D) := by
  let P10 (a c d : ι) := 162*D^2*(W a c)^2*(W c d)+
    162*D^3*(W a c)*(W a d)+
    324*D*(W a c)*(W a d)*(W c d)^2+
    162*D^2*(W a d)^2*(W c d)
  have h10 := suma4_hoja_1 (fun x y => W y x) hf (fun a _c _d => a) P10
  let P12 (a c d : ι) := 162*D^2*(W a c)^2*(W a d)+
    324*D*(W a c)*(W a d)^2*(W c d)+
    54*D^2*(W a d)^3
  have h12 := suma4_hoja_1 (W) hc (fun _a c _d => c) P12
  let P13 (a c d : ι) := 54*D^2*(W a c)^3+
    324*D*(W a c)^2*(W a d)*(W c d)+
    162*D^2*(W a c)*(W a d)^2
  have h13 := suma4_hoja_1 (W) hc (fun _a _c d => d) P13
  let P20 (a b d : ι) := 162*D^2*(W a b)^2*(W b d)+
    324*D*(W a b)*(W a d)*(W b d)^2
  have h20 := suma4_hoja_2 (fun x y => W y x) hf (fun a _b _d => a) P20
  let P21 (a b d : ι) := 162*D^2*(W a b)^2*(W a d)+
    324*D*(W a b)*(W a d)^2*(W b d)
  have h21 := suma4_hoja_2 (fun x y => W y x) hf (fun _a b _d => b) P21
  let P23 (a b d : ι) := 54*D^2*(W a b)^3+
    324*D*(W a b)^2*(W a d)*(W b d)
  have h23 := suma4_hoja_2 (W) hc (fun _a _b d => d) P23
  let P30 (a b c : ι) := 324*D*(W a b)*(W a c)*(W b c)^2
  have h30 := suma4_hoja_3 (fun x y => W y x) hf (fun a _b _c => a) P30
  let P31 (a b c : ι) := 324*D*(W a b)*(W a c)^2*(W b c)
  have h31 := suma4_hoja_3 (fun x y => W y x) hf (fun _a b _c => b) P31
  let P32 (a b c : ι) := 324*D*(W a b)^2*(W a c)*(W b c)
  have h32 := suma4_hoja_3 (fun x y => W y x) hf (fun _a _b c => c) P32
  let P01 (b c d : ι) := 81*D^4*(W c d)+
    54*D^2*(W c d)^3+
    162*D^2*(W b c)^2*(W c d)+
    162*D^3*(W b c)*(W b d)+
    324*D*(W b c)*(W b d)*(W c d)^2+
    162*D^2*(W b d)^2*(W c d)
  have h01 := suma4_hoja_0 (W) hc (fun b _c _d => b) P01
  let P02 (b c d : ι) := 162*D^3*(W b c)*(W c d)+
    81*D^4*(W b d)+
    162*D^2*(W b d)*(W c d)^2+
    162*D^2*(W b c)^2*(W b d)+
    324*D*(W b c)*(W b d)^2*(W c d)+
    54*D^2*(W b d)^3
  have h02 := suma4_hoja_0 (W) hc (fun _b c _d => c) P02
  let P03 (b c d : ι) := 81*D^4*(W b c)+
    162*D^2*(W b c)*(W c d)^2+
    162*D^3*(W b d)*(W c d)+
    54*D^2*(W b c)^3+
    324*D*(W b c)^2*(W b d)*(W c d)+
    162*D^2*(W b c)*(W b d)^2
  have h03 := suma4_hoja_0 (W) hc (fun _b _c d => d) P03
  have he (a b c d : ι) : momentoLibre3333 W D a b c d=
      W a b*P10 a c d+
      W b c*P12 a c d+
      W b d*P13 a c d+
      W a c*P20 a b d+
      W b c*P21 a b d+
      W c d*P23 a b d+
      W a d*P30 a b c+
      W b d*P31 a b c+
      W c d*P32 a b c+
      W a b*P01 b c d+
      W a c*P02 b c d+
      W a d*P03 b c d+
      hacesSinHojas3333 W D a b c d := by
    dsimp only [momentoLibre3333,hacesSinHojas3333,P10,P12,P13,P20,P21,P23,P30,P31,P32,P01,P02,P03]
    linear_combination (1296*(W a b)*(W a c)*(W a d))*ht b c d
  unfold suma4Lineas
  dsimp only [suma4Lineas] at h10 h12 h13 h20 h21 h23 h30 h31 h32 h01 h02 h03
  simp only [he,sum_add_distrib,h10,h12,h13,h20,h21,h23,h30,h31,h32,h01,h02,h03,zero_add,add_zero]

end Erdos725.Articulo2

