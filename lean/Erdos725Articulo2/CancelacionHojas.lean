import Erdos725Articulo2.ContraccionesCuatroLineas

open Finset

namespace Erdos725.Articulo2

noncomputable def suma3Lineas {ι : Type*} [Fintype ι] (F : ι→ι→ι→ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, F a b c

theorem suma3_aditiva {ι : Type*} [Fintype ι] (F G : ι→ι→ι→ℝ) :
    suma3Lineas (fun a b c => F a b c+G a b c)=suma3Lineas F+suma3Lineas G := by
  simp only [suma3Lineas,sum_add_distrib]

theorem suma3_hoja_0 {ι : Type*} [Fintype ι] (W : ι→ι→ℝ) (hW : ∀ y, ∑ x, W x y=0)
    (p : ι→ι→ι) (F : ι→ι→ℝ) :
    suma3Lineas (fun a b c => W a (p b c)*F b c)=0 := by
  unfold suma3Lineas
  calc
    _ = ∑ b, ∑ c, ∑ a, W a (p b c)*F b c := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
    _ = 0 := by simp only [←sum_mul,hW,zero_mul,sum_const_zero]

theorem suma3_hoja_1 {ι : Type*} [Fintype ι] (W : ι→ι→ℝ) (hW : ∀ y, ∑ x, W x y=0)
    (p : ι→ι→ι) (F : ι→ι→ℝ) :
    suma3Lineas (fun a b c => W b (p a c)*F a c)=0 := by
  unfold suma3Lineas
  calc
    _ = ∑ a, ∑ c, ∑ b, W b (p a c)*F a c := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = 0 := by simp only [←sum_mul,hW,zero_mul,sum_const_zero]

theorem suma3_hoja_2 {ι : Type*} [Fintype ι] (W : ι→ι→ℝ) (hW : ∀ y, ∑ x, W x y=0)
    (p : ι→ι→ι) (F : ι→ι→ℝ) :
    suma3Lineas (fun a b c => W c (p a b)*F a b)=0 := by
  unfold suma3Lineas
  simp only [←sum_mul,hW,zero_mul,sum_const_zero]

noncomputable def suma4Lineas {ι : Type*} [Fintype ι] (F : ι→ι→ι→ι→ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, F a b c d

theorem suma4_aditiva {ι : Type*} [Fintype ι] (F G : ι→ι→ι→ι→ℝ) :
    suma4Lineas (fun a b c d => F a b c d+G a b c d)=suma4Lineas F+suma4Lineas G := by
  simp only [suma4Lineas,sum_add_distrib]

theorem suma4_hoja_0 {ι : Type*} [Fintype ι] (W : ι→ι→ℝ) (hW : ∀ y, ∑ x, W x y=0)
    (p : ι→ι→ι→ι) (F : ι→ι→ι→ℝ) :
    suma4Lineas (fun a b c d => W a (p b c d)*F b c d)=0 := by
  unfold suma4Lineas
  calc
    _ = ∑ b, ∑ c, ∑ d, ∑ a, W a (p b c d)*F b c d := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [sum_comm]
    _ = 0 := by simp only [←sum_mul,hW,zero_mul,sum_const_zero]

theorem suma4_hoja_1 {ι : Type*} [Fintype ι] (W : ι→ι→ℝ) (hW : ∀ y, ∑ x, W x y=0)
    (p : ι→ι→ι→ι) (F : ι→ι→ι→ℝ) :
    suma4Lineas (fun a b c d => W b (p a c d)*F a c d)=0 := by
  unfold suma4Lineas
  calc
    _ = ∑ a, ∑ c, ∑ d, ∑ b, W b (p a c d)*F a c d := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [sum_comm]
    _ = 0 := by simp only [←sum_mul,hW,zero_mul,sum_const_zero]

theorem suma4_hoja_2 {ι : Type*} [Fintype ι] (W : ι→ι→ℝ) (hW : ∀ y, ∑ x, W x y=0)
    (p : ι→ι→ι→ι) (F : ι→ι→ι→ℝ) :
    suma4Lineas (fun a b c d => W c (p a b d)*F a b d)=0 := by
  unfold suma4Lineas
  calc
    _ = ∑ a, ∑ b, ∑ d, ∑ c, W c (p a b d)*F a b d := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
    _ = 0 := by simp only [←sum_mul,hW,zero_mul,sum_const_zero]

theorem suma4_hoja_3 {ι : Type*} [Fintype ι] (W : ι→ι→ℝ) (hW : ∀ y, ∑ x, W x y=0)
    (p : ι→ι→ι→ι) (F : ι→ι→ι→ℝ) :
    suma4Lineas (fun a b c d => W d (p a b c)*F a b c)=0 := by
  unfold suma4Lineas
  simp only [←sum_mul,hW,zero_mul,sum_const_zero]

end Erdos725.Articulo2

