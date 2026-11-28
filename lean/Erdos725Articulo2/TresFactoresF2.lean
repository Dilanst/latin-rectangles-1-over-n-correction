import Erdos725Articulo1.LogdetFrobenius

open Finset Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2

noncomputable abbrev frob2 {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) := energiaFrobenius A

variable {ι : Type*} [Fintype ι]

theorem frob2_traza_gram (A : Matrix ι ι ℝ) : frob2 A = (Aᵀ*A).trace := by
  simp only [frob2,energiaFrobenius,Matrix.trace,diag_apply,mul_apply,transpose_apply,← sq]
  rw [sum_comm]

theorem cauchy_traza_dos_F2 (A B : Matrix ι ι ℝ) :
    |(A*B).trace| ≤ Real.sqrt (frob2 A)*Real.sqrt (frob2 B) := by
  let f := fun ij : ι×ι => A ij.1 ij.2
  let g := fun ij : ι×ι => B ij.2 ij.1
  have hh := sum_mul_sq_le_sq_mul_sq univ f g
  simp only [f,g,Fintype.sum_prod_type] at hh
  have htr : (A*B).trace = ∑ i, ∑ j, A i j*B j i := rfl
  rw [sum_comm (f:=fun i j => B j i ^ 2)] at hh
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (energia_frobenius_no_neg A),Real.sq_sqrt (energia_frobenius_no_neg B),htr]
  exact hh

theorem frob2_producto_gram (Y Z : Matrix ι ι ℝ) : frob2 (Y*Z) = ((Yᵀ*Y)*(Z*Zᵀ)).trace := by
  rw [frob2_traza_gram,transpose_mul,mul_assoc]
  calc
    _ = ((Yᵀ*(Y*Z))*Zᵀ).trace := trace_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

theorem abs_traza_tres_F2 (X Y Z : Matrix ι ι ℝ) :
    |(X*Y*Z).trace| ≤ Real.sqrt (frob2 X) *
      Real.sqrt (Real.sqrt (frob2 (Yᵀ*Y))*Real.sqrt (frob2 (Z*Zᵀ))) := by
  rw [mul_assoc]
  apply (cauchy_traza_dos_F2 X (Y*Z)).trans
  gcongr
  rw [frob2_producto_gram]
  exact (le_abs_self _).trans (cauchy_traza_dos_F2 _ _)

theorem abs_traza_tres_comun_F2 (X Y Z : Matrix ι ι ℝ) {K V : ℝ} (hx : frob2 X ≤ K^2)
    (hy : frob2 (Yᵀ*Y) ≤ V) (hz : frob2 (Z*Zᵀ) ≤ V) (hk : 0 ≤ K) (hv : 0 ≤ V) :
    |(X*Y*Z).trace| ≤ K*Real.sqrt V := by
  have h1 : Real.sqrt (frob2 X) ≤ K := (Real.sqrt_le_iff).mpr ⟨hk,hx⟩
  have h2 := mul_le_mul (Real.sqrt_le_sqrt hy) (Real.sqrt_le_sqrt hz) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt hv] at h2
  exact (abs_traza_tres_F2 X Y Z).trans (mul_le_mul h1 (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) hk)

end Erdos725.Articulo2
