import Erdos725Articulo2.PermutasTresLazos

open Finset Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2

theorem ciclo_cuatro_como_traza {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (hs : ∀ i j, W i j=W j i) :
    cicloCuatroLineas W=((W*W.map (fun x => x^2))^2).trace := by
  have he : suma4Lineas (fun a d b c => W a b^2*W a c*W b d*W c d^2)=cicloCuatroLineas W := by
    rw [←suma_funciones_4]
    exact permuta_suma_cuatro (fun a b c d => W a b^2*W a c*W b d*W c d^2) ![0,2,3,1] (by decide)
  rw [←he]
  unfold suma4Lineas
  simp only [pow_two,trace,diag_apply,mul_apply,map_apply,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  rw [hs d b,hs b a]
  ring

private theorem cruzado_simetrico {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    ∀ a t, nucleoPrincipal b s 0 a t=nucleoPrincipal b s 0 t a := by
  intro a t
  cases a <;> cases t <;> simp [nucleoPrincipal]

theorem ciclo_cuatro_principal {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    cicloCuatroLineas (nucleoPrincipal b s 0)=s^6*cicloMultiplicidades b := by
  let W := nucleoPrincipal b s 0
  let c := b.map (fun x => x^2)
  let t := Fin n
  have hw : W=fromBlocks 0 (s • b) (s • bᵀ) 0 := by simp [W,nucleoPrincipal]
  have hw2 : W.map (fun x => x^2)=fromBlocks 0 ((s^2) • c) ((s^2) • cᵀ) 0 := by
    ext a j
    cases a <;> cases j <;> simp [hw,c,mul_pow,smul_apply]
  have he : W*W.map (fun x => x^2)=fromBlocks ((s^3) • (b*cᵀ)) 0 0 ((s^3) • (bᵀ*c)) := by
    rw [hw2,hw,fromBlocks_multiply]
    simp only [zero_mul,mul_zero,zero_add,add_zero,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [show s^2*s=s^3 by ring]
  have htrace (A B : Matrix (Fin n) (Fin n) ℝ) :
      (fromBlocks A (0:Matrix t t ℝ) 0 B).trace=A.trace+B.trace := by
    simp only [trace,Fintype.sum_sum_type,diag_apply,fromBlocks_apply₁₁,fromBlocks_apply₂₂]
  change cicloCuatroLineas W=_
  rw [ciclo_cuatro_como_traza W (cruzado_simetrico b s),he,pow_two,fromBlocks_multiply]
  simp only [zero_mul,mul_zero,zero_add,add_zero,Matrix.smul_mul,Matrix.mul_smul,smul_smul,htrace,trace_smul,smul_eq_mul]
  dsimp only [cicloMultiplicidades,c]
  rw [pow_two (b*_ᵀ),pow_two (bᵀ*_)]
  ring

end Erdos725.Articulo2

