import Erdos725Articulo2.CubosResolventeFisico
import Erdos725Articulo2.ErrorCubicoF2
import Erdos725Articulo1.AplicacionesLi

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila Erdos725.Articulo1.CoefResidual
open private latino_inversas centrada_inversas from Erdos725Articulo1.Matrices

namespace Erdos725.Articulo2

private theorem media_codigo_absoluto_cubico {m n : ℕ} (hm : 1 ≤ m) (hmn : m<n)
    (i j : Fin n) (hij : i≠j) :
    mediaRect (fun R : Rect m n => |(Codigo R.val i j:ℝ)-(m:ℝ)^2/n|^3) ≤
      10*n*Real.sqrt n := by
  let r := Real.sqrt (n:ℝ)
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr : 0<r := Real.sqrt_pos.mpr hn
  have hs : r^2=(n:ℝ) := Real.sq_sqrt hn.le
  let X (R : Rect m n) := (Codigo R.val i j:ℝ)-(m:ℝ)^2/n
  have hh (x : ℝ) : |x|^3≤(1/r)*x^4+r^3 := by
    by_cases hx : |x|≤r
    · exact (pow_le_pow_left₀ (abs_nonneg _) hx 3).trans (le_add_of_nonneg_left (by positivity))
    · have he : |x|^3*r≤x^4 := by
        calc
          _ ≤ |x|^3*|x| := mul_le_mul_of_nonneg_left (le_of_not_ge hx) (by positivity)
          _ = _ := by rw [←pow_succ,Even.pow_abs (show Even 4 by decide)]
      have hd := (le_div_iff₀ hr).mpr he
      exact (hd.trans_eq (by ring : x^4/r=1/r*x^4)).trans (le_add_of_nonneg_right (by positivity))
  have h4 := (cuarto_codigo_uniforme i j hij hm hmn).2.2
  rw [media_subtipo] at h4
  change mediaRect (fun R : Rect m n => (X R)^4) ≤ 9*(n:ℝ)^2 at h4
  apply (mediaRect_monoF2 (fun R : Rect m n => hh (X R))).trans
  rw [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le]
  apply (add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity : 0≤1/r)) (le_refl (r^3))).trans_eq
  change 1/r*(9*(n:ℝ)^2)+r^3=10*n*r
  rw [←hs]; field_simp; ring

private def inversasRect {m n : ℕ} : Rect m n ≃ Rect m n where
  toFun R := ⟨fun i => (R.val i).symm,mem_filter.mpr ⟨mem_univ _,latino_inversas (mem_filter.mp R.property).2⟩⟩
  invFun R := ⟨fun i => (R.val i).symm,mem_filter.mpr ⟨mem_univ _,latino_inversas (mem_filter.mp R.property).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem mediaRect_suma_finita {m n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι→Rect m n→ℝ) : mediaRect (fun R => ∑ i, f i R)=∑ i, mediaRect (f i) := by
  unfold mediaRect; rw [sum_comm, sum_div]

/-- Los cubos de las entradas fuera de la diagonal de cada Gram
cuestan, en media, 10 n³√n/(n−m)⁶ por orientación. -/
theorem media_cubos_fuera_diagonal {m n : ℕ} (hm : 1 ≤ m) (hmn : m<n) :
    let L := 10*(n:ℝ)^3*Real.sqrt n/((n:ℝ)-m)^6
    mediaLat m n (fun R => cubosFueraDiagonal (Centrada R*(Centrada R)ᵀ))≤L ∧
    mediaLat m n (fun R => cubosFueraDiagonal ((Centrada R)ᵀ*Centrada R))≤L := by
  let d := (n:ℝ)-m
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hmn)
  let f (R : Rect m n) := cubosFueraDiagonal (Centrada R.val*(Centrada R.val)ᵀ)
  let Q := 10*n*Real.sqrt n/d^6
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have he (i j : Fin n) :
      mediaRect (fun R : Rect m n => if i=j then 0 else |(Centrada R.val*(Centrada R.val)ᵀ) i j|^3)≤Q := by
    by_cases h : i=j
    · simp only [h,if_true,mediaRect_constF2 hmn.le]; exact hQ
    · simp only [h,if_false]
      have he' (R : Rect m n) : |(Centrada R.val*(Centrada R.val)ᵀ) i j|^3 =
          (1/d^6)*|(Codigo R.val i j:ℝ)-(m:ℝ)^2/n|^3 := by
        rw [gram_codigo (mem_filter.mp R.property).2 hmn,abs_div,abs_of_nonneg (sq_nonneg ((n:ℝ)-m)),div_pow]
        dsimp only [d]; ring
      simp only [he',mediaRect_escalarF2]
      exact (mul_le_mul_of_nonneg_left (media_codigo_absoluto_cubico hm hmn i j h) (by positivity)).trans_eq (by dsimp only [Q]; ring)
  have hleft : mediaRect f≤10*(n:ℝ)^3*Real.sqrt n/d^6 := by
    dsimp only [f,cubosFueraDiagonal]
    rw [mediaRect_suma_finita]
    simp_rw [mediaRect_suma_finita]
    apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => he i j))).trans_eq
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Q]; ring
  dsimp only
  simp only [media_subtipo]
  refine ⟨hleft,?_⟩
  have hinv (R : Rect m n) : f (inversasRect R)=cubosFueraDiagonal ((Centrada R.val)ᵀ*Centrada R.val) := by
    change cubosFueraDiagonal (Centrada (fun i => (R.val i).symm)*(Centrada (fun i => (R.val i).symm))ᵀ)=_
    rw [centrada_inversas hmn,transpose_transpose]
  simp_rw [←hinv]
  rw [Equiv.sum_comp inversasRect f]
  exact hleft

end Erdos725.Articulo2
