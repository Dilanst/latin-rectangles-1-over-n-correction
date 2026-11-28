import Erdos725Articulo2.MediaCubosFueraDiagonal

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila Erdos725.Articulo1.CoefResidual
open private inversasRect from Erdos725Articulo2.MediaCubosFueraDiagonal
open private centrada_inversas from Erdos725Articulo1.Matrices

namespace Erdos725.Articulo2

private theorem media_codigo_uno_dos {m n : ℕ} (hm : 1 ≤ m) (hmn : m<n)
    (i j : Fin n) (hij : i≠j) :
    let X (R : Rect m n) := (Codigo R.val i j:ℝ)-(m:ℝ)^2/n
    mediaRect (fun R => |X R|)≤11*Real.sqrt n ∧ mediaRect (fun R => X R^2)≤10*n := by
  let X (R : Rect m n) := (Codigo R.val i j:ℝ)-(m:ℝ)^2/n
  let r := Real.sqrt (n:ℝ)
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr : 0<r := Real.sqrt_pos.mpr hn
  have hs : r^2=(n:ℝ) := Real.sq_sqrt hn.le
  have h4 := (cuarto_codigo_uniforme i j hij hm hmn).2.2
  rw [media_subtipo] at h4
  change mediaRect (fun R => X R^4)≤9*(n:ℝ)^2 at h4
  have hsoft (x : ℝ) {t : ℝ} (ht : 0<t) : x≤(1/t)*x^2+t := by
    apply (mul_le_mul_iff_of_pos_right ht).mp
    field_simp
    nlinarith only [sq_nonneg (x-t),sq_nonneg x,sq_nonneg t]
  have hpt (R : Rect m n) : X R^2≤(1/(n:ℝ))*X R^4+n := by
    convert hsoft (X R^2) hn using 1
    ring
  have he := mediaRect_monoF2 hpt
  rw [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le] at he
  have h2 : mediaRect (fun R => X R^2)≤10*n := by
    apply he.trans ((add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity)) le_rfl).trans_eq _)
    field_simp; ring
  have hpt' (R : Rect m n) : |X R|≤(1/r)*X R^2+r := by simpa only [sq_abs] using hsoft |X R| hr
  have he' := mediaRect_monoF2 hpt'
  rw [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le] at he'
  refine ⟨he'.trans ((add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) le_rfl).trans_eq ?_),h2⟩
  change 1/r*(10*n)+r=11*r
  rw [←hs]; field_simp; ring

theorem media_entradas_tres_lazos {m n : ℕ} (hm : 1 ≤ m) (hmn : m<n) :
    let d := (n:ℝ)-m
    let c := 11*Real.sqrt n/d^2
    let q := (Razon m n/n)^2+10*(n:ℝ)^2/d^4
    ∀ i : Fin n,
      (∀ j, i≠j → mediaRect (fun R : Rect m n => |(B (Centrada R.val)) i j|)≤c ∧
        mediaRect (fun R : Rect m n => |(B (Centrada R.val)ᵀ) i j|)≤c) ∧
      mediaRect (fun R : Rect m n => ((B (Centrada R.val))^2) i i)≤q ∧
      mediaRect (fun R : Rect m n => ((B (Centrada R.val)ᵀ)^2) i i)≤q := by
  let d := (n:ℝ)-m
  let g := Razon m n
  let b (R : Rect m n) := Centrada R.val
  let X (i j : Fin n) (R : Rect m n) := (Codigo R.val i j:ℝ)-(m:ℝ)^2/n
  let L (R : Rect m n) := b R*(b R)ᵀ
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hmn)
  have hb (R : Rect m n) : b (inversasRect R)=(b R)ᵀ := centrada_inversas hmn
  have htrans (f : Mat n→ℝ) : mediaRect (fun R => f (B (b R)))=mediaRect (fun R => f (L R)) := by
    have hinv (R : Rect m n) : f (L (inversasRect R))=f (B (b R)) := by simp [L,hb,B]
    simp_rw [←hinv]; unfold mediaRect; rw [Equiv.sum_comp inversasRect (fun R => f (L R))]
  have hL (R : Rect m n) (i j : Fin n) : L R i j=X i j R/d^2 := gram_codigo (mem_filter.mp R.property).2 hmn i j
  have ha (i j : Fin n) (hij : i≠j) : mediaRect (fun R => |L R i j|)≤11*Real.sqrt n/d^2 ∧
      mediaRect (fun R => L R i j^2)≤10*n/d^4 := by
    have ⟨h1,h2⟩ := media_codigo_uno_dos hm hmn i j hij
    have hA (R : Rect m n) : |L R i j|=(1/d^2)*|X i j R| := by
      rw [hL,abs_div,abs_of_nonneg (sq_nonneg d)]; ring
    have hS (R : Rect m n) : L R i j^2=(1/d^4)*X i j R^2 := by
      rw [hL,div_pow,show (d^2)^2=d^4 by ring]
      rw [one_div,div_eq_inv_mul]
    simp only [hA,hS,mediaRect_escalarF2]
    exact ⟨(mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring),
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)⟩
  have hdouble (s : Finset (Fin n)) (f : Fin n→Rect m n→ℝ) :
      mediaRect (fun R => ∑ j∈s, f j R)=∑ j∈s, mediaRect (f j) := by unfold mediaRect; rw [sum_comm,sum_div]
  dsimp only
  intro i
  have hq : mediaRect (fun R => (L R^2) i i)≤(g/n)^2+10*(n:ℝ)^2/d^4 := by
    let I := univ.erase i
    have hsq (R : Rect m n) : (L R^2) i i=(g/n)^2+∑ j∈I, L R i j^2 := by
      have hs : (L R)ᵀ=L R := by simp [L]
      have hentry (j) : L R j i=L R i j := congrArg (fun M : Mat n => M i j) hs
      rw [sq,mul_apply,←sum_erase_add _ _ (mem_univ i)]
      have hg : L R i i=g/n := gram_diagonal (mem_filter.mp R.property).2 hmn i
      rw [hg,add_comm]
      congr 1
      · ring
      · exact sum_congr rfl (fun j _ => by rw [hentry]; ring)
    simp only [hsq,mediaRect_sumaF2,mediaRect_constF2 hmn.le,hdouble]
    apply add_le_add le_rfl
    apply (sum_le_sum (fun j (hj : j∈I) => (ha i j (mem_erase.mp hj).1.symm).2)).trans
    simp only [sum_const,nsmul_eq_mul]
    have hcard : (I.card:ℝ)≤n := by exact_mod_cast (card_le_univ I).trans_eq (Fintype.card_fin n)
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  refine ⟨fun j hij => ?_,?_,?_⟩
  · have h := (ha i j hij).1
    refine ⟨(le_of_eq (htrans (fun A => |A i j|))).trans h,?_⟩
    simpa only [B,transpose_transpose] using h
  · exact (le_of_eq (htrans (fun A => (A^2) i i))).trans hq
  · simpa only [B,transpose_transpose] using hq

end Erdos725.Articulo2
