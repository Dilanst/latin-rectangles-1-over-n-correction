import Erdos725Articulo2.TrasladoCov22F2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

private theorem integral_suma {ι : Type*} [Fintype ι] (f : ι → Rect m n → ℝ) :
    mediaRect (fun R => ∑ i, f i R)=∑ i, mediaRect (f i) := by
  unfold mediaRect; rw [sum_comm,sum_div]

private theorem cov_suma_izq {ι : Type*} [Fintype ι] (f : ι → Rect m n → ℝ) (g : Rect m n → ℝ) :
    covRectFisicaF2 (fun R => ∑ i, f i R) g = ∑ i, covRectFisicaF2 (f i) g := by
  simp only [covRectFisicaF2,integral_suma,←sum_sub_distrib,sum_mul,integral_suma]

private theorem cov_suma_der {ι : Type*} [Fintype ι] (f : Rect m n → ℝ) (g : ι → Rect m n → ℝ) :
    covRectFisicaF2 f (fun R => ∑ i, g i R) = ∑ i, covRectFisicaF2 f (g i) := by
  simp only [covRectFisicaF2,integral_suma,←sum_sub_distrib,mul_sum,integral_suma]

private theorem cov_le_segundos (f g : Rect m n → ℝ) (hs : m ≤ n) {U : ℝ}
    (hf : mediaRect (fun R => (f R)^2) ≤ U) (hg : mediaRect (fun R => (g R)^2) ≤ U) :
    covRectFisicaF2 f g ≤ U := by
  have he (v : Rect m n→ℝ) : mediaRect (fun R => (v R-mediaRect v)^2) ≤ mediaRect (fun R => (v R)^2) := by
    have hp (R) : (v R-mediaRect v)^2=(v R)^2+(-2*mediaRect v)*v R+(mediaRect v)^2 := by ring
    simp only [hp,mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hs]
    nlinarith only [sq_nonneg (mediaRect v)]
  have h := mediaRect_monoF2 (fun R => (show (f R-mediaRect f)*(g R-mediaRect g) ≤
    (1/2)*((f R-mediaRect f)^2+(g R-mediaRect g)^2) by
    nlinarith only [sq_nonneg ((f R-mediaRect f)-(g R-mediaRect g))]))
  rw [mediaRect_escalarF2,mediaRect_sumaF2] at h
  change mediaRect _ ≤ _
  linarith only [h,he f,he g,hf,hg]

private theorem codigo_una_fila (R : Rect 1 n) {i j : Fin n} (hij : i≠j) : Codigo R.val i j=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨a,_,ha⟩ := mem_image.mp (mem_inter.mp hs).1
  obtain ⟨b,_,hb⟩ := mem_image.mp (mem_inter.mp hs).2
  obtain rfl : a=b := Subsingleton.elim _ _
  exact hij ((R.val a).injective (ha.trans hb.symm))

private theorem sumar_pares {U B : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (X : Fin n→Fin n→Fin n→Fin n→ℝ)
    (hrough : ∀ i j k l, X i j k l ≤ U)
    (hdis : ∀ i j k l, i≠k → i≠l → j≠k → j≠l → X i j k l ≤ B) :
    (∑ i, ∑ j, ∑ k, ∑ l, X i j k l) ≤ (n:ℝ)^4*B+4*(n:ℝ)^3*U := by
  let I (i j : Fin n) : ℝ := if i=j then U else 0
  have hI (i j : Fin n) : 0 ≤ I i j := by dsimp [I]; split <;> positivity
  have hpt (i j k l : Fin n) : X i j k l ≤ B+I i k+I i l+I j k+I j l := by
    by_cases hik : i=k
    · have h1 : I i k=U := if_pos hik
      linarith only [hrough i j k l,h1,hB,hI i l,hI j k,hI j l]
    by_cases hil : i=l
    · have h1 : I i l=U := if_pos hil
      linarith only [hrough i j k l,h1,hB,hI i k,hI j k,hI j l]
    by_cases hjk : j=k
    · have h1 : I j k=U := if_pos hjk
      linarith only [hrough i j k l,h1,hB,hI i k,hI i l,hI j l]
    by_cases hjl : j=l
    · have h1 : I j l=U := if_pos hjl
      linarith only [hrough i j k l,h1,hB,hI i k,hI i l,hI j k]
    linarith only [hdis i j k l hik hil hjk hjl,hI i k,hI i l,hI j k,hI j l]
  have hsum := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun k _ => sum_le_sum (s:=univ) fun l _ => hpt i j k l
  have hcount : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (B+I i k+I i l+I j k+I j l)) = (n:ℝ)^4*B+4*(n:ℝ)^3*U := by
    simp [sum_add_distrib,I,nsmul_eq_mul]
    ring
  exact hsum.trans hcount.le

/-- Suma de covarianzas con las coincidencias de índices contadas por separado. -/
theorem varianza_energia_cov22_F2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ) ≤ c*n →
      covRectFisicaF2 (fun R : Rect m n => Energia R.val) (fun R => Energia R.val) ≤ C*(n:ℝ)^5*Real.sqrt n := by
  obtain ⟨N,C,hC,h⟩ := cov22_fisica_F2 hR0 hc0 hc
  refine ⟨N+2,C+36,by positivity,?_⟩
  intro n m hn hm hmc
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hs : m<n := by exact_mod_cast hmc.trans_lt hcn
  let p (i j : Fin n) (R : Rect m n) := if j=i then 0 else (codigoCentradoF2 R.val i j)^2
  have hp (R : Rect m n) : Energia R.val=∑ i, ∑ j, p i j R := by
    unfold Energia
    apply sum_congr rfl; intro i _
    rw [←sum_erase_add _ _ (mem_univ i)]
    simp only [p,if_pos rfl,add_zero]
    apply sum_congr rfl; intro j hj
    simp only [if_neg (ne_of_mem_erase hj),codigoCentradoF2]
  simp_rw [hp]
  simp only [cov_suma_izq]
  simp only [cov_suma_der]
  let U := 9*(n:ℝ)^2
  let B := C*(n:ℝ)*Real.sqrt n
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hquad (i j : Fin n) : mediaRect (fun R => (p i j R)^2) ≤ U := by
    by_cases he : j=i
    · simp only [p,if_pos he,zero_pow (by decide : 2≠0),mediaRect_constF2 hs.le]; exact hU
    · have h4 := (cuarto_codigo_uniforme i j (Ne.symm he) hm hs).2.2
      rw [media_subtipo] at h4
      simpa only [p,if_neg he,←pow_mul,codigoCentradoF2,mediaRect] using h4
  let X (i j k l : Fin n) := covRectFisicaF2 (p i j) (p k l)
  have hrough (i j k l : Fin n) : X i j k l ≤ U := cov_le_segundos _ _ hs.le (hquad i j) (hquad k l)
  have hzero (f : Rect m n → ℝ) : covRectFisicaF2 (fun _ => 0) f=0 ∧ covRectFisicaF2 f (fun _ => 0)=0 := by
    simp only [covRectFisicaF2,mediaRect_constF2 hs.le,sub_self,zero_mul,mul_zero,and_self]
  have hdis (i j k l : Fin n) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) : X i j k l ≤ B := by
    by_cases hij : j=i
    · simp only [X,p,if_pos hij]; exact (hzero _).1.le.trans hB
    by_cases hkl : l=k
    · simp only [X,p,if_pos hkl]; exact (hzero _).2.le.trans hB
    by_cases hm2 : 2 ≤ m
    · simpa only [X,p,if_neg hij,if_neg hkl,B] using
        (le_abs_self _).trans (h n m (by omega) hm2 hmc i j k l (Ne.symm hij) (Ne.symm hkl) hik hil hjk hjl)
    obtain rfl : m=1 := by omega
    dsimp only [X,p]
    simp only [if_neg hij,if_neg hkl,codigoCentradoF2,codigo_una_fila _ (Ne.symm hij),
      codigo_una_fila _ (Ne.symm hkl),covRectFisicaF2,mediaRect_constF2 hs.le,sub_self,mul_zero]
    exact hB
  have h1 : (1:ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  change (∑ i, ∑ j, ∑ k, ∑ l, X i j k l) ≤ _
  refine (sumar_pares hU hB X hrough hdis).trans ?_
  dsimp only [B,U]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n:ℝ)^5 by positivity)]

end Erdos725.Articulo2
