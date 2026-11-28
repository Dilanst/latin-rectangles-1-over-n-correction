import Erdos725Articulo2.MatrizIncrementosF2
import Erdos725Articulo2.MixtoPredictorF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila
namespace Erdos725.Articulo2

variable {m n : ℕ}

noncomputable def restoIncrementosF2 (r : Fin (m+1)) (i j k : Fin n) (R T : Rect (m+1) n) :=
  (Zbar R i j-(familiaBorradaF2 r n).centrado i j R)*deltaCodigoF2 j k R T*deltaCodigoF2 k i R T

noncomputable def trianguloFisicoF2 (r : Fin (m+1)) (R T : Rect (m+1) n) (i j k : Fin n) :=
  if i≠j ∧ j≠k ∧ i≠k then restoIncrementosF2 r i j k R T else 0

private theorem entrada_incremento (r : Fin (m+1)) (R : Rect (m+1) n) {i j : Fin n} (hij : i≠j) :
    incidenciaFilaF2 (borrar r R) (R.val r) i j = chi R.val r j i-(m:ℝ)/n := by
  dsimp only [incidenciaFilaF2,incidenciaCentradaF2,submatrix_apply,Matrix.of_apply,id_eq,Ocupada,chi,borrar]
  rw [simbolos_borrar (mem_filter.mp R.property).2]
  simp [(R.val r).injective.ne hij.symm]

private theorem entrada_diagonal (r : Fin (m+1)) (R : Rect (m+1) n) (i : Fin n) :
    incidenciaFilaF2 (borrar r R) (R.val r) i i = -(m:ℝ)/n := by
  dsimp only [incidenciaFilaF2,incidenciaCentradaF2,submatrix_apply,Matrix.of_apply,id_eq,Ocupada,borrar]
  rw [simbolos_borrar (mem_filter.mp R.property).2]
  simp [neg_div]

private theorem entrada_delta (r : Fin (m+1)) (R T : Rect (m+1) n) (hT : borrar r T=borrar r R) (i j : Fin n) :
    let B := incidenciaFilaF2 (borrar r R) (R.val r)
    let C := incidenciaFilaF2 (borrar r R) (T.val r)
    ((B+Bᵀ)-(C+Cᵀ)) i j = deltaCodigoF2 i j R T := by
  dsimp only [Matrix.sub_apply,Matrix.add_apply,Matrix.transpose_apply]
  have he (i j) : incidenciaFilaF2 (borrar r R) (T.val r) i j = incidenciaFilaF2 (borrar r T) (T.val r) i j := by rw [hT]
  simp only [he]
  by_cases h : i=j
  · subst j
    simp only [entrada_diagonal,sub_self,deltaCodigoF2,Zbar,Codigo,inter_self,
      card_simbolos (mem_filter.mp R.property).2,card_simbolos (mem_filter.mp T.property).2]
  · have hr := diferencia_codigo (mem_filter.mp R.property).2 r h
    have ht := diferencia_codigo (mem_filter.mp T.property).2 r h
    change r.removeNth T.val=r.removeNth R.val at hT
    rw [hT] at ht
    simp only [entrada_incremento r R h,entrada_incremento r R (Ne.symm h),entrada_incremento r T h,
      entrada_incremento r T (Ne.symm h),deltaCodigoF2,Zbar]
    linarith

private theorem entrada_salto (r : Fin (m+1)) (R : Rect (m+1) n) {i j : Fin n} (hij : i≠j) (hn : 2≤n) :
    let B := incidenciaFilaF2 (borrar r R) (R.val r)
    Zbar R i j-(familiaBorradaF2 r n).centrado i j R =
      (B+Bᵀ) i j-2*(m:ℝ)/(n*((n:ℝ)-1)) := by
  dsimp only [Matrix.add_apply,Matrix.transpose_apply]
  rw [entrada_incremento r R hij,entrada_incremento r R hij.symm]
  dsimp only [Zbar,centro,FamiliaColumnasF2.centrado,familiaBorradaF2,borrar]
  have h := diferencia_codigo (mem_filter.mp R.property).2 r hij
  have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  linear_combination (norm := (field_simp [(sub_pos.mpr hn').ne']; ring)) h

theorem suma_triangulo_fisicoF2 (r : Fin (m+1)) (R T : Rect (m+1) n)
    (hT : borrar r T=borrar r R) (hmn : m+1<n) (hn2 : 2≤n) :
    let A := incidenciaCentradaF2 (borrar r R)
    |∑ i, ∑ j, ∑ k, trianguloFisicoF2 r R T i j k| ≤
      32*n*Real.sqrt (frob2 (Aᵀ*A))+16*(n:ℝ)^2 := by
  let S := borrar r R
  let A := incidenciaCentradaF2 S
  let B := incidenciaFilaF2 S (R.val r)
  let C := incidenciaFilaF2 S (T.val r)
  let U := B+Bᵀ
  let D := U-(C+Cᵀ)
  let f := trianguloFisicoF2 r R T
  let w (i j k : Fin n) := U i j*D j k*D k i
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hmc : (m:ℝ)≤(n:ℝ)-1 := by
    have hh : (m:ℝ)+1≤n := by exact_mod_cast hmn.le
    linarith
  have hbf : 0≤(m:ℝ)/n := by positivity
  have hrat : 2*m/(n*((n:ℝ)-1)) ≤ 2/n := by
    rw [div_le_div_iff₀ (mul_pos hn0 (sub_pos.mpr hn1)) hn0]
    nlinarith only [mul_le_mul_of_nonneg_right hmc hn0.le]
  have hd (i j : Fin n) : D i j = deltaCodigoF2 i j R T := entrada_delta r R T hT i j
  have hdi (i : Fin n) : D i i=0 := by rw [hd]; simp [deltaCodigoF2,Zbar,Codigo,
    card_simbolos (mem_filter.mp R.property).2,card_simbolos (mem_filter.mp T.property).2]
  have hbd (i j : Fin n) : |D i j| ≤ 2 := by
    by_cases hij : i=j
    · subst j; simp [hdi]
    · rw [hd]; exact cota_salto_en_fibra R T r hT.symm hij
  have hbu (i : Fin n) : |U i i|≤2 := by
    change |incidenciaFilaF2 (borrar r R) (R.val r) i i+incidenciaFilaF2 (borrar r R) (R.val r) i i|≤2
    rw [entrada_diagonal]
    have h : |-(m:ℝ)/n| ≤ 1 := by rw [neg_div,abs_neg,abs_of_nonneg hbf]; exact (div_le_one hn0).mpr (by linarith)
    linarith [abs_add_le (-(m:ℝ)/n) (-(m:ℝ)/n)]
  have hpt (i j k : Fin n) : |f i j k-w i j k| ≤ 8/(n:ℝ)+(if i=j then 8 else 0) := by
    by_cases hij : i=j
    · subst j
      simp [f,trianguloFisicoF2,w,abs_mul]
      have := mul_le_mul (mul_le_mul (hbu i) (hbd i k) (abs_nonneg _) (by norm_num))
        (hbd k i) (abs_nonneg _) (by norm_num)
      linarith [show (0:ℝ) ≤ 8/n by positivity]
    · by_cases hjk : j=k
      · subst k; simp [f,trianguloFisicoF2,w,hij,hdi]; positivity
      by_cases hik : i=k
      · subst k; simp [f,trianguloFisicoF2,w,hij,hdi]; positivity
      have hdif : i≠j ∧ j≠k ∧ i≠k := ⟨hij,hjk,hik⟩
      simp only [f,trianguloFisicoF2,if_pos hdif,if_neg hij,add_zero,restoIncrementosF2,w,← hd]
      rw [entrada_salto r R hij hn2]
      change |(U i j-2*(m:ℝ)/(n*((n:ℝ)-1)))*D j k*D k i-U i j*D j k*D k i|≤_
      rw [show _-_ = -(2*(m:ℝ)/(n*((n:ℝ)-1)))*D j k*D k i by ring,abs_mul,abs_mul,abs_neg,
        abs_of_nonneg (by positivity [sub_nonneg.mpr hn1.le])]
      exact (mul_le_mul (mul_le_mul hrat (hbd j k) (abs_nonneg _) (by positivity)) (hbd k i)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have htr : (U*D*D).trace = ∑ i, ∑ j, ∑ k, w i j k := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,mul_sum,w,mul_assoc]
  have hsum : |(∑ i, ∑ j, ∑ k, f i j k)-(∑ i, ∑ j, ∑ k,w i j k)| ≤ 16*(n:ℝ)^2 := by
    simp only [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ i, ∑ j, ∑ k, (8/(n:ℝ)+(if i=j then 8 else 0) : ℝ) := by
        apply sum_le_sum; intro i _
        apply (abs_sum_le_sum_abs ..).trans
        apply sum_le_sum; intro j _
        apply (abs_sum_le_sum_abs ..).trans
        exact sum_le_sum fun k _ => hpt i j k
      _ = _ := by simp [sum_add_distrib]; field_simp; ring
  change |∑ i, ∑ j, ∑ k, f i j k| ≤ _
  have h := abs_sub_le (∑ i, ∑ j, ∑ k, f i j k) (∑ i, ∑ j, ∑ k, w i j k) 0
  simp only [sub_zero,← htr] at h hsum
  have hb : |(U*D*D).trace| ≤ 32*n*Real.sqrt (frob2 (Aᵀ*A)) :=
    suma_incrementos_trazaF2 S (by omega) (R.val r) (T.val r)
  linarith

end Erdos725.Articulo2
