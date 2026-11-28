import Erdos725Articulo2.ErrorCubicoF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

def admisibleF2 (S : Fin m → Equiv.Perm (Fin n)) (i : Fin n) (A : Finset (Fin n)) :=
  A ⊆ univ.filter (Residual S i)

noncomputable def masaSitioF2 (S : Fin m → Equiv.Perm (Fin n)) (i : Fin n) (A : Finset (Fin n)) :=
  probMascara S (univ.filter (fun π => π i ∈ A))

noncomputable def masaDosF2 (S : Fin m → Equiv.Perm (Fin n)) (i : Fin n) (A : Finset (Fin n))
    (j : Fin n) (B : Finset (Fin n)) :=
  probMascara S (univ.filter (fun π => π i ∈ A ∧ π j ∈ B))

noncomputable def covSitiosF2 (S : Fin m → Equiv.Perm (Fin n)) (i : Fin n) (A : Finset (Fin n))
    (j : Fin n) (B : Finset (Fin n)) :=
  masaDosF2 S i A j B - masaSitioF2 S i A * masaSitioF2 S j B

private theorem hsize {S : Fin m → Equiv.Perm (Fin n)} (hS : EsLatino S) (hm : m < n)
    {i : Fin n} {A : Finset (Fin n)} (h : admisibleF2 S i A) : (A.card : ℝ) ≤ (n : ℝ)-m := by
  rw [← Nat.cast_sub hm.le]
  exact_mod_cast (card_le_card h).trans_eq (residual_fila hS i)

private theorem modelo_un_sitio {S : Fin m → Equiv.Perm (Fin n)} (hS : EsLatino S) (hm : m < n)
    {u : ℝ} (hu : 0 ≤ u) (hU : ControlCasillas S ((n : ℝ)-m) u)
    {i : Fin n} {A : Finset (Fin n)} (hA : admisibleF2 S i A) :
    |masaSitioF2 S i A - A.card/((n : ℝ)-m)| ≤ u := by
  let d := (n:ℝ)-m
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hm)
  rw [masaSitioF2,masa_un_sitio]
  change |(∑ v ∈ A, una S i v) - A.card/d| ≤ u
  rw [show (A.card:ℝ)/d = ∑ _ ∈ A, 1/d by simp [div_eq_mul_inv],← sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ A, |una S i v-1/d| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ A, u/d := sum_le_sum fun v hv => hU.1 i v (mem_filter.mp (hA hv)).2
    _ = A.card*(u/d) := by simp [nsmul_eq_mul]
    _ ≤ d*(u/d) := mul_le_mul_of_nonneg_right (hsize hS hm hA) (div_nonneg hu hd.le)
    _ = _ := by field_simp

private theorem no_colision {S : Fin m → Equiv.Perm (Fin n)} {i j : Fin n} (hij : i ≠ j) (v : Fin n) :
    dos S i v j v = 0 := by
  unfold dos
  have he : ((Emparejamientos (Residual S)).filter fun π => π i = v ∧ π j = v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro π hπ
    obtain ⟨hi,hj⟩ := (mem_filter.mp hπ).2
    exact hij (π.injective (hi.trans hj.symm))
  rw [he]
  simp

private theorem modelo_dos_sitios {S : Fin m → Equiv.Perm (Fin n)} (hS : EsLatino S) (hm : m < n)
    {u : ℝ} (hu : 0 ≤ u) (hU : ControlCasillas S ((n : ℝ)-m) u)
    {i j : Fin n} (hij : i ≠ j) {A B : Finset (Fin n)} (hA : admisibleF2 S i A) (hB : admisibleF2 S j B) :
    let d := (n:ℝ)-m
    |masaDosF2 S i A j B - (A.card/d)*(B.card/d)| ≤ u+1/d := by
  intro d
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hm)
  have ha := hsize hS hm hA
  have hb := hsize hS hm hB
  have hcell (v) (hv : v ∈ A) (w) (hw : w ∈ B) :
      |dos S i v j w-1/d^2| ≤ u/d^2 + (if w=v then 1/d^2 else 0) := by
    by_cases h : w=v
    · subst w
      simp [no_colision hij]
      positivity
    · rw [if_neg h,add_zero]
      exact hU.2 i v j w (mem_filter.mp (hA hv)).2 (mem_filter.mp (hB hw)).2 hij (Ne.symm h)
  have hcol (v : Fin n) : (∑ w ∈ B, if w=v then 1/d^2 else 0) ≤ 1/d^2 := by
    by_cases hv : v ∈ B <;> simp [hv,sq_nonneg]
  have hrow (v) (hv : v ∈ A) :
      |(∑ w ∈ B, dos S i v j w) - B.card*(1/d^2)| ≤ B.card*(u/d^2) + 1/d^2 := by
    rw [show (B.card:ℝ)*(1/d^2) = ∑ _ ∈ B, 1/d^2 by simp [nsmul_eq_mul],← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (hcell v hv)).trans ?_
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
    linarith [hcol v]
  have he : masaDosF2 S i A j B = ∑ v ∈ A, ∑ w ∈ B, dos S i v j w := masa_dos_sitios S A B i j
  have he' : (A.card/d)*(B.card/d) = ∑ _ ∈ A, B.card*(1/d^2) := by simp [nsmul_eq_mul]; ring_nf
  rw [he,he',← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum hrow).trans ?_
  simp only [sum_const,nsmul_eq_mul,mul_add]
  have hab : (A.card : ℝ)*B.card ≤ d*d := mul_le_mul ha hb (Nat.cast_nonneg _) hd.le
  calc
    _ = ((A.card:ℝ)*B.card)*(u/d^2) + A.card*(1/d^2) := by ring
    _ ≤ (d*d)*(u/d^2) + d*(1/d^2) := add_le_add
      (mul_le_mul_of_nonneg_right hab (by positivity)) (mul_le_mul_of_nonneg_right ha (by positivity))
    _ = _ := by field_simp

private theorem producto_marginal {S : Fin m → Equiv.Perm (Fin n)} (hS : EsLatino S) (hm : m < n)
    {u : ℝ} (hu : 0 ≤ u) (hU : ControlCasillas S ((n : ℝ)-m) u)
    {i j : Fin n} {A B : Finset (Fin n)} (hA : admisibleF2 S i A) (hB : admisibleF2 S j B) :
    let d := (n:ℝ)-m
    |masaSitioF2 S i A*masaSitioF2 S j B - (A.card/d)*(B.card/d)| ≤ 2*u := by
  intro d
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hm)
  let a := masaSitioF2 S i A
  let b := masaSitioF2 S j B
  let x := (A.card:ℝ)/d
  let y := (B.card:ℝ)/d
  have ha : |a| ≤ 1 := (abs_of_nonneg (rango_prob _ _).1).trans_le (rango_prob _ _).2
  have hy : |y| ≤ 1 := (abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hd.le)).trans_le
    ((div_le_one hd).mpr (hsize hS hm hB))
  have hab : |a-x| ≤ u := modelo_un_sitio hS hm hu hU hA
  have hbb : |b-y| ≤ u := modelo_un_sitio hS hm hu hU hB
  change |a*b-x*y| ≤ _
  rw [show a*b-x*y = a*(b-y)+(a-x)*y by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul ha hbb (abs_nonneg _) (by norm_num),
    mul_le_mul hab hy (abs_nonneg _) hu]

/-- Covarianza de dos sitios distintos, incluyendo celdas con el mismo símbolo. -/
theorem cov_sitios_distintosF2 {S : Fin m → Equiv.Perm (Fin n)} (hS : EsLatino S) (hm : m < n)
    {u : ℝ} (hu : 0 ≤ u) (hU : ControlCasillas S ((n:ℝ)-m) u)
    {i j : Fin n} (hij : i ≠ j) {A B : Finset (Fin n)} (hA : admisibleF2 S i A) (hB : admisibleF2 S j B) :
    |covSitiosF2 S i A j B| ≤ 3*u+1/((n:ℝ)-m) := by
  let x := (A.card/((n:ℝ)-m))*(B.card/((n:ℝ)-m))
  have h1 : |masaDosF2 S i A j B-x| ≤ u+1/((n:ℝ)-m) := modelo_dos_sitios hS hm hu hU hij hA hB
  have h2 : |masaSitioF2 S i A * masaSitioF2 S j B-x| ≤ 2*u := producto_marginal hS hm hu hU hA hB
  unfold covSitiosF2
  have ht := abs_sub_le (masaDosF2 S i A j B) x (masaSitioF2 S i A*masaSitioF2 S j B)
  rw [abs_sub_comm x] at ht
  linarith

/-- Cuando ambos sucesos miran la misma celda, el término principal contiene A∩B. -/
theorem cov_mismo_sitioF2 {S : Fin m → Equiv.Perm (Fin n)} (hS : EsLatino S) (hm : m < n)
    {u : ℝ} (hu : 0 ≤ u) (hU : ControlCasillas S ((n:ℝ)-m) u)
    {i : Fin n} {A B : Finset (Fin n)} (hA : admisibleF2 S i A) (hB : admisibleF2 S i B) :
    let d := (n:ℝ)-m
    |covSitiosF2 S i A i B - (((A∩B).card:ℝ)/d - (A.card/d)*(B.card/d))| ≤ 3*u := by
  intro d
  have hAB : admisibleF2 S i (A∩B) := fun v hv => hA (mem_inter.mp hv).1
  have h1 := modelo_un_sitio hS hm hu hU hAB
  have h2 := producto_marginal hS hm hu hU hA hB
  have he : masaDosF2 S i A i B = masaSitioF2 S i (A∩B) := by simp [masaDosF2,masaSitioF2]
  rw [covSitiosF2,he,show masaSitioF2 S i (A∩B)-masaSitioF2 S i A*masaSitioF2 S i B -
      ((A∩B).card/d - (A.card/d)*(B.card/d)) =
      (masaSitioF2 S i (A∩B) - (A∩B).card/d) -
      (masaSitioF2 S i A*masaSitioF2 S i B-(A.card/d)*(B.card/d)) by ring]
  apply (abs_sub _ _).trans
  linarith

end Erdos725.Articulo2
