import Erdos725Articulo1.UmbralCasillas
import Erdos725Articulo1.CasillasPorInsercion

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

/-- Intersección de tres columnas etiquetadas de un rectángulo de filas permutadas. -/
def tripleColumnas (R : Fin m → Equiv.Perm (Fin n)) (i j k : Fin n) : ℕ :=
  ((Simbolos R i ∩ Simbolos R j) ∩ Simbolos R k).card

private theorem triple_perm (R : Fin m → Equiv.Perm (Fin n)) (i j k : Fin n) :
    tripleColumnas R j k i = tripleColumnas R i j k := by
  simp only [tripleColumnas, inter_assoc, inter_comm]

/-- Símbolos cuyos dos apoyos ya están presentes y cuyo tercer sitio queda libre. -/
def candidatosTriple (S : Fin m → Equiv.Perm (Fin n)) (i j k : Fin n) :=
  (Simbolos S j ∩ Simbolos S k) \ Simbolos S i

theorem card_candidatosTriple (S : Fin m → Equiv.Perm (Fin n)) (i j k : Fin n) :
    (candidatosTriple S i j k).card + tripleColumnas S i j k = Codigo S j k := by
  rw [← triple_perm S i j k]
  exact card_sdiff_add_card_inter _ _

def indicadorTriple (R : Fin m → Equiv.Perm (Fin n)) (r : Fin m) (i j k : Fin n) : ℝ :=
  if R r i ∈ Simbolos R j ∩ Simbolos R k then 1 else 0

def incrementoTriple (R : Fin m → Equiv.Perm (Fin n)) (r : Fin m) (i j k : Fin n) : ℝ :=
  indicadorTriple R r i j k + indicadorTriple R r j k i + indicadorTriple R r k i j

theorem indicadorTriple_borrado {R : Fin (m+1) → Equiv.Perm (Fin n)} (hR : EsLatino R)
    (r : Fin (m+1)) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) :
    indicadorTriple R r i j k =
      if R r i ∈ candidatosTriple (r.removeNth R) i j k then 1 else 0 := by
  simp [indicadorTriple, candidatosTriple, simbolos_borrar hR, (R r).injective.ne hij,
    (R r).injective.ne hik]

private theorem card_erase_real (A : Finset (Fin n)) (v : Fin n) :
    ((A.erase v).card : ℝ) = A.card - (if v ∈ A then 1 else 0) := by
  by_cases h : v ∈ A
  · have h1 : 1 ≤ A.card := card_pos.mpr ⟨v,h⟩
    simp [h, card_erase_of_mem, Nat.cast_sub h1]
  · simp [h]

/-- Identidad de inserción/borrado, con los tres símbolos distintos de la fila. -/
theorem diferencia_triple {R : Fin (m+1) → Equiv.Perm (Fin n)} (hR : EsLatino R)
    (r : Fin (m+1)) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (tripleColumnas R i j k : ℝ) - tripleColumnas (r.removeNth R) i j k =
      incrementoTriple R r i j k := by
  let A := Simbolos R i
  let B := Simbolos R j
  let C := Simbolos R k
  let x := R r i
  let y := R r j
  let z := R r k
  have hx : x ∈ A := mem_image_of_mem _ (mem_univ r)
  have hy : y ∈ B := mem_image_of_mem _ (mem_univ r)
  have hz : z ∈ C := mem_image_of_mem _ (mem_univ r)
  have hxy : x ≠ y := (R r).injective.ne hij
  have hyz : y ≠ z := (R r).injective.ne hjk
  have hxz : x ≠ z := (R r).injective.ne hik
  have he : (A.erase x ∩ B.erase y) ∩ C.erase z = ((((A ∩ B) ∩ C).erase x).erase y).erase z := by
    ext s
    simp only [mem_inter, mem_erase]
    tauto
  unfold tripleColumnas
  rw [simbolos_borrar hR, simbolos_borrar hR, simbolos_borrar hR]
  change (((A ∩ B) ∩ C).card : ℝ) - ((A.erase x ∩ B.erase y) ∩ C.erase z).card =
    (if x ∈ B ∩ C then 1 else 0) + (if y ∈ C ∩ A then 1 else 0) + (if z ∈ A ∩ B then 1 else 0)
  rw [he, card_erase_real, card_erase_real, card_erase_real]
  simp only [mem_erase, mem_inter, hx, hy, hz, true_and, and_true]
  simp [Ne.symm hxy, Ne.symm hxz, Ne.symm hyz, and_comm]
  ring

theorem suma_indicadorTriple {R : Fin m → Equiv.Perm (Fin n)} (hR : EsLatino R) (i j k : Fin n) :
    ∑ r, indicadorTriple R r i j k = (tripleColumnas R i j k : ℝ) := by
  have he : (∑ s ∈ Simbolos R i, if s ∈ Simbolos R j ∩ Simbolos R k then (1 : ℝ) else 0) =
      ∑ r, indicadorTriple R r i j k := sum_image (fun _ _ _ _ h => colLi_inyectiva hR i h)
  rw [← he]
  have hset : (Simbolos R i ∩ Simbolos R j) ∩ Simbolos R k =
      (Simbolos R i).filter (· ∈ Simbolos R j ∩ Simbolos R k) := by
    ext s
    simp
  rw [tripleColumnas, hset, card_filter]
  push_cast
  rfl

theorem suma_incrementoTriple {R : Fin m → Equiv.Perm (Fin n)} (hR : EsLatino R) (i j k : Fin n) :
    ∑ r, incrementoTriple R r i j k = 3 * (tripleColumnas R i j k : ℝ) := by
  simp only [incrementoTriple, sum_add_distrib, suma_indicadorTriple hR]
  rw [triple_perm R j k i, triple_perm R i j k]
  ring

theorem suma_triple_borrado {R : Fin (m+1) → Equiv.Perm (Fin n)} (hR : EsLatino R)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∑ r : Fin (m+1), (tripleColumnas (r.removeNth R) i j k : ℝ) =
      ((m : ℝ) - 2) * tripleColumnas R i j k := by
  have he (r) := sub_eq_iff_eq_add.mp (diferencia_triple hR r hij hjk hik)
  have h (r : Fin (m+1)) : (tripleColumnas (r.removeNth R) i j k : ℝ) =
      tripleColumnas R i j k - incrementoTriple R r i j k := by linarith [he r]
  simp_rw [h, sum_sub_distrib, suma_incrementoTriple hR]
  simp [nsmul_eq_mul]
  ring

/-- Con menos de tres filas ningún símbolo puede ocupar las tres columnas. -/
theorem triple_cero_de_altura_menor {R : Fin m → Equiv.Perm (Fin n)} (hm : m ≤ 2)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    tripleColumnas R i j k = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨⟨hv₁,hv₂⟩,hv₃⟩ := (show (v ∈ Simbolos R i ∧ v ∈ Simbolos R j) ∧ v ∈ Simbolos R k by
    simpa only [mem_inter] using hv)
  obtain ⟨a, ha⟩ := (simbolos_iff_rango ..).mp hv₁
  obtain ⟨b, hb⟩ := (simbolos_iff_rango ..).mp hv₂
  obtain ⟨c, hc⟩ := (simbolos_iff_rango ..).mp hv₃
  have hab : a ≠ b := by rintro rfl; exact hij ((R a).injective (ha.trans hb.symm))
  have hbc : b ≠ c := by rintro rfl; exact hjk ((R b).injective (hb.trans hc.symm))
  have hac : a ≠ c := by rintro rfl; exact hik ((R a).injective (ha.trans hc.symm))
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
  omega

/-- Probabilidad bajo la ley uniforme sobre las reposiciones de la fila concreta. -/
noncomputable def probTriple (S : Fin m → Equiv.Perm (Fin n)) (i j k : Fin n) : ℝ :=
  probMascara S (univ.filter fun π => π i ∈ candidatosTriple S i j k)

theorem media_indicadorTriple (R : Rect (m+1) n) (r : Fin (m+1)) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) :
    prom (borrar r) (fun T => indicadorTriple T.val r i j k) R =
      probTriple (borrar r R) i j k := by
  unfold probTriple
  rw [← prom_indicador]
  unfold prom
  congr 1
  apply sum_congr rfl
  intro S hS
  have he : borrar r S = borrar r R := (mem_filter.mp hS).2
  dsimp only
  rw [indicadorTriple_borrado (mem_filter.mp S.property).2 r hij hik]
  change (if _ ∈ candidatosTriple (borrar r S) i j k then _ else _) = _
  rw [he]
  simp

private theorem candidatos_residuales (S : Fin m → Equiv.Perm (Fin n)) (i j k : Fin n) :
    candidatosTriple S i j k ⊆ univ.filter (Residual S i) := fun v hv =>
  mem_filter.mpr ⟨mem_univ v,(residual_iff_no_usado _ _).mpr (mem_sdiff.mp hv).2⟩

/-- Error de un sitio para el conjunto exacto de símbolos que completan el triple. -/
theorem probTriple_de_control (S : Fin m → Equiv.Perm (Fin n)) (hS : EsLatino S)
    (i j k : Fin n) (hm : m < n) {u : ℝ} (hu : 0 ≤ u)
    (h : ControlCasillas S ((n : ℝ)-m) u) :
    |probTriple S i j k - (candidatosTriple S i j k).card / ((n : ℝ)-m)| ≤ u := by
  let A := candidatosTriple S i j k
  let d : ℝ := (n : ℝ)-m
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hm)
  have hsize : (A.card : ℝ) ≤ d := by
    dsimp [d]
    rw [← Nat.cast_sub hm.le]
    exact_mod_cast (card_le_card (candidatos_residuales S i j k)).trans_eq (residual_fila hS i)
  have he : probTriple S i j k = ∑ v ∈ A, una S i v := masa_un_sitio S A i
  rw [he]
  change |(∑ v ∈ A, una S i v) - A.card / d| ≤ u
  rw [show (A.card : ℝ) / d = ∑ _ ∈ A, (1/d) by simp [div_eq_mul_inv], ← sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ A, |una S i v - 1/d| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ A, u/d := sum_le_sum fun v hv =>
      h.1 i v ((residual_iff_no_usado _ _).mpr (mem_sdiff.mp hv).2)
    _ = A.card * (u/d) := by simp [nsmul_eq_mul]
    _ ≤ d * (u/d) := mul_le_mul_of_nonneg_right hsize (div_nonneg hu hd.le)
    _ = u := by field_simp

def tresCodigos (R : Fin m → Equiv.Perm (Fin n)) (i j k : Fin n) : ℝ :=
  (Codigo R i j : ℝ) + Codigo R j k + Codigo R k i

noncomputable def thetaTriple (R : Rect (m+1) n) (r : Fin (m+1)) (i j k : Fin n) : ℝ :=
  let S := borrar r R
  probTriple S i j k + probTriple S j k i + probTriple S k i j -
    (tresCodigos S i j k - 3 * tripleColumnas S i j k) / ((n : ℝ)-m)

private theorem candidatos_suman (S : Fin m → Equiv.Perm (Fin n)) (i j k : Fin n) :
    ((candidatosTriple S i j k).card : ℝ) + (candidatosTriple S j k i).card +
      (candidatosTriple S k i j).card = tresCodigos S i j k - 3 * tripleColumnas S i j k := by
  have h (a b c : Fin n) : ((candidatosTriple S a b c).card : ℝ) + tripleColumnas S a b c =
      Codigo S b c := by exact_mod_cast card_candidatosTriple S a b c
  have h1 := h i j k
  have h2 := h j k i
  have h3 := h k i j
  rw [triple_perm S j k i, triple_perm S i j k] at h3
  rw [triple_perm S i j k] at h2
  unfold tresCodigos
  linarith

theorem thetaTriple_de_control (R : Rect (m+1) n) (r : Fin (m+1)) (i j k : Fin n)
    (hm : m < n) {u : ℝ} (hu : 0 ≤ u) (hh : ControlCasillas (borrar r R) ((n : ℝ)-m) u) :
    |thetaTriple R r i j k| ≤ 3*u := by
  let S := borrar r R
  have hS : EsLatino S := ((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1
  let e (a b c : Fin n) := probTriple S a b c - (candidatosTriple S a b c).card / ((n : ℝ)-m)
  have h (a b c) : |e a b c| ≤ u := probTriple_de_control S hS a b c hm hu hh
  have he : thetaTriple R r i j k = e i j k + e j k i + e k i j := by
    unfold thetaTriple e
    dsimp only
    rw [← candidatos_suman]
    change _ = (probTriple (borrar r R) i j k - _) + _ + _
    dsimp [S]
    ring
  rw [he]
  linarith [abs_add_le (e i j k + e j k i) (e k i j), abs_add_le (e i j k) (e j k i),
    h i j k,h j k i,h k i j]

/-- Control uniforme en el suceso bueno obtenido del teorema de casillas del artículo 1. -/
theorem thetaTriple_bueno {c : ℝ} (hc0 : 0 < c) (hc : c < 1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → (m : ℝ)+1 ≤ c*n →
      ∀ R : Rect (m+1) n, EsBueno c R.val → ∀ r i j k, |thetaTriple R r i j k| ≤ C/n := by
  obtain ⟨N,C,hC,ha⟩ := control_casillas_bueno casillas_por_insercion hc0 hc
  refine ⟨N, 3*C, by positivity, ?_⟩
  intro n m hN hm R hR r i j k
  have hmn : m < n := by
    have h1 : c*(n : ℝ) ≤ n := by nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) (Nat.cast_nonneg n)]
    exact_mod_cast (show (m : ℝ) < n by linarith)
  exact (thetaTriple_de_control R r i j k hmn (div_nonneg hC (Nat.cast_nonneg n))
    (ha n m hN hm R hR r)).trans_eq (by ring)

private theorem suma_codigo_borrado (R : Rect (m+1) n) {i j : Fin n} (hij : i ≠ j) :
    ∑ r, (Codigo (borrar r R) i j : ℝ) = ((m : ℝ)-1)*Codigo R.val i j := by
  have ha := suma_ancho R i j hij
  simp only [ancho, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at ha
  linarith

theorem suma_tresCodigos_borrado (R : Rect (m+1) n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∑ r, tresCodigos (borrar r R) i j k = ((m : ℝ)-1)*tresCodigos R.val i j k := by
  simp only [tresCodigos, sum_add_distrib, suma_codigo_borrado R hij,
    suma_codigo_borrado R hjk, suma_codigo_borrado R hik.symm]
  ring

theorem media_incrementoTriple (R : Rect (m+1) n) (r : Fin (m+1)) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    prom (borrar r) (fun T => incrementoTriple T.val r i j k) R =
      (tresCodigos (borrar r R) i j k - 3 * tripleColumnas (borrar r R) i j k) / ((n : ℝ)-m) +
        thetaTriple R r i j k := by
  unfold thetaTriple
  dsimp only
  rw [← media_indicadorTriple R r hij hik, ← media_indicadorTriple R r hjk hij.symm,
    ← media_indicadorTriple R r hik.symm hjk.symm]
  simp only [incrementoTriple, prom, sum_add_distrib, add_div]
  ring

/-- Regresión del triple para la reposición uniforme de una fila. La altura original es m+1. -/
theorem regresion_triple (R : Rect (m+1) n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hm : m < n) :
    (∑ r, (incrementoTriple R.val r i j k -
      prom (borrar r) (fun T => incrementoTriple T.val r i j k) R)) / ((m : ℝ)+1) =
      (3*((n : ℝ)-2)/(((m : ℝ)+1)*((n : ℝ)-m))) * tripleColumnas R.val i j k -
      (((m : ℝ)-1)/(((m : ℝ)+1)*((n : ℝ)-m))) * tresCodigos R.val i j k -
      (∑ r, thetaTriple R r i j k) / ((m : ℝ)+1) := by
  have hr := (mem_filter.mp R.property).2
  have hsum := suma_triple_borrado hr hij hjk hik
  change (∑ r, (tripleColumnas (borrar r R) i j k : ℝ)) = _ at hsum
  have hd : (n : ℝ)-m ≠ 0 := (sub_pos.mpr (by exact_mod_cast hm)).ne'
  have hM : (m : ℝ)+1 ≠ 0 := by positivity
  simp only [media_incrementoTriple R _ hij hjk hik, sum_sub_distrib, suma_incrementoTriple hr,
    sum_add_distrib, ← sum_div, ← mul_sum, suma_tresCodigos_borrado R hij hjk hik, hsum]
  field_simp [hd,hM]
  ring

end Erdos725.Articulo2
