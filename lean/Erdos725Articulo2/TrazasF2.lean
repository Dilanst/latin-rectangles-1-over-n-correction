import Erdos725Articulo1.AplicacionesLi

open Finset Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2

variable {m n : ℕ}

/-- El codegrado con el centrado de la matriz física [momentos.tex, 13]. -/
noncomputable def codigoCentradoF2 (R : Fin m → Equiv.Perm (Fin n)) (i j : Fin n) : ℝ :=
  (Codigo R i j : ℝ) - (m : ℝ)^2 / n

/-- Producto de los tres codegrados centrados de un recorrido cerrado. -/
noncomputable def productoCiclicoF2 (R : Fin m → Equiv.Perm (Fin n)) (i j l : Fin n) : ℝ :=
  codigoCentradoF2 R i j * codigoCentradoF2 R j l * codigoCentradoF2 R l i

/-- Suma sobre ternas ordenadas de columnas distintas, como en (traza3). -/
noncomputable def sumaCiclicaF2 (R : Fin m → Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, productoCiclicoF2 R i j l

/-- Descomposición del cubo de una matriz simétrica con diagonal constante,
según el número de índices iguales. -/
private theorem traza_cubica_diagonal_constante (T : Matrix (Fin n) (Fin n) ℝ)
    (a : ℝ) (hdiag : ∀ i, T i i = a) (hs : ∀ i j, T j i = T i j) :
    (T^3).trace = n * a^3 + 3*a * (∑ i, ∑ j ∈ univ.erase i, T i j ^ 2) +
      ∑ i, ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, T i j * T j l * T l i := by
  let w (i j l : Fin n) := T i j * T j l * T l i
  have h1 (i : Fin n) : (∑ l, w i i l) = a^3 + a * ∑ l ∈ univ.erase i, T i l ^ 2 := by
    rw [← sum_erase_add _ _ (mem_univ i), mul_sum]
    have he (l : Fin n) : w i i l = a * T i l ^ 2 := by dsimp [w]; rw [hdiag, hs i l]; ring
    simp only [he, hdiag]
    ring
  have h2 (i j : Fin n) (hj : j ∈ univ.erase i) :
      (∑ l, w i j l) = 2*a * T i j ^ 2 + ∑ l ∈ (univ.erase i).erase j, w i j l := by
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ hj]
    dsimp [w]
    rw [hdiag i, hdiag j, hs i j]
    ring
  have hrow (i : Fin n) : (∑ j, ∑ l, w i j l) = a^3 +
      3*a * (∑ j ∈ univ.erase i, T i j^2) +
      ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, w i j l := by
    rw [← sum_erase_add _ _ (mem_univ i), h1, sum_congr rfl (h2 i), sum_add_distrib, ← mul_sum]
    ring
  calc
    _ = ∑ i, ∑ j, ∑ l, w i j l := by
      simp only [show T^3 = T * (T*T) by rw [← sq, ← pow_succ'], Matrix.trace, diag_apply,
        Matrix.mul_apply, mul_sum, w, mul_assoc]
    _ = _ := by simp only [hrow, sum_add_distrib, ← mul_sum, sum_const, card_univ,
                             Fintype.card_fin, nsmul_eq_mul, w]

/-- Identidad física de la traza cúbica [momentos_b.tex, 95–105]. -/
theorem traza_gram_cubica {R : Fin m → Equiv.Perm (Fin n)} (hR : EsLatino R) (hm : m < n) :
    (((Centrada R)ᵀ * Centrada R)^3).trace =
      Razon m n ^ 3 / (n : ℝ)^2 +
      (3 * Razon m n / n) * (Energia R / ((n : ℝ)-m)^4) +
      sumaCiclicaF2 R / ((n : ℝ)-m)^6 := by
  let b := Centrada R
  let T := b * bᵀ
  let d := (n : ℝ) - m
  have hs : Tᵀ = T := by simp [T]
  have hEntry (i j : Fin n) : T i j = codigoCentradoF2 R i j / d^2 := gram_codigo hR hm i j
  have hF : (∑ i, ∑ j ∈ univ.erase i, T i j ^ 2) = Energia R / d^4 := by
    simp only [hEntry, div_pow, ← pow_mul, Energia, codigoCentradoF2, sum_div]
  have hW : (∑ i, ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, T i j * T j l * T l i) =
      sumaCiclicaF2 R / d^6 := by
    simp only [sumaCiclicaF2, productoCiclicoF2, sum_div, hEntry, div_mul_div_comm, ← pow_add]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  calc
    _ = (bᵀ * ((b * bᵀ) * (b * bᵀ) * b)).trace := by simp [b, pow_succ, Matrix.mul_assoc]
    _ = (((b * bᵀ) * (b * bᵀ) * b) * bᵀ).trace := Matrix.trace_mul_comm _ _
    _ = (T^3).trace := by simp [T, pow_succ, Matrix.mul_assoc]
    _ = _ := by
      rw [traza_cubica_diagonal_constante T (Razon m n / n) (gram_diagonal hR hm)
        (fun i j => congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => N i j) hs), hF, hW]
      dsimp [d]
      field_simp

/-- La ley uniforme de rectángulos es invariante al renombrar las tres columnas. -/
theorem media_productoCiclico_permutar (e : Equiv.Perm (Fin n)) (i j l : Fin n) :
    mediaLat m n (fun R => productoCiclicoF2 R (e i) (e j) (e l)) =
    mediaLat m n (fun R => productoCiclicoF2 R i j l) := by
  unfold mediaLat
  congr 1
  have h : (∑ R : ↥(Lat m n), productoCiclicoF2 R.val (e i) (e j) (e l)) =
      ∑ R : ↥(Lat m n), productoCiclicoF2 R.val i j l :=
    Equiv.sum_comp (permutarColumnas e (m := m)) (fun R => productoCiclicoF2 R.val i j l)
  exact ((sum_coe_sort (Lat m n) (fun R => productoCiclicoF2 R (e i) (e j) (e l))).symm.trans h).trans
    (sum_coe_sort (Lat m n) (fun R => productoCiclicoF2 R i j l))

private theorem existe_perm_terna (i j l I J K : Fin n) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) :
    ∃ e : Equiv.Perm (Fin n), e i = I ∧ e j = J ∧ e l = K := by
  let e := Equiv.swap i I
  have hei : e i = I := Equiv.swap_apply_left _ _
  let f := e.trans (Equiv.swap (e j) J)
  have hfi : f i = I := by
    change Equiv.swap (e j) J (e i) = I
    rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne hij) (hei ▸ hIJ), hei]
  have hfj : f j = J := Equiv.swap_apply_left _ _
  refine ⟨f.trans (Equiv.swap (f l) K), ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (f l) K (f i) = I
    rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne hil) (hfi ▸ hIK), hfi]
  · change Equiv.swap (f l) K (f j) = J
    rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne hjl) (hfj ▸ hJK), hfj]

/-- Multiplicidad exacta de un momento cíclico fijo [momentos_b.tex, 105–106]. -/
theorem media_sumaCiclicaF2 (I J K : Fin n) (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) :
    mediaLat m n sumaCiclicaF2 = (n : ℝ) * (n-1 : ℕ) * (n-2 : ℕ) *
      mediaLat m n (fun R => productoCiclicoF2 R I J K) := by
  let M := mediaLat m n (fun R => productoCiclicoF2 R I J K)
  have hmom (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
      mediaLat m n (fun R => productoCiclicoF2 R i j l) = M := by
    obtain ⟨e, hi, hj, hl⟩ := existe_perm_terna i j l I J K hij hil hjl hIJ hIK hJK
    simpa [hi, hj, hl, M] using (media_productoCiclico_permutar (m := m) e i j l).symm
  have hc (i j : Fin n) (hj : j ∈ univ.erase i) :
      (∑ l ∈ (univ.erase i).erase j, mediaLat m n (fun R => productoCiclicoF2 R i j l)) =
        (n-2 : ℕ) * M := by
    rw [sum_congr rfl (fun l hl => hmom i j l (ne_of_mem_erase hj).symm
      (ne_of_mem_erase (mem_of_mem_erase hl)).symm (ne_of_mem_erase hl).symm)]
    simp [card_erase_of_mem hj, card_erase_of_mem, Nat.sub_sub]
  calc
    _ = ∑ i, ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j,
            mediaLat m n (fun R => productoCiclicoF2 R i j l) := by
      unfold mediaLat sumaCiclicaF2
      rw [sum_comm]
      simp only [sum_div]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
    _ = _ := by
      simp only [sum_congr rfl (hc _), sum_const, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin, nsmul_eq_mul, M]
      ring

/-- Esperanza de (traza3) expresada con tres columnas fijas y distintas. -/
theorem media_traza_gram_cubica (hm : m < n) (I J K : Fin n)
    (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) :
    mediaLat m n (fun R => (((Centrada R)ᵀ * Centrada R)^3).trace) =
      Razon m n ^ 3 / (n : ℝ)^2 +
      (3 * Razon m n / n) * (mediaLat m n Energia / ((n : ℝ)-m)^4) +
      ((n : ℝ) * (n-1 : ℕ) * (n-2 : ℕ) *
        mediaLat m n (fun R => productoCiclicoF2 R I J K)) / ((n : ℝ)-m)^6 := by
  rw [← media_sumaCiclicaF2 I J K hIJ hIK hJK]
  unfold mediaLat
  rw [sum_congr (s₁ := Lat m n) rfl
    (fun R hR => traza_gram_cubica (R := R) (mem_filter.mp hR).2 hm)]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← mul_sum]
  change ((L m n : ℝ) * _ + _ + _) / _ = _
  have hL : (L m n : ℝ) ≠ 0 := by exact_mod_cast (L_pos m n hm.le).ne'
  field_simp

private theorem media_energia_para_traza (hm0 : 1 ≤ m) (hm : m < n) :
    0 ≤ mediaLat m n Energia ∧ mediaLat m n Energia ≤ 3*(n : ℝ)^3 := by
  have hL : 0 < (L m n : ℝ) := by exact_mod_cast L_pos m n hm.le
  have hp : 0 ≤ mediaLat m n Energia := by
    unfold mediaLat Energia
    positivity
  refine ⟨hp, (sq_le_sq₀ hp (by positivity)).mp ?_⟩
  have hCS : (∑ R ∈ Lat m n, Energia R)^2 ≤
      (L m n : ℝ) * ∑ R ∈ Lat m n, Energia R ^ 2 := sq_sum_le_card_mul_sum_sq
  calc
    _ = (∑ R ∈ Lat m n, Energia R)^2 / (L m n : ℝ)^2 := div_pow .. 
    _ ≤ ((L m n : ℝ) * ∑ R ∈ Lat m n, Energia R^2) / (L m n : ℝ)^2 :=
      div_le_div_of_nonneg_right hCS (by positivity)
    _ = mediaLat m n (fun R => Energia R^2) := by unfold mediaLat; field_simp
    _ ≤ 9*(n : ℝ)^6 := segundo_energia_uniforme hm0 hm
    _ = _ := by ring

/-- Primera cota para la traza cúbica [momentos_b.tex, 101, 105–106].
La única hipótesis probabilística local es la cota para un producto cíclico fijo
de la proposición precedente. La energía se controla con el artículo 1. -/
theorem cota_media_traza_gram_cubica (hm0 : 1 ≤ m) (hm : m < n) (I J K : Fin n)
    (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) {M A : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hdens : (n : ℝ) ≤ M*((n : ℝ)-m))
    (hcic : |mediaLat m n (fun R => productoCiclicoF2 R I J K)| ≤ A*n) :
    |mediaLat m n (fun R => (((Centrada R)ᵀ * Centrada R)^3).trace)| ≤
      (M^3 + 9*M^5 + A*M^6) / (n : ℝ)^2 := by
  let d := (n : ℝ) - m
  let g := Razon m n
  let F := mediaLat m n Energia
  let W := mediaLat m n (fun R => productoCiclicoF2 R I J K)
  let t := (n : ℝ) * (n-1 : ℕ) * (n-2 : ℕ)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hm)
  have hg0 : 0 ≤ g := div_nonneg (Nat.cast_nonneg m) hd.le
  have hg : g ≤ M := (div_le_iff₀ hd).mpr ((by exact_mod_cast hm.le : (m:ℝ) ≤ n).trans hdens)
  have hinv : 1/d ≤ M/n := (div_le_div_iff₀ hd hn).mpr (by linarith)
  obtain ⟨hF0, hF⟩ := media_energia_para_traza hm0 hm
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht : t ≤ (n : ℝ)^3 := by
    dsimp [t]
    rw [pow_succ, sq]
    gcongr <;> exact_mod_cast Nat.sub_le _ _
  rw [media_traza_gram_cubica hm I J K hIJ hIK hJK]
  change |g^3/(n:ℝ)^2 + (3*g/n)*(F/d^4) + t*W/d^6| ≤ _
  calc
    _ ≤ |g^3/(n:ℝ)^2| + |(3*g/n)*(F/d^4)| + |t*W/d^6| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ = g^3/(n:ℝ)^2 + (3*g/n)*F*(1/d)^4 + t * |W| * (1/d)^6 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ g^3/(n:ℝ)^2),
        abs_of_nonneg (by dsimp [F]; positivity : 0 ≤ (3*g/n)*(F/d^4)),
        abs_div, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (by positivity : 0 ≤ d^6)]
      ring_nf
    _ ≤ M^3/(n:ℝ)^2 + (3*M/n)*(3*(n:ℝ)^3)*(M/n)^4 +
        (n:ℝ)^3*(A*n)*(M/n)^6 := by
      gcongr
    _ = _ := by field_simp; ring

end Erdos725.Articulo2
