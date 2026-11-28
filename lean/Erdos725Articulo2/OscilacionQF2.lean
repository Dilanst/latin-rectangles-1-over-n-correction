import Erdos725Articulo2.ProyeccionCubicaF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem cambio_par_rangoF2 (R : Rect (m+1) n) (r : Fin (m+1)) (a b : Fin n) :
    0 ≤ cambioParF2 r a b R ∧ cambioParF2 r a b R ≤ 2 := by
  unfold cambioParF2 chi
  split_ifs <;> norm_num

theorem cambio_triple_rangoF2 (R : Rect (m+1) n) (r : Fin (m+1)) (a b c : Fin n) :
    0 ≤ incrementoTriple R.val r a b c ∧ incrementoTriple R.val r a b c ≤ 3 := by
  unfold incrementoTriple indicadorTriple
  split_ifs <;> norm_num

theorem media_Zbar_ceroF2 (i j : Fin n) (hij : i ≠ j) (hmn : m+1 ≤ n) :
    mediaRect (fun R : Rect (m+1) n => Zbar R i j) = 0 := by
  have hh := media_codigo i j hij hmn
  have hx := mediaRect_constF2 (n := n) hmn (centro m n)
  simp only [mediaRect] at hx
  unfold mediaRect Zbar
  rw [sum_sub_distrib,sub_div,hh,hx]
  simp [centro]

private theorem fraccion_centro {m n : ℕ} (hmn : m+1<n) :
    0 ≤ ((m:ℝ)-centro m n)/((n:ℝ)-m) ∧ ((m:ℝ)-centro m n)/((n:ℝ)-m) ≤ 1 := by
  have hn : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have h1 : (m:ℝ)+2 ≤ n := by exact_mod_cast hmn
  have hd : 0 < (n:ℝ)-m := by linarith
  have he : ((m:ℝ)-centro m n)/((n:ℝ)-m) =
      ((m:ℝ)/((n:ℝ)-1))*(((n:ℝ)-m-2)/((n:ℝ)-m)) := by
    dsimp [centro]; field_simp [(sub_pos.mpr hn).ne', hd.ne']; ring
  rw [he]
  have hA : (m:ℝ)/((n:ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hB0 : 0 ≤ ((n:ℝ)-m-2)/((n:ℝ)-m) := div_nonneg (by linarith) hd.le
  exact ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) hB0,
    mul_le_one₀ hA hB0 ((div_le_one hd).mpr (by linarith))⟩

theorem Q_absolutoF2 (R : Rect (m+1) n) (r : Fin (m+1)) (i j k : Fin n) (hm : m<n) :
    |predictorQF2 (borrar r R) i j k| ≤ 1 := by
  let d := (n:ℝ)-m
  let S := borrar r R
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hm)
  have h (a : Fin n) : 0 ≤ (libres S k a).card/d ∧ (libres S k a).card/d ≤ 1 := by
    have ha := ancho_rango R r k a hm.le
    dsimp only [S]
    rw [ancho_card]
    exact ⟨div_nonneg ha.1 hd.le, (div_le_one hd).mpr ha.2⟩
  have hsub : candidatosTriple S k i j ⊆ libres S k i := fun v hv =>
    mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hv).1).1,(mem_sdiff.mp hv).2⟩
  have hc : (candidatosTriple S k i j).card/d ≤ 1 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) hd.le).trans (h i).2
  have hc0 : 0 ≤ (candidatosTriple S k i j).card/d := div_nonneg (Nat.cast_nonneg _) hd.le
  exact abs_le.mpr ⟨by dsimp only [predictorQF2]; change -1 ≤ _/d - ((libres S k i).card/d)*((libres S k j).card/d)
                       linarith [mul_le_one₀ (h i).2 (h j).1 (h j).2],
    by dsimp only [predictorQF2]; change _/d - ((libres S k i).card/d)*((libres S k j).card/d) ≤ 1
       linarith [mul_nonneg (h i).1 (h j).1]⟩

noncomputable def centroQF2 (m n : ℕ) (t : ℝ) : ℝ :=
  (centro m n - t)/((n:ℝ)-m) - (((m:ℝ)-centro m n)/((n:ℝ)-m))^2

/-- El predictor se compara con una constante usando las variables del rectángulo original. -/
theorem oscilacion_QF2 (R : Rect (m+1) n) (r : Fin (m+1)) (i j k : Fin n)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hmn : m+1<n) (μ : ℝ) :
    |predictorQF2 (borrar r R) i j k - centroQF2 m n μ| ≤
      (|Zbar R i j| + |Zbar R k i| + |Zbar R k j| + |(tripleColumnas R.val i j k:ℝ)-μ| + 9)/((n:ℝ)-m) := by
  let S := borrar r R
  let d := (n:ℝ)-m
  let x := ((m:ℝ)-centro m n)/d
  let y (a : Fin n) := (libres S k a).card/d
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hxy (a : Fin n) (hka : k ≠ a) : |y a-x| ≤ (|Zbar R k a|+2)/d := by
    have he := diferencia_codigo (mem_filter.mp R.property).2 r hka
    change (Codigo R.val k a : ℝ) - Codigo S k a = cambioParF2 r k a R at he
    obtain ⟨hl,hu⟩ := cambio_par_rangoF2 R r k a
    have he' : y a - x = (cambioParF2 r k a R - Zbar R k a)/d := by
      dsimp only [y,x,S]
      rw [ancho_card,← sub_div]
      unfold ancho Zbar
      congr 1
      linarith
    rw [he',abs_div,abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hl]; linarith)
  have hy : |y i| ≤ 1 := by
    dsimp only [y,S]; rw [ancho_card,abs_of_nonneg (div_nonneg (ancho_rango R r k i (by omega)).1 hd.le)]
    exact (div_le_one hd).mpr (ancho_rango R r k i (by omega)).2
  have hx : |x| ≤ 1 := (abs_of_nonneg (fraccion_centro hmn).1).trans_le (fraccion_centro hmn).2
  have hp : |y i*y j-x^2| ≤ (|Zbar R k i|+2)/d + (|Zbar R k j|+2)/d := by
    rw [show y i*y j-x^2 = y i*(y j-x)+(y i-x)*x by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul hy (hxy j hjk.symm) (abs_nonneg _) (by norm_num),
      mul_le_mul (hxy i hik.symm) hx (abs_nonneg _) (by positivity)]
  have hN : ((candidatosTriple S k i j).card:ℝ) + tripleColumnas S i j k = Codigo S i j := by
    have he := card_candidatosTriple S k i j
    have ht : tripleColumnas S k i j = tripleColumnas S i j k := by
      simp only [tripleColumnas,inter_assoc,inter_comm,inter_left_comm]
    rw [ht] at he
    exact_mod_cast he
  have hec := diferencia_codigo (mem_filter.mp R.property).2 r hij
  change (Codigo R.val i j : ℝ)-Codigo S i j = cambioParF2 r i j R at hec
  have het := diferencia_triple (mem_filter.mp R.property).2 r hij hjk hik
  change (tripleColumnas R.val i j k:ℝ)-tripleColumnas S i j k = incrementoTriple R.val r i j k at het
  have hf : |((candidatosTriple S k i j).card:ℝ)/d - (centro m n-μ)/d| ≤
      (|Zbar R i j|+|(tripleColumnas R.val i j k:ℝ)-μ|+5)/d := by
    rw [← sub_div,abs_div,abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    have hb := cambio_par_rangoF2 R r i j
    have ht := cambio_triple_rangoF2 R r i j k
    have hz : Zbar R i j = (Codigo R.val i j:ℝ)-centro m n := rfl
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Zbar R i j), le_abs_self ((tripleColumnas R.val i j k:ℝ)-μ)],
      by linarith [le_abs_self (Zbar R i j),neg_abs_le ((tripleColumnas R.val i j k:ℝ)-μ)]⟩
  change |_/d - y i*y j - ((centro m n-μ)/d-x^2)| ≤ _
  rw [show ((candidatosTriple S k i j).card:ℝ)/d - y i*y j - ((centro m n-μ)/d-x^2) =
    (((candidatosTriple S k i j).card:ℝ)/d - (centro m n-μ)/d) - (y i*y j - x^2) by ring]
  apply (abs_sub _ _).trans
  change _ ≤ (_ + 9)/d
  calc
    _ ≤ _ := add_le_add hf hp
    _ = _ := by ring

/-- Bajo la varianza del triple, la contribución de Q queda acotada para la fila fija. -/
theorem media_Z_QF2 (r : Fin (m+1)) (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hm : 1 ≤ m) (hmn : m+1<n) {V : ℝ}
    (hv : let t := fun R : Rect (m+1) n => (tripleColumnas R.val i j k : ℝ)
          mediaRect (fun R => (t R-mediaRect t)^2) ≤ V*n) :
    |mediaRect (fun R : Rect (m+1) n => Zbar R i j*predictorQF2 (borrar r R) i j k)| ≤
      (14+V)*n/((n:ℝ)-m) := by
  let t (R : Rect (m+1) n) : ℝ := tripleColumnas R.val i j k
  let z (R : Rect (m+1) n) := Zbar R i j
  let b (R : Rect (m+1) n) := Zbar R k i
  let c (R : Rect (m+1) n) := Zbar R k j
  let v (R : Rect (m+1) n) := t R - mediaRect t
  let Q (R : Rect (m+1) n) := predictorQF2 (borrar r R) i j k
  let q := centroQF2 m n (mediaRect t)
  let d := (n:ℝ)-m
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  let P (R : Rect (m+1) n) := 3*(z R)^2 + (b R)^2 + (c R)^2 + (v R)^2 + 9*n
  have hp (R : Rect (m+1) n) : |z R*(Q R-q)| ≤ (1/d)*P R := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_left (oscilacion_QF2 R r i j k hij hjk hik hmn (mediaRect t)) (abs_nonneg (z R))
    apply hh.trans
    change |z R| * ((|z R| + |b R| + |c R| + |v R| + 9)/d) ≤ (1/d)*P R
    rw [← mul_div_assoc, one_div_mul_eq_div]
    apply div_le_div_of_nonneg_right _ hd.le
    have hz : |z R| ≤ n := cota_Zbar R i j hm hmn.le
    dsimp only [P]
    nlinarith [sq_nonneg (|z R| - |b R|), sq_nonneg (|z R| - |c R|), sq_nonneg (|z R| - |v R|),
      sq_abs (z R),sq_abs (b R),sq_abs (c R),sq_abs (v R),sq_nonneg (z R),sq_nonneg (b R),sq_nonneg (c R),sq_nonneg (v R)]
  have hz : mediaRect z = 0 := media_Zbar_ceroF2 i j hij hmn.le
  have hcent : mediaRect (fun R => z R * Q R) = mediaRect (fun R => z R * (Q R-q)) := by
    have h (R) : z R * Q R = z R * (Q R-q) + q*z R := by ring
    simp only [h, mediaRect_sumaF2,mediaRect_escalarF2,hz,mul_zero,add_zero]
  have hbound : mediaRect P ≤ (14+V)*n := by
    simp only [P,mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le]
    change mediaRect (fun R => (v R)^2) ≤ V*n at hv
    have h1 : mediaRect (fun R => (z R)^2) ≤ n := segundo_Zbar_F2 i j hij hm hmn
    have h2 : mediaRect (fun R => (b R)^2) ≤ n := segundo_Zbar_F2 k i hik.symm hm hmn
    have h3 : mediaRect (fun R => (c R)^2) ≤ n := segundo_Zbar_F2 k j hjk.symm hm hmn
    linarith
  change |mediaRect (fun R => z R*Q R)| ≤ _
  rw [hcent]
  have h := (abs_mediaRect_leF2 _).trans (mediaRect_monoF2 hp)
  rw [mediaRect_escalarF2] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 1/d)).trans_eq (by ring))

end Erdos725.Articulo2
