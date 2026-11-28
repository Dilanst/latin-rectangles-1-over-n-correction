import Erdos725Articulo2.Leyes

open Finset Filter Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- El término exponencial de la expansión puntual es menor que la escala del resto medio. -/
private theorem error_una_fila_quinto (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, errorUnaFila a n ≤ 1/(n : ℝ)^5 := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 6
    (show 0 ≤ Real.exp 1 / 8 by positivity)
    (show Real.exp 1 / 8 < 1 by linarith [Real.exp_one_lt_d9])
  have ht := h.const_mul (Real.exp (8*(a:ℝ))/4)
  have hb := ht.eventually (gt_mem_nhds (show (Real.exp (8*(a:ℝ))/4) * 0 < 1 by simp))
  filter_upwards [hb, eventually_ge_atTop 1] with n hn hn1
  have hN : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  apply (le_div_iff₀ (pow_pos hN 5)).mpr
  calc
    _ = (Real.exp (8*(a:ℝ))/4) * ((n:ℝ)^6 * (Real.exp 1/8)^n) := by unfold errorUnaFila; ring
    _ ≤ 1 := hn.le

/-- Se promedia el resto puntual con pesos positivos de masa uno. -/
private theorem resto_medio_fila {ι : Type*} (s : Finset ι) (w f c : ι → ℝ)
    {P y K N ε : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hK : 0 ≤ K) (hN : 0 < N)
    (hr : ∀ i ∈ s, -ε ≤ f i/P - 1 - c i*y ∧
      f i/P - 1 - c i*y ≤ K*(c i+1)/N^5 + ε) :
    |(∑ i ∈ s, w i*f i)/P - 1 - (∑ i ∈ s, w i*c i)*y| ≤
      K*((∑ i ∈ s, w i*c i)+1)/N^5 + ε := by
  have hs : (∑ i ∈ s, w i*(f i/P-1-c i*y)) =
      (∑ i ∈ s, w i*f i)/P - 1 - (∑ i ∈ s, w i*c i)*y := by
    simp only [mul_sub, mul_one, ← mul_assoc, ← mul_div_assoc, sum_sub_distrib,
      ← sum_div, ← sum_mul, hw1]
  have hu : (∑ i ∈ s, w i*(K*(c i+1)/N^5+ε)) =
      K*((∑ i ∈ s, w i*c i)+1)/N^5+ε := by
    have hterm (i : ι) : w i*(K*(c i+1)/N^5+ε) =
        K*(w i*c i)/N^5 + K*w i/N^5 + w i*ε := by ring
    simp only [hterm, sum_add_distrib, ← sum_div, ← mul_sum, ← sum_mul, hw1, one_mul]
    ring
  have hl := sum_le_sum (fun i (hi : i ∈ s) =>
    mul_le_mul_of_nonneg_left (hr i hi).1 (hw i hi))
  have hh := sum_le_sum (fun i (hi : i ∈ s) =>
    mul_le_mul_of_nonneg_left (hr i hi).2 (hw i hi))
  rw [hs, hu] at hh
  rw [hs, ← sum_mul, hw1, one_mul] at hl
  have hc0 : 0 ≤ ∑ i ∈ s, w i*c i := sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hc i hi))
  exact abs_le.mpr ⟨by linarith [show 0 ≤ K*((∑ i ∈ s, w i*c i)+1)/N^5 by positivity], hh⟩

/-- Del primer momento de los ciclos y el resto medio se obtiene la expansión
normalizada para cada ley por separado [apoyo_b.tex, 95–97]. -/
private theorem estimacion_una_ley {N K H y X V x : ℝ}
    (hn : 1 ≤ N) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hy : |N^4*y-1| ≤ K/N) (hx : |X-x| ≤ H/N)
    (hr : |V-1-X*y| ≤ K*(X+1)/N^5 + 1/N^5) :
    |N^4*(V-1)-x| ≤ (K*(|x|+H+1)+1+(|x|+H)*K+H)/N := by
  have hN := lt_of_lt_of_le zero_lt_one hn
  have hHN : H/N ≤ H := div_le_self hH hn
  have hX : |X| ≤ |x|+H := by
    calc
      _ = |X-x+x| := by rw [sub_add_cancel]
      _ ≤ |X-x| + |x| := abs_add_le .. 
      _ ≤ _ := by linarith
  have hX' := (le_abs_self X).trans hX
  have hrepr : N^4*(V-1)-x = N^4*(V-1-X*y)+X*(N^4*y-1)+(X-x) := by ring
  rw [hrepr]
  calc
    _ ≤ |N^4*(V-1-X*y)| + |X*(N^4*y-1)| + |X-x| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ N^4*(K*(|x|+H+1)/N^5+1/N^5) + (|x|+H)*(K/N) + H/N := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ N^4), abs_mul]
      gcongr
      apply hr.trans
      gcongr
    _ = _ := by field_simp

private theorem estimacion_cociente {N L U x z C D : ℝ}
    (hn : 1 ≤ N) (hD : 0 ≤ D) (hgrande : 2*(|z|+D) ≤ N)
    (hL : |N^4*(L-1)-x| ≤ C/N) (hU : |N^4*(U-1)-z| ≤ D/N) :
    |N^4*(L/U-1)-(x-z)| ≤ 2*(C+D+|x-z| * (|z|+D))/N := by
  have hN := lt_of_lt_of_le zero_lt_one hn
  have hNU : |N^4*(U-1)| ≤ |z|+D := by
    calc
      _ = |(N^4*(U-1)-z)+z| := by rw [sub_add_cancel]
      _ ≤ |N^4*(U-1)-z| + |z| := abs_add_le .. 
      _ ≤ _ := by linarith [div_le_self hD hn]
  have hpow : N ≤ N^4 := by simpa only [pow_one] using pow_le_pow_right₀ hn (by decide : 1 ≤ 4)
  have hsmall : |U-1| ≤ (|z|+D)/N := by
    rw [le_div_iff₀ hN, mul_comm]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ N^4)] at hNU
    exact (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)).trans hNU
  have hUpos : 1/2 ≤ U := by
    have hb : (|z|+D)/N ≤ 1/2 := (div_le_iff₀ hN).mpr (by linarith)
    linarith [(abs_le.mp (hsmall.trans hb)).1]
  have hU0 : 0 < U := by linarith
  have hrepr : N^4*(L/U-1)-(x-z) =
      ((N^4*(L-1)-x)-(N^4*(U-1)-z)-(x-z)*(U-1))/U := by field_simp; ring
  have hnum : |(N^4*(L-1)-x)-(N^4*(U-1)-z)-(x-z)*(U-1)| ≤
      (C+D+|x-z| * (|z|+D))/N := by
    calc
      _ ≤ |N^4*(L-1)-x| + |N^4*(U-1)-z| + |(x-z)*(U-1)| :=
        (abs_sub ..).trans (add_le_add (abs_sub ..) le_rfl)
      _ ≤ C/N + D/N + |x-z| * ((|z|+D)/N) := by rw [abs_mul]; gcongr
      _ = _ := by ring
  rw [hrepr, abs_div, abs_of_pos hU0, div_le_iff₀ hU0]
  have hnon := (abs_nonneg _).trans hnum
  calc
    _ ≤ (C+D+|x-z| * (|z|+D))/N := hnum
    _ ≤ (C+D+|x-z| * (|z|+D))/N * (2*U) := le_mul_of_one_le_right hnon (by linarith)
    _ = _ := by ring

/-- Una fila añadida a un bloque de altura fija [apoyo_b.tex, 95–99].
Se usan las dos leyes físicas del corte, la expansión uniforme y los momentos
de los ciclos de cuatro. -/
theorem extension_fija_condicional : ObjetivoE := by
  intro hExp hMom a ha
  obtain ⟨K, hK, hExp⟩ := hExp a ha
  obtain ⟨nM, H, hH, hMom⟩ := hMom a ha
  obtain ⟨nE, hE⟩ := eventually_atTop.mp (error_una_fila_quinto a)
  let x := (((a:ℝ)-1)^4 + ((a:ℝ)-1))/4
  let z := ((a:ℝ)-1)^4/4
  let C (v : ℝ) := K*(|v|+H+1)+1+(|v|+H)*K+H
  have hC (v : ℝ) : 0 ≤ C v := by dsimp [C]; positivity
  obtain ⟨nD, hnD⟩ := exists_nat_ge (2*(|z| + C z))
  refine ⟨max (max (128*a) nM) (max nE nD), 2*(C x+C z+|x-z| * (|z|+C z)), by positivity, ?_⟩
  intro n hn
  have h128 : 128*a ≤ n := by omega
  have han : a ≤ n := by omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := lt_of_lt_of_le zero_lt_one hn1
  have hden : 2*(|z| + C z) ≤ n := hnD.trans (by exact_mod_cast (show nD ≤ n by omega))
  obtain ⟨hP, hy, hR⟩ := hExp n h128
  obtain ⟨hML, hMU⟩ := hMom n (by omega)
  let S := soportesRegulares a n
  let c (G : Soporte n) := (ciclosCuatro G : ℝ)
  let f (G : Soporte n) := (evitaSoporte 1 G : ℝ)
  let P := pesoUnaFila a n
  let pU (_G : Soporte n) := 1/(numeroSoportes a n : ℝ)
  let pL (G : Soporte n) := (realizaSoporte a G : ℝ)/(L a n : ℝ)
  have hU (v : Soporte n → ℝ) : (∑ G ∈ S, pU G*v G) = mediaUniforme a v := by
    simp only [pU, ← mul_sum, mediaUniforme, S]
    ring
  have hL (v : Soporte n → ℝ) : (∑ G ∈ S, pL G*v G) = mediaLatina a v := by
    unfold mediaLatina
    rw [sum_div]
    apply sum_congr rfl
    intro G _
    dsimp [pL]
    ring
  obtain ⟨hmU, hmL⟩ := masas_soportes_uno han
  have h1U : ∑ G ∈ S, pU G = 1 := by simpa only [mul_one] using (hU (fun _ => 1)).trans hmU
  have h1L : ∑ G ∈ S, pL G = 1 := by simpa only [mul_one] using (hL (fun _ => 1)).trans hmL
  have hley (p : Soporte n → ℝ) (hp : ∀ G ∈ S, 0 ≤ p G) (hp1 : ∑ G ∈ S, p G = 1)
      (v : ℝ) (hmv : |(∑ G ∈ S, p G*c G)-v| ≤ H/n) :
      |(n:ℝ)^4*((∑ G ∈ S, p G*f G)/P-1)-v| ≤ C v/n := by
    have hr := resto_medio_fila S p f c hp hp1 (fun _ _ => Nat.cast_nonneg _)
      hK hn0 (y := yUnaFila a n) hR
    exact estimacion_una_ley hn1 hK hH hy hmv (hr.trans (add_le_add le_rfl (hE n (by omega))))
  have hlat := hley pL (fun _ _ => by dsimp [pL]; positivity) h1L x (by rw [hL c]; exact hML)
  have huni := hley pU (fun _ _ => by dsimp [pU]; positivity) h1U z (by rw [hU c]; exact hMU)
  rw [hL f] at hlat
  rw [hU f] at huni
  have hQ : Q a 1 n = (mediaLatina a f/P)/(mediaUniforme a f/P) := by
    rw [div_div_div_cancel_right₀ hP.ne']
    exact Q_eq_cociente_medias (by omega)
  rw [hQ, show ((a:ℝ)-1)/4 = x-z by dsimp [x,z]; ring]
  exact estimacion_cociente hn1 (hC z) hden hlat huni

end Erdos725.Articulo2
