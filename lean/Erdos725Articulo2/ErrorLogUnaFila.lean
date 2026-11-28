import Erdos725Articulo2.SerieRaicesFisicas

open Finset
namespace Erdos725.Articulo2

noncomputable def cotaLogFilaE (a : ℕ) : ℝ := 40*(a:ℝ)*8^5+2*(32*(a:ℝ))^6

theorem error_log_filaE {a n : ℕ} (ha : 2≤a) (hn : 128*a≤n) {G : Soporte n}
    (hG : G∈soportesRegulares a n) {t : ℝ} (ht0 : (n:ℝ)/8≤t) :
    let x := Real.log (polinomioMu G t)-(n:ℝ)*psiArbol a t-(ciclosCuatro G:ℝ)/t^4
    0≤x ∧ x≤cotaLogFilaE a*((ciclosCuatro G:ℝ)+1)/(n:ℝ)^5 := by
  let N := (n:ℝ)
  let c := (ciclosCuatro G:ℝ)
  let r := 4*(a:ℝ)/t
  let f := terminoDefectoE a G t
  have ha' : (2:ℝ)≤a := by exact_mod_cast ha
  have hN : 128*(a:ℝ)≤N := by dsimp [N]; exact_mod_cast hn
  have hn0 : 0<N := by linarith
  have ht : 0<t := by change N/8≤t at ht0; linarith
  have hc : 0≤c := Nat.cast_nonneg _
  have hr : 0≤r := by dsimp [r]; positivity
  have hr' : r≤1/4 := by
    apply (div_le_iff₀ ht).mpr
    change N/8≤t at ht0
    linarith
  have hrN : r≤32*(a:ℝ)/N := by
    apply (div_le_div_iff₀ ht hn0).mpr
    have hN8 : N ≤ 8*t := by change N/8≤t at ht0; linarith
    nlinarith only [mul_le_mul_of_nonneg_left hN8 (Nat.cast_nonneg (α:=ℝ) a)]
  obtain ⟨h123,h4,h5,hall⟩ := potencias_para_expansion ha hG
  have hzero (q : ℕ) (hq : q<3) : f q=0 := by
    dsimp [f,terminoDefectoE,diferenciaPotenciasE]
    have he := h123 (q+1) (by omega)
    dsimp only at he
    rw [he]; simp
  have hfour : f 3=c/t^4 := by
    change diferenciaPotenciasE a G 4/((3+1)*t^4)=c/t^4
    rw [show diferenciaPotenciasE a G 4=4*c from h4]
    ring
  have hpos (q) : 0≤f q := div_nonneg (hall (q+1)).1 (by positivity)
  have hfive : f 4≤40*(a:ℝ)*8^5*c/N^5 := by
    change diferenciaPotenciasE a G 5/((4+1)*t^5)≤_
    apply (div_le_div_of_nonneg_right h5.2 (by positivity)).trans
    have hN8 : N≤8*t := by change N/8≤t at ht0; linarith
    have hpow := pow_le_pow_left₀ hn0.le hN8 5
    rw [mul_pow] at hpow
    apply (div_le_div_iff₀ (by positivity) (pow_pos hn0 5)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hpow (show 0≤40*(a:ℝ)*c by positivity),
      mul_nonneg (show 0≤40*(a:ℝ)*8^5*c by positivity) (pow_nonneg ht.le 5)]
  have htail (q : ℕ) : f (q+5)≤(N*r^6)*r^q := by
    let i := q+5+1
    change diferenciaPotenciasE a G i/((((q+5:ℕ):ℝ)+1)*t^i)≤_
    rw [←div_div]
    apply (div_le_div_of_nonneg_right ((div_le_self (hall i).1 (by have := Nat.cast_nonneg (α:=ℝ) (q+5); linarith : (1:ℝ)≤((q+5:ℕ):ℝ)+1)).trans
      (hall i).2) (pow_nonneg ht.le _)).trans_eq
    dsimp [i,r,N]
    rw [show q+5+1=q+6 by omega, pow_add,pow_add]
    simp only [div_pow]; ring
  have hseries := (serie_log_soporteE ha hn hG ht0).2
  have htotal := hseries.summable.sum_add_tsum_nat_add 5
  change (∑ i∈range 5,f i)+(∑' q, f (q+5)) = ∑' q,f q at htotal
  rw [show (∑' q,f q)=_ from hseries.tsum_eq] at htotal
  let tail := ∑' q,f (q+5)
  have hfin : (∑ i∈range 5,f i)=c/t^4+f 4 := by
    simp only [sum_range_succ,sum_range_zero,hzero 0 (by decide),hzero 1 (by decide),hzero 2 (by decide),
      hfour,zero_add]
  rw [hfin] at htotal
  have heq : Real.log (polinomioMu G t)-(n:ℝ)*psiArbol a t-c/t^4=f 4+tail := by
    change c/t^4+f 4+tail=_ at htotal
    linarith
  rw [heq]
  have htail0 : 0≤tail := tsum_nonneg fun q => hpos _
  have hgeom := (hasSum_geometric_of_lt_one hr (lt_of_le_of_lt hr' (by norm_num))).mul_left (N*r^6)
  have hs : Summable (fun q => f (q+5)) := (summable_nat_add_iff 5).mpr hseries.summable
  have hupper := hasSum_le htail hs.hasSum hgeom
  have htailN : tail≤2*(32*(a:ℝ))^6/N^5 := by
    have hi : (1-r)⁻¹≤2 := by rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0<1-r)]; linarith
    apply hupper.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrN 6) hn0.le)
      hi (inv_nonneg.mpr (by linarith)) (by positivity)).trans_eq _)
    field_simp
  refine ⟨add_nonneg (hpos _) htail0,(add_le_add hfive htailN).trans ?_⟩
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hn0.le 5)
  dsimp [cotaLogFilaE,c]
  nlinarith only [mul_nonneg (show 0≤2*(32*(a:ℝ))^6 by positivity) hc,
    show 0≤40*(a:ℝ)*8^5 by positivity]

end Erdos725.Articulo2
