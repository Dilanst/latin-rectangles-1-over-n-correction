import Erdos725Articulo2.Lineal
import Erdos725Articulo1.ResultadosFinales

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

/-- Recogida de los tres coeficientes de la integral gamma [estatica_d.tex, 53–67]. -/
theorem coeficientes_estatica_d (g : ℝ) :
    (g + g^2)/2 + (-5*g^2/6 - 2*g/3) = -g/6 - g^2/3 ∧
    g/2 + 11*g^2/4 + 7*g^3/6 - 2*g^3/3 + g*(-4*g^2-2*g) +
      (-14*g^2-4*g)/2 + 3*g/2 + 13*g^2/2 + 3*g^3 = g^2/4-g^3/2 ∧
    -(g+2)+g+3/2 = -1/2 := by
  constructor
  · ring
  constructor <;> ring

/-- La contribución media de la traza convierte el coeficiente puntual en e₂;
la corrección de fila que se obtiene al sumar W es ψ₁ [fila_b.tex]. -/
theorem coeficientes_eDos (x : ℝ) :
    (gg x)^2/4 - (gg x)^3/2 - (gg x)^2 = eDos x ∧
    (-(gg x)/4 + 3*(gg x)^2/4 + 7*(gg x)^3/12) + eDos x = psiUno x := by
  unfold eDos psiUno
  constructor <;> ring

private theorem media_error_estatico {m n : ℕ} (hm : m ≤ n)
    (P : (Fin m → Equiv.Perm (Fin n)) → Prop) [DecidablePred P]
    (Y e : (Fin m → Equiv.Perm (Fin n)) → ℝ) (A b D : ℝ)
    (hbad : ∀ R ∈ Lat m n, ¬P R → |-A + e R * b| ≤ D) :
    |mediaLat m n (fun R => if P R then Y R else 0) - A + mediaLat m n e*b| ≤
      mediaLat m n (fun R => if P R then |Y R-A+e R*b| else 0) +
        D * mediaLat m n (fun R => if P R then 0 else 1) := by
  let F (R : Fin m → Equiv.Perm (Fin n)) := (if P R then Y R else 0) - A + e R*b
  have hL : (L m n : ℝ) ≠ 0 := by exact_mod_cast (L_pos m n hm).ne'
  have hid : mediaLat m n (fun R => if P R then Y R else 0) - A + mediaLat m n e*b =
      mediaLat m n F := by
    simp only [mediaLat, F, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
    change _ = (_ - (L m n : ℝ)*A + _)/(L m n : ℝ)
    field_simp
  rw [hid]
  have point (R : Fin m → Equiv.Perm (Fin n)) (hR : R ∈ Lat m n) :
      |F R| ≤ (if P R then |Y R-A+e R*b| else 0) + D*(if P R then 0 else 1) := by
    by_cases h : P R
    · simp [F,h]
    · simpa [F,h] using hbad R hR h
  simp only [mediaLat, abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (L m n))]
  calc
    _ ≤ (∑ R ∈ Lat m n, |F R|)/(L m n : ℝ) :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      have h := div_le_div_of_nonneg_right (sum_le_sum point) (Nat.cast_nonneg (α:=ℝ) (L m n))
      simpa only [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc] using h

/-- Para pasar de la estimación absoluta al coeficiente estático medio basta la
cota O(n^{-3/2}) de la Proposición 7.1 de I. Es válida también para una sola fila. -/
theorem media_eDos_de_estatica (hS : HipEstaticaSegundo) : HipMediaEDos := by
  intro c hc0 hc
  obtain ⟨NS,S,hS0,hrest⟩ := hS c hc0 hc
  obtain ⟨NV,V,hV0,htr⟩ := traza_lineal_condicional casillas c hc0 hc
  let M := 1/(1-c)
  let D := M+M^2+2*M^3
  have hc1 : 0 < 1-c := sub_pos.mpr hc
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ha : 0 < 2*(radioBueno c)^2 := by unfold radioBueno; positivity
  obtain ⟨NT,htail⟩ := cola_polinomio_exponencial ha D 3
  refine ⟨max 1 (max ⌈40/(1-c)^2⌉₊ (max NT (max NS NV))), S+1+V/2, by positivity, ?_⟩
  intro n m hn hm hmc
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := zero_lt_one.trans_le hn1
  have hmn : m < n := by exact_mod_cast hmc.trans_lt (show c*(n:ℝ)<n by nlinarith [mul_pos hc1 hn0])
  have ht0 : 0 ≤ (m:ℝ)/n := by positivity
  have htc : (m:ℝ)/n ≤ c := (div_le_iff₀ hn0).mpr hmc
  have ht1 : 0 < 1-(m:ℝ)/n := by linarith
  let g := gg ((m:ℝ)/n)
  have hg0 : 0 ≤ g := div_nonneg ht0 ht1.le
  have hg : g ≤ M := by
    dsimp [g,gg,M]
    exact (div_le_div_iff₀ ht1 hc1).mpr (by nlinarith [mul_nonneg ht0 hc0.le])
  have hg2 := pow_le_pow_left₀ hg0 hg 2
  have hg3 := pow_le_pow_left₀ hg0 hg 3
  have hf : f0 ((m:ℝ)/n) = -g/6 - g^2/3 := by
    dsimp only [f0,g,gg]
    field_simp [ht1.ne',hn0.ne']
    ring
  have hgr : Razon m n = g := by
    dsimp only [Razon,g,gg]
    field_simp [hn0.ne',ht1.ne',sub_ne_zero.mpr (show (n:ℝ) ≠ m by exact_mod_cast hmn.ne')]
  let A := f0 ((m:ℝ)/n)/n + (g^2/4-g^3/2)/(n:ℝ)^2
  let e (R : Fin m → Equiv.Perm (Fin n)) := CoefResidual.Eps (Normalizada R-U n)
  let Y (R : Fin m → Equiv.Perm (Fin n)) := calE (Normalizada R)
  let b := 1/(2*(n:ℝ))
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hn2 : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ hn1
  have hbad (R : Fin m → Equiv.Perm (Fin n)) (hR : R ∈ Lat m n) (_ : ¬ EsBueno c R) :
      |-A + e R*b| ≤ D := by
    have he : e R ≤ M^3 := traza_cuadrada_cota_global hc hmc hmn (mem_filter.mp hR).2
    have he0 : 0 ≤ e R := (pow_nonneg (norm_nonneg (Centrada R)) 4).trans (norma_cuarta_le_traza _)
    have hfabs : |f0 ((m:ℝ)/n)| ≤ M/6+M^2/3 := by
      rw [hf,abs_of_nonpos (by nlinarith only [hg0,sq_nonneg g])]
      linarith
    have hcabs : |g^2/4-g^3/2| ≤ M^2/4+M^3/2 := by
      apply abs_le.mpr
      constructor <;> linarith [sq_nonneg g,pow_nonneg hg0 3]
    have hA : |A| ≤ (M/6+M^2/3)+(M^2/4+M^3/2) := by
      apply (abs_add_le _ _).trans
      rw [abs_div,abs_div,abs_of_pos hn0,abs_of_pos (sq_pos_of_pos hn0)]
      exact add_le_add ((div_le_self (abs_nonneg _) hn1).trans hfabs)
        ((div_le_self (abs_nonneg _) hn2).trans hcabs)
    calc
      _ ≤ |A| + e R*b := by simpa [abs_neg,abs_of_nonneg (mul_nonneg he0 hb0)] using abs_add_le (-A) (e R*b)
      _ ≤ _ := by
        dsimp only [D]
        linarith [mul_le_of_le_one_right he0 hb1,pow_nonneg hM 3,sq_nonneg M]
  have hmain := media_error_estatico hmn.le (EsBueno c) Y e A b D hbad
  have hR := hrest n m (by omega) hm hmc
  have hRw : mediaLat m n (fun R => if EsBueno c R then |Y R-A+e R*b| else 0) ≤
      S/(n:ℝ)^((5:ℝ)/2) := by
    convert hR using 3
    dsimp only [Y,A,e,b,g]
    split_ifs
    · congr 1
      ring
    · rfl
  have hbN : 40/(1-c)^2 ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈40/(1-c)^2⌉₊ ≤ n by omega))
  have hprob := mul_le_mul_of_nonneg_left (prob_no_bueno hc hbN hm hmc) hD
  have hT := htail n (by omega)
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by rfl, Real.rpow_natCast] at hT
  have hbp : D * mediaLat m n (fun R => if EsBueno c R then 0 else 1) ≤ 1/(n:ℝ)^3 := by
    apply hprob.trans
    apply (le_div_iff₀ (pow_pos hn0 3)).mpr
    have hprod := (le_div_iff₀ (pow_pos hn0 2)).mp hT
    rw [show -2*(radioBueno c)^2 = -(2*(radioBueno c)^2) by ring]
    convert hprod using 1
    ring
  have hp5 : (n:ℝ)^((5:ℝ)/2) ≤ (n:ℝ)^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hbp' := hbp.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn0 _) hp5)
  have hV := htr n m (by omega) hm hmc
  change |mediaLat m n e - 2*(Razon m n)^2/n| ≤ _ at hV
  rw [hgr] at hV
  have hpow : (n:ℝ)^((5:ℝ)/2) = (n:ℝ)^((3:ℝ)/2) * n := by
    rw [show (5:ℝ)/2=3/2+1 by norm_num,Real.rpow_add hn0,Real.rpow_one]
  have hV' : |(mediaLat m n e-2*g^2/n)*b| ≤ (V/2)/(n:ℝ)^((5:ℝ)/2) := by
    rw [abs_mul,abs_of_nonneg hb0,hpow]
    apply (mul_le_mul_of_nonneg_right hV hb0).trans_eq
    dsimp only [b]
    ring
  have hsum := (abs_sub _ _).trans (add_le_add (hmain.trans (add_le_add hRw hbp')) hV')
  change |mediaLat m n (fun R => if EsBueno c R then Y R else 0) -
    f0 ((m:ℝ)/n)/n - eDos ((m:ℝ)/n)/(n:ℝ)^2| ≤ _
  convert hsum using 1
  · congr 1
    dsimp [A,b,eDos,g]
    ring
  · ring

end Erdos725.Articulo2
