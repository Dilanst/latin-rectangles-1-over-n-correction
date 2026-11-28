import Erdos725Articulo2.Lineal
import Erdos725Articulo1.CasillasPorInsercion
import Erdos725Articulo1.InsercionFisicaH8

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

/-- Variación del coeficiente en A.17 de I, escrita en términos de su forma
cerrada. Ambos escalados son biestocásticos. El parámetro r es la codimensión. -/
def EstabilidadCoeficienteMenor : Prop :=
  ∀ M γ : ℝ, 1 ≤ M → 0 < γ → γ ≤ 1 → ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ {k K r : ℕ}, N ≤ K → K = k+r → r ≤ 2 →
      ∀ (D : Matrix (Fin K) (Fin K) ℝ) (f g : Fin k ↪ Fin K),
      D ∈ doublyStochastic ℝ (Fin K) → (∀ i j, D i j ≤ M/K) → ‖D-U K‖ ≤ 1-γ →
      ∀ x y : Fin k → ℝ, escalarMenor D f g x y ∈ doublyStochastic ℝ (Fin k) →
      |phiTorre (escalarMenor D f g x y) - phiTorre D| ≤ C/K

private theorem incremento_por_coeficiente {N k P Q C T : ℝ} (hN : 0 < N)
    (hk : 0 < k) (hr : N-k ≤ 2) (hr0 : k ≤ N) (hcomp : N ≤ 2*k)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hQ : |Q-P| ≤ C/N) (hP : |P| ≤ T) :
    |Q/k-P/N| ≤ (2*C+4*T)/N^2 := by
  have hid : Q/k-P/N = (Q-P)/k + P*(N-k)/(N*k) := by field_simp; ring
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_mul,abs_of_pos hk,abs_of_pos (mul_pos hN hk),
    abs_of_nonneg (sub_nonneg.mpr hr0)]
  have h1 := div_le_div_of_nonneg_right hQ hk.le
  have h2 := div_le_div_of_nonneg_right (mul_le_mul hP hr (sub_nonneg.mpr hr0) hT) (mul_pos hN hk).le
  apply (add_le_add h1 h2).trans
  rw [div_div,← add_div,div_le_div_iff₀ (mul_pos hN hk) (sq_pos_of_pos hN)]
  nlinarith only [mul_nonneg (mul_nonneg hN.le (add_nonneg hC (mul_nonneg (by norm_num : (0:ℝ)≤2) hT)))
    (sub_nonneg.mpr hcomp)]

private theorem variacion_torre_de_A17 (hA : EstabilidadCoeficienteMenor) {M γ : ℝ}
    (hM : 1 ≤ M) (hγ : 0 < γ) (hg : γ ≤ 1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {k K r : ℕ}, N ≤ K → K=k+r → r ≤ 2 →
    ∀ (D w : Matrix (Fin K) (Fin K) ℝ) (f g : Fin k ↪ Fin K),
    D ∈ doublyStochastic ℝ (Fin K) → (∀ i j, D i j ≤ M/K) → ‖D-U K‖ ≤ 1-γ →
    ∀ a b : Fin K → ℝ, (∀ i j, D i j = w i j*Real.exp (a i+b j)) →
    ∀ p q, PuntoTorre w p → PuntoTorre (w.submatrix f g) q →
    |errorTorre (w.submatrix f g) q-errorTorre w p| ≤ C/(K:ℝ)^2 := by
  obtain ⟨N₁,E,_,hE,_,hI⟩ := traslado_incremento_menor hM hγ hg
  obtain ⟨N₂,C,hC,hΔ⟩ := hA M γ hM hγ hg
  let T := |cotaPhiTorre M γ|
  have hT : 0 ≤ T := abs_nonneg _
  refine ⟨max 4 (max N₁ N₂), E+2*C+4*T, by positivity, ?_⟩
  intro k K r hn hkr hr D w f g hD hu hs a b hab p q hp hq
  obtain ⟨x,y,hQ,h⟩ := hI (by omega) hkr hr D w f g hD hu hs a b hab
  have hres := (h p q hp hq).1
  have hpar := (phiTorre_acotado (show 0 < K by omega) hD hM hγ hu hs).trans (le_abs_self _)
  have hvar := hΔ (by omega) hkr hr D f g hD hu hs x y hQ
  let z := phiTorre (escalarMenor D f g x y)/k - phiTorre D/K
  let v := errorTorre (w.submatrix f g) q-errorTorre w p
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hZ : |z| ≤ (2*C+4*T)/(K:ℝ)^2 := by
    apply incremento_por_coeficiente hK hk ?_ ?_ ?_ hT hC hvar hpar
    · have he : (K:ℝ) ≤ k+2 := by exact_mod_cast (show K ≤ k+2 by omega)
      linarith
    · exact_mod_cast (show k ≤ K by omega)
    · exact_mod_cast (show K ≤ 2*k by omega)
  change |v| ≤ _
  calc
    _ = |(v-z)+z| := by rw [sub_add_cancel]
    _ ≤ |v-z|+|z| := abs_add_le _ _
    _ ≤ E/(K:ℝ)^2 + (2*C+4*T)/(K:ℝ)^2 := add_le_add hres hZ
    _ = _ := by ring

/-- A.17 de I implica la firma aprobada de R0 de II. La estimación de H.8 para el
predictor y la transferencia al cociente de permanentes provienen de I. -/
theorem R0_de_estabilidad_coeficiente (hA : EstabilidadCoeficienteMenor) : HipR0 := by
  intro M γ hM hγ hg
  have hM0 := zero_le_one.trans hM
  obtain ⟨K₁,_,D,_,hD,h1⟩ := insercion_derivada_H7 hM0 hγ
  obtain ⟨K₂,A,hA0,h2⟩ := insercion_fisica_H8 hM0 hγ
  obtain ⟨K₃,E,hE,h3⟩ := variacion_torre_de_A17 hA hM hγ hg
  let G := constanteGreen M γ
  have hG : 0 ≤ G := (tasas_insercion_positivas hM0 hγ).1
  let B := (1 + 4*G + 2*D)*M^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C := A+2*E*(A+B)+2*E
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨K₁+K₂+K₃+⌈8*M⌉₊+⌈E⌉₊+4,C,hC,?_⟩
  intro k d hk mask inst hcl i j hij x y hxy
  let N := ((k+2:ℕ):ℝ)
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ k+2 by omega)
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hNeq : (k:ℝ)+2 = N := by simp [N]
  have hlarge : 8*M ≤ N := (Nat.le_ceil _).trans (by dsimp [N]; exact_mod_cast (show ⌈8*M⌉₊ ≤ k+2 by omega))
  have hEsize : E ≤ N := (Nat.le_ceil _).trans (by dsimp [N]; exact_mod_cast (show ⌈E⌉₊ ≤ k+2 by omega))
  have hdN : 0 < d := by
    rw [← hcl.1 i]
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _,hij⟩⟩
  have hd : (0:ℝ)<d := by exact_mod_cast hdN
  have hdeg : 3 ≤ d := by
    have hd' := (div_le_iff₀ hd).mp hcl.2.2.1
    change N ≤ M*d at hd'
    by_contra! hh
    have hs : (d:ℝ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
    nlinarith only [mul_le_mul_of_nonneg_left hs hM0,hlarge,hd',hM]
  let w := matriz mask
  let p := (1/(d:ℝ)) • w
  let e := (i,j)
  let f := retenida e (x,y)
  let v := w.submatrix i.succAbove j.succAbove
  let u := v.submatrix x.succAbove y.succAbove
  let t := 1-greenCasillas p e f+correccionWard p e+correccionWard p f
  obtain ⟨hp,_,hu,hgap⟩ := punto_torre_regular mask hdeg hcl
  change PuntoTorre w p at hp
  have hw (i j) (h : mask i j) : w i j=1 := by simp [w,matriz,h]
  have he (i j) (h : mask i j) : p i j=1/(d:ℝ) := by simp [p,hw i j h]
  have hscale (i j) : p i j=w i j*Real.exp (Real.log (1/(d:ℝ))+0) := by
    rw [add_zero,Real.exp_log (one_div_pos.mpr hd)]
    exact mul_comm _ _
  have dec {s r : ℕ} (hkr : k+2=s+r) (hr : r≤2) (l l' : Fin s ↪ Fin (k+2)) (q)
      (hq : PuntoTorre (w.submatrix l l') q) :
      |errorTorre (w.submatrix l l') q-errorTorre w p| ≤ E/N^2 :=
    h3 (by omega) hkr hr p w l l' hp.1 hu hcl.2.2.2
      (fun _ => Real.log (1/(d:ℝ))) (fun _ => 0) hscale p q hp hq
  have single (a : Fin (k+2) × Fin (k+2)) := h1 (k+1) (by omega) w p hp hu hgap a
  obtain ⟨q,hq,_,_,_,_,_,_,_,_,_⟩ := single e
  change PuntoTorre v q at hq
  obtain ⟨z,hz,hpred⟩ := h2 k (by omega) w p hp hu hgap e (x,y)
  change PuntoTorre u z at hz
  have hinc1 := dec (r:=1) rfl (by norm_num) i.succAboveEmb j.succAboveEmb q hq
  have hinc2 := dec (r:=2) rfl (by norm_num)
    (x.succAboveEmb.trans i.succAboveEmb) (y.succAboveEmb.trans j.succAboveEmb) z hz
  have hward (l : Fin (k+2) × Fin (k+2)) : |correccionWard p l| ≤ D := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hW⟩ := single l
    exact hW.trans (div_le_self hD hN)
  have hGreen : |greenCasillas p e f| ≤ 4*G := by
    have hgv := green_torre_entrada (Nat.zero_lt_succ _) hp.1 hM0 hγ hlarge hu hgap
    have hgf := green_casillas_disjuntas hgv e f (Fin.succAbove_ne i x).symm (Fin.succAbove_ne j y).symm
    apply hgf.trans
    change 4*(G/N) ≤ 4*G
    linarith [div_le_self hG hN]
  have ht : |t| ≤ 1+4*G+2*D := by
    have ht1 := abs_sub (1:ℝ) (greenCasillas p e f)
    have ht2 := abs_add_le (1-greenCasillas p e f) (correccionWard p e)
    have ht3 := abs_add_le (1-greenCasillas p e f+correccionWard p e) (correccionWard p f)
    dsimp only [t]
    rw [abs_one] at ht1
    linarith [hward e,hward f]
  have hinv : 1/(d:ℝ) ≤ M/N := (div_le_div_iff₀ hd hN0).mpr (by
    have hh := (div_le_iff₀ hd).mp hcl.2.2.1
    change N≤M*d at hh
    linarith)
  have hL : |t/(d:ℝ)^2| ≤ B/N^2 := by
    have hh := mul_le_mul ht (pow_le_pow_left₀ (one_div_nonneg.mpr hd.le) hinv 2)
      (sq_nonneg _) (by positivity)
    rw [abs_div,abs_of_pos (sq_pos_of_pos hd)]
    calc
      _ = |t| * (1/(d:ℝ))^2 := by ring
      _ ≤ (1+4*G+2*D)*(M/N)^2 := hh
      _ = _ := by dsimp [B]; ring
  have hz' : |factorPredictor 1 w p u z - t/(d:ℝ)^2| ≤ A/N^4 := by
    change |factorPredictor (w i j*w (i.succAbove x) (j.succAbove y)) w p u z -
      p i j*p (i.succAbove x) (j.succAbove y)*t| ≤ A/N^4 at hpred
    rw [hw _ _ hij, hw _ _ hxy, he _ _ hij, he _ _ hxy,one_mul] at hpred
    convert hpred using 2
    ring
  have hratio := par_exacto_desde_incremento (1:ℝ) w p u z hp hz hN hA0 hB
    (hEsize.trans (by nlinarith [mul_nonneg hN0.le (sub_nonneg.mpr hN)])) hL hz' hinc2
  dsimp only
  rw [hNeq]
  refine ⟨?_,q,z,hq,hz,?_⟩
  · change |u.permanent/w.permanent-t/(d:ℝ)^2| ≤ C/N^4
    rw [one_mul] at hratio
    exact hratio.trans (div_le_div_of_nonneg_right (by dsimp [C];linarith) (by positivity))
  · change |errorTorre v q-errorTorre w p| + |errorTorre u z-errorTorre w p| ≤ C/N^2
    apply (add_le_add hinc1 hinc2).trans
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by dsimp [C]; nlinarith [mul_nonneg hE (add_nonneg hA0 hB)]) (sq_nonneg _)

end Erdos725.Articulo2
