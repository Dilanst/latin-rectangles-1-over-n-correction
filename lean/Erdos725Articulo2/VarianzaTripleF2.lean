import Erdos725Articulo2.TripleF2
import Erdos725Articulo1.VarianzaCodigo

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

private noncomputable def E {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card A

private theorem E_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    E f ≤ E g := div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem E_const {A : Type*} [Fintype A] [Nonempty A] (t : ℝ) : E (fun _ : A => t) = t := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := A)
  simp [E, nsmul_eq_mul, h]

private theorem E_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    E (fun x => f x + g x) = E f + E g := by simp [E, sum_add_distrib, add_div]

private theorem E_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    E (fun x => f x - g x) = E f - E g := by simp [E, sum_sub_distrib, sub_div]

private theorem E_mul {A : Type*} [Fintype A] (a : ℝ) (f : A → ℝ) :
    E (fun x => a * f x) = a * E f := by simp [E, ← mul_sum, mul_div_assoc]

private theorem E_congr {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ x, f x = g x) :
    E f = E g := congrArg E (funext h)

private theorem E_centra {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    E (fun x => f x - E f) = 0 := by rw [E_sub f (fun _ => _), E_const, sub_self]

private theorem rango_incremento (R : Fin m → Equiv.Perm (Fin n)) (r : Fin m) (i j k : Fin n) :
    0 ≤ incrementoTriple R r i j k ∧ incrementoTriple R r i j k ≤ 3 := by
  unfold incrementoTriple indicadorTriple
  split_ifs <;> norm_num

private theorem rango_triple (R : Fin m → Equiv.Perm (Fin n)) (i j k : Fin n) :
    (tripleColumnas R i j k : ℝ) ≤ n := by
  exact_mod_cast (show tripleColumnas R i j k ≤ n by simpa only [tripleColumnas, Fintype.card_fin]
    using (card_le_univ ((Simbolos R i ∩ Simbolos R j) ∩ Simbolos R k)))

/-- Cota del residuo para cualquier rectángulo, incluso fuera del suceso bueno. -/
theorem thetaTriple_absoluto (R : Rect (m+1) n) (r : Fin (m+1)) (i j k : Fin n) (hm : m < n) :
    |thetaTriple R r i j k| ≤ 3 := by
  let S := borrar r R
  have hS : EsLatino S := ((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1
  have hd : 0 < (n : ℝ)-m := sub_pos.mpr (by exact_mod_cast hm)
  have h (a b c : Fin n) :
      0 ≤ ((candidatosTriple S a b c).card : ℝ)/((n : ℝ)-m) ∧
      ((candidatosTriple S a b c).card : ℝ)/((n : ℝ)-m) ≤ 1 := by
    constructor
    · positivity
    · apply (div_le_one hd).mpr
      rw [← Nat.cast_sub hm.le]
      have hsub : candidatosTriple S a b c ⊆ univ.filter (Residual S a) := fun v hv =>
        mem_filter.mpr ⟨mem_univ v,(residual_iff_no_usado _ _).mpr (mem_sdiff.mp hv).2⟩
      exact_mod_cast (card_le_card hsub).trans_eq (residual_fila hS a)
  have hp (a b c : Fin n) : 0 ≤ probTriple S a b c ∧ probTriple S a b c ≤ 1 := rango_prob _ _
  have he (a b c : Fin n) : ((candidatosTriple S a b c).card : ℝ) + tripleColumnas S a b c =
      Codigo S b c := by exact_mod_cast card_candidatosTriple S a b c
  have ht (a b c : Fin n) : tripleColumnas S b c a = tripleColumnas S a b c := by
    simp only [tripleColumnas, inter_comm, inter_assoc]
  have hh : tresCodigos S i j k - 3*tripleColumnas S i j k =
       ((candidatosTriple S i j k).card : ℝ) + (candidatosTriple S j k i).card +
         (candidatosTriple S k i j).card := by
    unfold tresCodigos
    linarith [he i j k, he j k i, he k i j, show (tripleColumnas S j k i : ℝ) =
      tripleColumnas S i j k by rw [ht i j k], show (tripleColumnas S k i j : ℝ) =
      tripleColumnas S i j k by rw [ht j k i, ht i j k]]
  change |probTriple S i j k + probTriple S j k i + probTriple S k i j - _| ≤ _
  change |_ - (tresCodigos S i j k - 3*tripleColumnas S i j k)/_| ≤ _
  rw [hh, add_div, add_div]
  exact abs_le.mpr ⟨by linarith [(h i j k).2,(h j k i).2,(h k i j).2,(hp i j k).1,(hp j k i).1,(hp k i j).1],
    by linarith [(h i j k).1,(h j k i).1,(h k i j).1,(hp i j k).2,(hp j k i).2,(hp k i j).2]⟩

/-- Al multiplicar la deriva por el triple centrado, la energía de una fibra es a lo sumo nueve. -/
theorem energia_fibra_triple (r : Fin (m+1)) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (μ : ℝ) (hmn : m+1 ≤ n) :
    mediaRect (fun R : Rect (m+1) n => ((tripleColumnas R.val i j k : ℝ)-μ) *
      (incrementoTriple R.val r i j k - prom (borrar r) (fun T => incrementoTriple T.val r i j k) R)) ≤ 9 := by
  letI : Nonempty (Rect (m+1) n) := (card_pos.mp (L_pos _ _ hmn)).to_subtype
  let t (R : Rect (m+1) n) : ℝ := tripleColumnas R.val i j k
  let e (R : Rect (m+1) n) := incrementoTriple R.val r i j k
  have hf (R T : Rect (m+1) n) (h : borrar r R = borrar r T) : t R - e R = t T - e T := by
    have ha := diferencia_triple (mem_filter.mp R.property).2 r hij hjk hik
    have hb := diferencia_triple (mem_filter.mp T.property).2 r hij hjk hik
    change r.removeNth R.val = r.removeNth T.val at h
    rw [h] at ha
    dsimp only [t,e]
    linarith
  have he := covarianza_fibra (borrar r) t e μ hf
  have hpoint (R : Rect (m+1) n) : (e R)^2 - (prom (borrar r) e R)^2 ≤ 9 := by
    have hr := rango_incremento R.val r i j k
    have hcap := pow_le_pow_left₀ hr.1 hr.2 2
    dsimp only [e]
    nlinarith [sq_nonneg (prom (borrar r) e R)]
  change (∑ R, (t R-μ)*(e R - prom (borrar r) e R)) / _ ≤ _
  rw [he]
  simpa only [E, Fintype.card_coe, L] using (E_mono hpoint).trans (E_const 9).le

private theorem E_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    E (fun a => E (f a)) = E (fun b => E (fun a => f a b)) := by
  simp only [E, ← sum_div, div_div]
  rw [sum_comm, mul_comm (Fintype.card B : ℝ)]

private theorem E_fin {q : ℕ} (f : Fin q → ℝ) : E f = (∑ r, f r)/q := by simp only [E,Fintype.card_fin]

private theorem E_rect (f : Rect m n → ℝ) : E f = mediaRect f := by
  simp only [E,mediaRect,Fintype.card_coe,L]

private theorem codigo_L2 {m n : ℕ} (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hmn : m+1<n) :
    E (fun R : Rect (m+1) n => ((Codigo R.val i j : ℝ) - centro m n)^2) ≤ n := by
  have hN : (0 : ℝ)<(n : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hh := varianza_codigo_cota i j hij (show 1 ≤ m+1 by omega) hmn
  rw [media_subtipo] at hh
  push_cast at hh
  have hprod : ((m:ℝ)+1)*m*((n:ℝ)-(m+1)) ≤ n*((n:ℝ)-1)^2 := by
    rw [sq, ← mul_assoc]
    have h1 : (m : ℝ)+1 ≤ n := by exact_mod_cast hmn.le
    exact mul_le_mul (mul_le_mul h1 (by linarith) (Nat.cast_nonneg m) (Nat.cast_nonneg n))
      (by linarith) (by linarith) (mul_nonneg (Nat.cast_nonneg n) hN.le)
  rw [E_rect]
  apply le_trans _ ((div_le_iff₀ (sq_pos_of_pos hN)).mpr hprod)
  simpa only [mediaRect,centro,add_sub_cancel_right] using hh

private theorem tresCodigos_L2 (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hm : 1 ≤ m) (hmn : m+1 < n) :
    E (fun R : Rect (m+1) n => (tresCodigos R.val i j k - 3*centro m n)^2) ≤ 9*n := by
  let z (a b : Fin n) (R : Rect (m+1) n) : ℝ := Codigo R.val a b - centro m n
  have hpt (R : Rect (m+1) n) : (tresCodigos R.val i j k - 3*centro m n)^2 ≤
      3 * ((z i j R)^2 + (z j k R)^2 + (z k i R)^2) := by
    have he : tresCodigos R.val i j k - 3*centro m n = z i j R + z j k R + z k i R := by
      unfold tresCodigos z; ring
    rw [he]
    nlinarith [sq_nonneg (z i j R-z j k R),sq_nonneg (z j k R-z k i R),sq_nonneg (z k i R-z i j R)]
  have h := E_mono hpt
  simp only [E_mul,E_add] at h
  linarith [codigo_L2 i j hij hm hmn,codigo_L2 j k hjk hm hmn,codigo_L2 k i hik.symm hm hmn]

theorem segundo_Zbar_F2 (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hmn : m+1 < n) :
    mediaRect (fun R : Rect (m+1) n => (Zbar R i j)^2) ≤ n := by
  simpa only [← E_rect,Zbar] using codigo_L2 i j hij hm hmn

/-- Identidad de la regresión multiplicada por un observable centrado.
Las hipótesis proceden de la energía de la fibra, de los tres codegrados y de la cola del residuo. -/
private theorem cota_desde_regresion {A : Type*} [Fintype A] [Nonempty A]
    (t g d e : A → ℝ) (K a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hK : 0 ≤ K)
    (hreg : ∀ x, t x = K*d x + a*g x + b + K*e x)
    (hene : E (fun x => (t x - E t)*d x) ≤ 9)
    {N C : ℝ} (hg : E (fun x => (g x)^2) ≤ 9*N)
    (he : E (fun x => (t x-E t)*e x) ≤ C) :
    E (fun x => (t x - E t)^2) ≤ 2*K*(9+C) + 9*N := by
  let z (x : A) := t x-E t
  have hpt (x : A) :
      (z x)^2 = K*(z x*d x) + a*(z x*g x) + (b-E t)*z x + K*(z x*e x) := by
    have hz : z x = K*d x + a*g x + (b-E t) + K*e x := by dsimp [z]; linarith [hreg x]
    linear_combination (z x) * hz
  have hi := E_congr hpt
  simp only [E_add,E_mul] at hi
  have hz : E z = 0 := E_centra t
  rw [hz,mul_zero,add_zero] at hi
  have hfg (x) : a*(z x * g x) ≤ ((z x)^2 + (g x)^2)/2 := by
    have hh : a*(z x*g x) ≤ a*(((z x)^2+(g x)^2)/2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (z x-g x)]) ha
    exact hh.trans (mul_le_of_le_one_left (by positivity) ha')
  have hh := E_mono hfg
  have hdiv (x) : ((z x)^2 + (g x)^2)/2 = (1/2)*((z x)^2 + (g x)^2) := by ring
  simp only [hdiv,E_mul,E_add] at hh
  change E (fun x => (z x)^2) ≤ _
  change E (fun x => z x * d x) ≤ _ at hene
  change E (fun x => z x * e x) ≤ _ at he
  nlinarith [mul_le_mul_of_nonneg_left hene hK, mul_le_mul_of_nonneg_left he hK]

private theorem cota_triple_finita {c C : ℝ} (hC : 0 ≤ C)
    (hm : 1 ≤ m) (hmn : m+1<n) (hn : 4 ≤ n) (i j k : Fin n)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hbueno : ∀ R : Rect (m+1) n, EsBueno c R.val → ∀ r, |thetaTriple R r i j k| ≤ C/n)
    (hmalo : E (fun R : Rect (m+1) n => if EsBueno c R.val then 0 else 1) ≤ 1/(n:ℝ)^2) :
    let t := fun R : Rect (m+1) n => (tripleColumnas R.val i j k : ℝ)
    E (fun R => (t R - E t)^2) ≤ (33+2*C)*n := by
  letI : Nonempty (Rect (m+1) n) := (card_pos.mp (L_pos _ _ hmn.le)).to_subtype
  let t (R : Rect (m+1) n) : ℝ := tripleColumnas R.val i j k
  let g (R : Rect (m+1) n) := tresCodigos R.val i j k - 3*centro m n
  let d (R : Rect (m+1) n) (r : Fin (m+1)) := incrementoTriple R.val r i j k -
    prom (borrar r) (fun T => incrementoTriple T.val r i j k) R
  let e (R : Rect (m+1) n) (r : Fin (m+1)) := thetaTriple R r i j k
  let K := (((m:ℝ)+1)*((n:ℝ)-m))/(3*((n:ℝ)-2))
  let a := ((m:ℝ)-1)/(3*((n:ℝ)-2))
  have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmn' : (m : ℝ)+1 < n := by exact_mod_cast hmn
  have hD : 0 < (n : ℝ)-m := by linarith
  have h2 : 0 < (n : ℝ)-2 := by linarith
  have hA : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hA' : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hKn : K ≤ n := by
    dsimp only [K]
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := mul_le_mul hmn'.le (show (n:ℝ)-m ≤ 3*((n:ℝ)-2) by linarith) hD.le hn0.le
    linarith
  have hreg (R : Rect (m+1) n) : t R =
      K*E (d R) + a*g R + a*(3*centro m n) + K*E (e R) := by
    have hr := regresion_triple R hij hjk hik (by omega : m<n)
    change (∑ r, d R r) / ((m : ℝ)+1) = _ at hr
    change _ = _ * t R - _ * tresCodigos R.val i j k - (∑ r, e R r) / ((m : ℝ)+1) at hr
    rw [E_fin, E_fin, Nat.cast_succ]
    dsimp only [K,a,g]
    have hM : 0 < (m:ℝ)+1 := by positivity
    field_simp [hM.ne', hD.ne', h2.ne'] at hr ⊢
    linarith only [hr]
  have hene : E (fun R => (t R - E t)*E (d R)) ≤ 9 := by
    simp_rw [← E_mul]
    rw [E_comm]
    refine (E_mono (fun r => ?_)).trans (E_const 9).le
    exact (E_rect _).trans_le (energia_fibra_triple r hij hjk hik (E t) hmn.le)
  have h0 (R : Rect (m+1) n) : 0 ≤ t R := Nat.cast_nonneg _
  have hnT (R : Rect (m+1) n) : t R ≤ n := rango_triple R.val i j k
  have hmean0 : 0 ≤ E t := (E_const 0).symm.le.trans (E_mono h0)
  have hmeanN : E t ≤ n := (E_mono hnT).trans (E_const _).le
  have hz (R : Rect (m+1) n) : |t R-E t| ≤ n := abs_le.mpr ⟨by linarith [h0 R],by linarith [hnT R]⟩
  let malo (R : Rect (m+1) n) : ℝ := if EsBueno c R.val then 0 else 1
  have herr (R : Rect (m+1) n) (r : Fin (m+1)) :
      (t R-E t) * e R r ≤ C + (3*n) * malo R := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    by_cases hb : EsBueno c R.val
    · simp only [malo,if_pos hb,mul_zero,add_zero]
      refine (mul_le_mul (hz R) (hbueno R hb r) (abs_nonneg _) hn0.le).trans_eq ?_
      field_simp
    · simp only [malo,if_neg hb,mul_one]
      have hh := mul_le_mul (hz R) (thetaTriple_absoluto R r i j k (by omega))
        (abs_nonneg _) hn0.le
      dsimp only [e]
      linarith
  have heu : E (fun R => (t R-E t)*E (e R)) ≤ C+3 := by
    have hmass (R) : (t R-E t)*E (e R) ≤ C + (3*n)*malo R := by
      rw [← E_mul]
      exact (E_mono (herr R)).trans (E_const _).le
    have hh := E_mono hmass
    rw [E_add, E_const, E_mul] at hh
    have hscale := mul_le_mul_of_nonneg_left hmalo (show 0 ≤ 3*(n:ℝ) by positivity)
    change (3*(n:ℝ))*E malo ≤ _ at hscale
    have hscale' : (3*(n:ℝ))*(1/(n:ℝ)^2) ≤ 3 := by
      field_simp
      nlinarith [mul_nonneg hn0.le (show 0 ≤ (n:ℝ)-1 by linarith)]
    linarith
  have hv := cota_desde_regresion t g (fun R => E (d R)) (fun R => E (e R)) K a _
    hA hA' hK hreg hene (tresCodigos_L2 i j k hij hjk hik hm hmn) heu
  dsimp only
  change E (fun R => (t R - E t)^2) ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hKn (show 0 ≤ 9+(C+3) by linarith)]

/-- Varianza bajo la ley uniforme del rectángulo de altura m [momentos_b.tex, 7–45]. -/
theorem varianza_triple_lineal {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 2 ≤ m → (m:ℝ) ≤ c*n →
      ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      let t := fun R : Fin m → Equiv.Perm (Fin n) => (tripleColumnas R i j k : ℝ)
      mediaLat m n (fun R => (t R - mediaLat m n t)^2) ≤ C*n := by
  obtain ⟨N,C,hC,hθ⟩ := thetaTriple_bueno hc0 hc
  have ha : 0 < 2*(radioBueno c)^2 := by dsimp [radioBueno]; have hp := sub_pos.mpr hc; positivity
  obtain ⟨nB,hB⟩ := cola_polinomio_exponencial ha 1 2
  obtain ⟨nT,hT⟩ := exists_nat_ge (40/(1-c)^2)
  refine ⟨max N (max 4 (max nB nT)), 33+2*C, by positivity, ?_⟩
  intro n k hn hk hkn i j l hij hjl hil
  cases k with
  | zero => omega
  | succ m =>
    have hmc : (m:ℝ)+1 ≤ c*n := by simpa only [Nat.cast_succ] using hkn
    have hnT := hT.trans (show (nT:ℝ) ≤ n by exact_mod_cast (show nT ≤ n by omega))
    have hn0 : (0:ℝ)<n := (div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hc))).trans_le hnT
    have hmn : m+1<n := by exact_mod_cast (show (m:ℝ)+1 < n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
    have hb := prob_no_bueno hc hnT (show 1 ≤ m+1 by omega) hkn
    rw [media_subtipo] at hb
    have hbad : E (fun R : Rect (m+1) n => if EsBueno c R.val then 0 else 1) ≤ 1/(n:ℝ)^2 := by
      rw [E_rect]
      apply hb.trans
      simpa only [Real.rpow_two,one_mul,neg_mul] using hB n (by omega)
    have hv := cota_triple_finita hC (by omega : 1 ≤ m) hmn (by omega) i j l hij hjl hil
      (fun R hr r => hθ n m (by omega) hmc R hr r i j l) hbad
    dsimp only at hv ⊢
    simp only [media_subtipo, E, Fintype.card_coe, L] at hv ⊢
    exact hv

end Erdos725.Articulo2
