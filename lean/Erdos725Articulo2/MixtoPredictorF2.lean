import Erdos725Articulo2.MomentosPredictorF2
import Erdos725Articulo2.CuartoIntercambio

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

private theorem media_prod_cs {h : ℕ} (f g : Rect h n → ℝ) :
    (mediaRect (fun R => f R*g R))^2 ≤ mediaRect (fun R => (f R)^2)*mediaRect (fun R => (g R)^2) := by
  unfold mediaRect
  rw [div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq ..) (sq_nonneg _)

private theorem prom_rango {A I : Type*} [Fintype A] [DecidableEq I] (u : A → I) (x : A)
    {f : A → ℝ} {C : ℝ} (hf : ∀ a, 0≤f a ∧ f a≤C) : 0≤prom u f x ∧ prom u f x≤C := by
  refine ⟨div_nonneg (sum_nonneg (fun a _ => (hf a).1)) (Nat.cast_nonneg _),?_⟩
  rw [← prom_constante u C x]
  change (∑ a ∈ fibra u x, f a)/(fibra u x).card ≤ (∑ a ∈ fibra u x,C)/(fibra u x).card
  exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => (hf a).2) (Nat.cast_nonneg _)

private theorem cov_rango (R : Rect (m+1) n) (r : Fin (m+1)) (i j k : Fin n) :
    |covFibraF2 (borrar r) (cambioParF2 r j k) (cambioParF2 r k i) R| ≤ 4 := by
  let f := cambioParF2 (n:=n) r j k
  let g := cambioParF2 (n:=n) r k i
  have hf := prom_rango (borrar r) R (f:=f) (fun a => cambio_par_rangoF2 a r j k)
  have hg := prom_rango (borrar r) R (f:=g) (fun a => cambio_par_rangoF2 a r k i)
  have hfg := prom_rango (borrar r) R (f:=fun x => f x*g x) (C:=4) (fun a => by
    obtain ⟨f0,f2⟩ := cambio_par_rangoF2 a r j k
    obtain ⟨g0,g2⟩ := cambio_par_rangoF2 a r k i
    exact ⟨mul_nonneg f0 g0,(mul_le_mul f2 g2 g0 (by norm_num)).trans_eq (by norm_num)⟩)
  exact abs_le.mpr ⟨by dsimp [covFibraF2]; linarith [mul_le_mul hf.2 hg.2 hg.1 (by norm_num)],by
    dsimp [covFibraF2]; linarith [mul_nonneg hf.1 hg.1]⟩

/-- Error L² del predictor de la covarianza condicional, con la cola del suceso bueno incluida. -/
theorem diferencia_cov_predictor_L2F2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0≤C ∧ ∀ n m : ℕ, N≤n → 1 ≤ m → (m:ℝ)+1 ≤ c*n → ∀ r : Fin (m+1), ∀ i j k : Fin n,
      i≠j → j≠k → i≠k →
      mediaRect (fun R : Rect (m+1) n => (covFibraF2 (borrar r) (cambioParF2 r j k) (cambioParF2 r k i) R-
        predictorQF2 (borrar r R) i j k)^2) ≤ C/(n:ℝ)^2 := by
  obtain ⟨NC,U,hU,hceldas⟩ := control_casillas_bueno casillas_por_insercion hc0 hc
  have hr : 0<2*(radioBueno c)^2 := by dsimp [radioBueno]; have hp := sub_pos.mpr hc; positivity
  obtain ⟨NB,hB⟩ := cola_polinomio_exponencial hr 1 2
  obtain ⟨NP,hP⟩ := exists_nat_ge (40/(1-c)^2)
  let M := 1/(1-c)
  have hM : 0≤M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  let K := 12*U+3*M
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨max NC (max NB NP), K^2+25,by positivity,?_⟩
  intro n m hn hm hmc r i j k hij hjk hik
  have hnP := hP.trans (show (NP:ℝ) ≤ n by exact_mod_cast (show NP≤n by omega))
  have hn0 : 0<(n:ℝ) := (div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hc))).trans_le hnP
  have hmn : m+1<n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0] : c*n<n)
  let d := (n:ℝ)-m
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hden : 1/d ≤ M/n := (div_le_div_iff₀ hd hn0).mpr (by dsimp [M,d]; rw [one_div_mul_eq_div,le_div_iff₀ (sub_pos.mpr hc)]; linarith)
  let g (R : Rect (m+1) n) := if EsBueno c R.val then (0:ℝ) else 1
  let f (R : Rect (m+1) n) := covFibraF2 (borrar r) (cambioParF2 r j k) (cambioParF2 r k i) R-predictorQF2 (borrar r R) i j k
  have hbg : mediaRect g ≤ 1/(n:ℝ)^2 := by
    have hb := prob_no_bueno hc hnP (show 1 ≤ m+1 by omega) (by exact_mod_cast hmc)
    rw [media_subtipo] at hb
    exact hb.trans (by simpa only [Real.rpow_two,one_mul,neg_mul] using hB n (by omega))
  have hh (R : Rect (m+1) n) : (f R)^2 ≤ (K/(n:ℝ))^2+25*g R := by
    by_cases hg : EsBueno c R.val
    · simp only [g,if_pos hg,mul_zero,add_zero]
      rw [← sq_abs (f R)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      apply (cov_cambios_predictorF2 R r i j k hij hjk hik (by omega) (div_nonneg hU hn0.le) (hceldas n m (by omega) hmc R hg r)).trans
      change 12*(U/n)+3/d ≤ K/n
      calc
        _ ≤ 12*(U/n)+3*(M/n) := by rw [show 3/d=3*(1/d) by ring]; gcongr
        _ = K/n := by dsimp [K]; ring
    · simp only [g,if_neg hg,mul_one]
      have hw : |f R|≤5 := (abs_sub ..).trans (by linarith [cov_rango R r i j k,Q_absolutoF2 R r i j k (by omega)])
      nlinarith [sq_abs (f R),pow_le_pow_left₀ (abs_nonneg _) hw 2,sq_nonneg (K/(n:ℝ))]
  have hmu := mediaRect_monoF2 hh
  rw [mediaRect_sumaF2,mediaRect_constF2 hmn.le,mediaRect_escalarF2] at hmu
  change mediaRect (fun R => (f R)^2) ≤ _
  calc
    _ ≤ (K/(n:ℝ))^2+25*mediaRect g := hmu
    _ ≤ (K/(n:ℝ))^2+25*(1/(n:ℝ)^2) := by gcongr
    _ = _ := by field_simp

/-- El término principal de dos saltos ponderados por el codegrado del menor. -/
theorem covarianza_ponderada_principalF2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0≤C ∧ ∀ n m : ℕ, N≤n → 1 ≤ m → (m:ℝ)+1 ≤ c*n → ∀ r : Fin (m+1), ∀ i j k : Fin n,
      i≠j → j≠k → i≠k → let z := (familiaBorradaF2 r n).centrado
      let x := ((m:ℝ)+1)/n
      |mediaRect (fun R => z i j R*covFibraF2 (borrar r) (cambioParF2 r j k) (cambioParF2 r k i) R)
        -(x*(1-x))^2| ≤ C/Real.sqrt n := by
  obtain ⟨NA,A,hA,ha⟩ := diferencia_cov_predictor_L2F2 hc0 hc
  obtain ⟨NB,B,hB,hb⟩ := predictor_borrado_principalF2 hc0 hc
  refine ⟨max 4 (max NA NB),4*Real.sqrt A+B,by positivity,?_⟩
  intro n m hn hm hmc r i j k hij hjk hik
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs : m+1<n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0] : c*n<n)
  let z := (familiaBorradaF2 r n).centrado i j
  let f (R : Rect (m+1) n) := covFibraF2 (borrar r) (cambioParF2 r j k) (cambioParF2 r k i) R
  let q (R : Rect (m+1) n) := predictorQF2 (borrar r R) i j k
  let X := mediaRect (fun R => z R*f R)
  let Y := mediaRect (fun R => z R*q R)
  have he : X-Y=mediaRect (fun R => z R*(f R-q R)) := by simp [X,Y,mediaRect,mul_sub,sum_sub_distrib,sub_div]
  have hdiff : |X-Y| ≤ (4*Real.sqrt A)/Real.sqrt n := by
    rw [he]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    apply (media_prod_cs z (fun R => f R-q R)).trans
    calc
      _ ≤ (16*n)*(A/(n:ℝ)^2) := mul_le_mul (varianza_borrada_para_predictorF2 r i j hij hm hs)
        (ha n m (by omega) hm hmc r i j k hij hjk hik) (by unfold mediaRect; positivity) (by positivity)
      _ = _ := by rw [div_pow,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hn0.le]; field_simp; ring
  have h := hb n m (by omega) hm hmc r i j k hij hjk hik
  change |X-_| ≤ _
  exact (abs_sub_le X Y _).trans ((add_le_add hdiff h).trans_eq (by rw [← add_div]))

end Erdos725.Articulo2
