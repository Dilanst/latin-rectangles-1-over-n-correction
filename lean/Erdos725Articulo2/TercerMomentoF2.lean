import Erdos725Articulo2.TerminoMixtoF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

private theorem mediaPar_de_filas (H : Rect (m+1) n → Rect (m+1) n → ℝ) :
    mediaParReposicion H = promedioFilaF2 (fun r => mediaRect (fun R => prom (borrar r) (H R) R)) := by
  simp only [mediaParReposicion,mediaRect,promedioFilaF2,← sum_div,div_div]
  rw [sum_comm,mul_comm ((m:ℝ)+1)]

private theorem cota_promedio (f : Fin (m+1) → ℝ) {C : ℝ} (h : ∀ r, |f r| ≤ C) : |promedioFilaF2 f| ≤ C := by
  have hM : 0<(m:ℝ)+1 := by positivity
  rw [promedioFilaF2,abs_div,abs_of_pos hM]
  apply (div_le_iff₀ hM).mpr
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r _ => h r).trans_eq (by simp [nsmul_eq_mul,mul_comm]))

private theorem T_finito (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hm : 1 ≤ m) (hmn : m+1<n) {c U M V : ℝ} (hU : 0≤U) (hV : 0≤V) (hM : (n:ℝ)/((n:ℝ)-m) ≤ M)
    (hbueno : ∀ R : Rect (m+1) n, EsBueno c R.val → ∀ r, ControlCasillas (borrar r R) ((n:ℝ)-m) (U/n))
    (hmalo : mediaRect (fun R : Rect (m+1) n => if EsBueno c R.val then 0 else 1) ≤ 1/(n:ℝ)^2)
    (hv : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
          let t := fun R : Rect (m+1) n => (tripleColumnas R.val i j k : ℝ)
          mediaRect (fun R => (t R-mediaRect t)^2) ≤ V*n) :
    |mediaRect (fun R : Rect (m+1) n => Zbar R i j * Zbar R j k * Zbar R k i)| ≤
      (3*(32+48*U+(40+2*V)*M)+8+3*(2*U+2))*n := by
  let D := 32+48*U+(40+2*V)*M
  let K := 2*U+2
  let B := 3*D+8+3*K
  have hmi (a b d : Fin n) (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) :
      |mediaParReposicion (fun R T : Rect (m+1) n => Zbar R a b * deltaCodigoF2 b d R T * deltaCodigoF2 d a R T)| ≤ D := by
    rw [mediaPar_de_filas]
    apply cota_promedio
    exact fun r => termino_mixto_filaF2 r a b d hab hbd had hm hmn hU hV hM
      (fun R hR => hbueno R hR r) hmalo (hv a b d hab hbd had)
  have hx (a b d e f g : Fin n) (hab : a ≠ b) (hde : d ≠ e) (hfg : f ≠ g) :
      |mediaRect (fun R : Rect (m+1) n => xi R a b*Zbar R d e*Zbar R f g)| ≤ K :=
    xi_por_dos_codigosF2 hU hm hmn a b d e f g hab hde hfg hbueno hmalo
  let W := mediaRect (fun R : Rect (m+1) n => Zbar R i j*Zbar R j k*Zbar R k i)
  have hid := identidad_W i j k hij hjk hik hm (by omega : m<n)
  dsimp only at hid
  simp only [mediaPar_resta,mediaPar_suma,mediaRect_sumaF2] at hid
  have habs : |3*lambda m n*W| ≤ B := by
    obtain ⟨p1,q1⟩ := abs_le.mp (hmi i j k hij hjk hik)
    obtain ⟨p2,q2⟩ := abs_le.mp (hmi j k i hjk hik.symm hij.symm)
    obtain ⟨p3,q3⟩ := abs_le.mp (hmi k i j hik.symm hij hjk.symm)
    obtain ⟨p4,q4⟩ := abs_le.mp (tres_saltos_acotados i j k hij hjk hik hmn.le)
    obtain ⟨p5,q5⟩ := abs_le.mp (hx i j j k k i hij hjk hik.symm)
    obtain ⟨p6,q6⟩ := abs_le.mp (hx j k k i i j hjk hik.symm hij)
    obtain ⟨p7,q7⟩ := abs_le.mp (hx k i i j j k hik.symm hij hjk)
    change 3*lambda m n*W = _ at hid
    dsimp only [B]
    exact abs_le.mpr ⟨by linarith only [hid,p1,p2,p3,q4,q5,q6,q7], by linarith only [hid,q1,q2,q3,p4,p5,p6,p7]⟩
  have hN : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hMN : (m:ℝ)+1 ≤ n := by exact_mod_cast hmn.le
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hM' : 0<(m:ℝ)+1 := by positivity
  have hd : 0<(n:ℝ)-m := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hl : 0<lambda m n := div_pos (by linarith) (mul_pos hM' hd)
  have hcoeff : 1 ≤ (n:ℝ)*(3*lambda m n) := by
    unfold lambda
    rw [← mul_div_assoc,← mul_div_assoc, le_div_iff₀ (mul_pos hM' hd)]
    have hh := mul_le_mul hMN (show (n:ℝ)-m ≤ (n:ℝ)-1 by linarith) hd.le (Nat.cast_nonneg _)
    nlinarith [mul_pos (show 0<(n:ℝ) by linarith) (sub_pos.mpr hN)]
  rw [abs_mul,abs_of_pos (mul_pos (by norm_num) hl)] at habs
  change |W| ≤ B*n
  calc
    _ ≤ ((n:ℝ)*(3*lambda m n))*|W| := by simpa using mul_le_mul_of_nonneg_right hcoeff (abs_nonneg W)
    _ = n*((3*lambda m n)*|W|) := mul_assoc _ _ _
    _ ≤ n*B := mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

/-- Primer orden del momento cúbico centrado bajo la ley uniforme, a altura m+1. -/
theorem tercer_momento_Zbar_F2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m : ℝ)+1 ≤ c*n →
      ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      |mediaRect (fun R : Rect (m+1) n => Zbar R i j * Zbar R j k * Zbar R k i)| ≤ C*n := by
  obtain ⟨nC,U,hU,hceldas⟩ := control_casillas_bueno casillas_por_insercion hc0 hc
  obtain ⟨nV,V,hV,hvar⟩ := varianza_triple_lineal hc0 hc
  have ha : 0 < 2*(radioBueno c)^2 := by dsimp [radioBueno]; have hp := sub_pos.mpr hc; positivity
  obtain ⟨nB,hB⟩ := cola_polinomio_exponencial ha 1 2
  obtain ⟨nT,hT⟩ := exists_nat_ge (40/(1-c)^2)
  let M := 1/(1-c)
  have hM0 : 0≤M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  refine ⟨max nC (max nV (max nB nT)), 3*(32+48*U+(40+2*V)*M)+8+3*(2*U+2), by positivity, ?_⟩
  intro n m hn hm hmc i j k hij hjk hik
  have hnT := hT.trans (show (nT:ℝ) ≤ n by exact_mod_cast (show nT ≤ n by omega))
  have hn0 : (0:ℝ)<n := (div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hc))).trans_le hnT
  have hmn : m+1<n := by exact_mod_cast (show (m:ℝ)+1 < n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have hmc' : ((m+1:ℕ):ℝ) ≤ c*n := by simpa only [Nat.cast_succ] using hmc
  have hM : (n:ℝ)/((n:ℝ)-m) ≤ M := by
    apply (div_le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (show m<n by omega))) (sub_pos.mpr hc)).mpr
    linarith
  have hb := prob_no_bueno hc hnT (show 1 ≤ m+1 by omega) hmc'
  rw [media_subtipo] at hb
  have hmalo : mediaRect (fun R : Rect (m+1) n => if EsBueno c R.val then 0 else 1) ≤ 1/(n:ℝ)^2 := by
    apply hb.trans
    simpa only [Real.rpow_two,one_mul,neg_mul] using hB n (by omega)
  apply T_finito i j k hij hjk hik hm hmn hU hV hM (hceldas n m (by omega) hmc) hmalo
  intro a b d hab hbd had
  have hv := hvar n (m+1) (by omega) (by omega) hmc' a b d hab hbd had
  simpa only [media_subtipo,mediaRect] using hv

end Erdos725.Articulo2
