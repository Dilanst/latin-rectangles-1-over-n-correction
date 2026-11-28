import Erdos725Articulo2.VarianzaAncho

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

private theorem lipschitz_bernoulli {a b : ℝ} (ha : 0  ≤  a) (ha' : a  ≤  1) (hb : 0  ≤  b) (hb' : b  ≤  1) :
    |a*(1-a)-b*(1-b)|  ≤  |a-b| := by
  rw [show a*(1-a)-b*(1-b)=(a-b)*(1-a-b) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)



private theorem compara_Vfila (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i  ≠  j)
    (hmn : m<n) {c U : ℝ} (hU : 0 ≤ U)
    (hbueno : EsBueno c R.val  →  ControlCasillas (borrar r R) ((n:ℝ)-m) (U/n)) :
    let x := ancho R r i j/((n:ℝ)-m)
    |Vfila R r i j - 2*x*(1-x)|  ≤  8*U/n + 6*(if EsBueno c R.val then 0 else 1) := by
  classical
  intro x
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hd : (0:ℝ)<(n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hmn)
  have hx := ancho_rango R r i j hmn.le
  have hx0 : 0 ≤ x := div_nonneg hx.1 hd.le
  have hx1 : x ≤ 1 := (div_le_one hd).mpr hx.2
  obtain ⟨ha,ha'⟩ := rango_alfa R r hij
  obtain ⟨hb,hb'⟩ := rango_alfa R r hij.symm
  unfold Vfila
  by_cases hG : EsBueno c R.val
  · simp only [if_pos hG,mul_zero,add_zero]
    have hu := div_nonneg hU hn.le
    have h1 := (lipschitz_bernoulli ha ha' hx0 hx1).trans (alfa_de_control R r hij hmn hu (hbueno hG))
    have h2 := alfa_de_control R r hij.symm hmn hu (hbueno hG)
    rw [ancho_sim R r j i] at h2
    have h3 := (lipschitz_bernoulli hb hb' hx0 hx1).trans h2
    obtain ⟨a,b⟩ := abs_le.mp h1
    obtain ⟨e,f⟩ := abs_le.mp h3
    obtain ⟨p,q⟩ := abs_le.mp (kappa_de_control R r hij hmn hu (hbueno hG))
    rw [mul_div_assoc, mul_assoc (2:ℝ)]
    apply abs_le.mpr; constructor <;> linarith only [a,b,e,f,p,q]
  · simp only [if_neg hG,mul_one]
    have hk := abs_le.mp (rango_kappa R r hij)
    have hu : 0 ≤ 8*U/n := by positivity
    have hbern (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ t*(1-t) ∧ t*(1-t) ≤ 1 :=
      ⟨mul_nonneg ht (sub_nonneg.mpr ht'),(mul_le_one₀ ht' (sub_nonneg.mpr ht') (by linarith))⟩
    have h1 := hbern _ ha ha'; have h2 := hbern _ hb hb'; have h3 := hbern _ hx0 hx1
    apply abs_le.mpr; constructor <;> linarith

theorem media_Vfila_F2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n  →  1 ≤ m  →  (m:ℝ)+1 ≤ c*n  → 
    ∀ i j : Fin n, i ≠ j  → 
      |VarianzaFila.mediaFilas (fun R : Rect (m+1) n => fun r => Vfila R r i j)-
        2*(((m:ℝ)+1)/n)*(1-((m:ℝ)+1)/n)|  ≤  C/(n:ℝ) := by
  classical
  obtain ⟨nC,U,hU,hceldas⟩ := control_casillas_bueno casillas_por_insercion hc0 hc
  have ha : 0 < 2*(radioBueno c)^2 := by dsimp [radioBueno]; have hp := sub_pos.mpr hc; positivity
  obtain ⟨nB,hB⟩ := cola_polinomio_exponencial ha 1 2
  obtain ⟨nT,hT⟩ := exists_nat_ge (40/(1-c)^2)
  let M := 1/(1-c)
  have hM0 : 0 ≤ M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  refine ⟨max nC (max nB nT), 8*U+6+2*(2*M+10*M^2), by positivity, ?_⟩
  intro n m hn hm hmc i j hij
  have hnT := hT.trans (show (nT:ℝ)  ≤  n by exact_mod_cast (show nT  ≤  n by omega))
  have hn0 : (0:ℝ)<n := (div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hc))).trans_le hnT
  have hmn : m+1<n := by exact_mod_cast (show (m:ℝ)+1 < n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have hmc' : ((m+1:ℕ):ℝ)  ≤  c*n := by simpa only [Nat.cast_succ] using hmc
  have hM : (n:ℝ)/((n:ℝ)-m)  ≤  M := by
    apply (div_le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (show m<n by omega))) (sub_pos.mpr hc)).mpr
    linarith
  have hb := prob_no_bueno hc hnT (show 1  ≤  m+1 by omega) hmc'
  rw [media_subtipo] at hb
  have hmalo : mediaRect (fun R : Rect (m+1) n => if EsBueno c R.val then 0 else 1)  ≤  1/(n:ℝ)^2 := by
    apply hb.trans
    simpa only [Real.rpow_two,one_mul,neg_mul] using hB n (by omega)
  let a := ((m:ℝ)+1)/n
  let T := fun R : Rect (m+1) n => if EsBueno c R.val then (0:ℝ) else 1
  have hN1 : 1  ≤  (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hbad' : mediaRect T  ≤  1/(n:ℝ) := hmalo.trans
    (div_le_div_of_nonneg_left zero_le_one hn0 (by nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hN1)]))
  let f := fun r : Fin (m+1) => mediaRect (fun R : Rect (m+1) n => Vfila R r i j)
  let C := 8*U+6+2*(2*M+10*M^2)
  have hh (r : Fin (m+1)) : |f r-2*a*(1-a)|  ≤  C/n := by
    let x := fun R : Rect (m+1) n => ancho R r i j/((n:ℝ)-m)
    let A := mediaRect (fun R => x R*(1-x R))
    have hp := fun R : Rect (m+1) n => compara_Vfila R r hij (by omega : m<n) hU
      (fun hG => hceldas n m (by omega) hmc R hG r)
    have h := (abs_mediaRect_leF2 _).trans (mediaRect_monoF2 hp)
    have hlin : mediaRect (fun R : Rect (m+1) n => Vfila R r i j-2*(x R*(1-x R)))= f r - 2*A := by
      dsimp only [f,A,mediaRect]; rw [sum_sub_distrib,← mul_sum]; ring
    simp only [mul_assoc (2:ℝ),mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le] at h
    have hAx := media_bernoulli_ancho_F2 r hij hm hmn hM
    change |A-a*(1-a)|  ≤  (2*M+10*M^2)/n at hAx
    change |mediaRect (fun R => Vfila R r i j-2*(x R*(1-x R)))| ≤ _ at h
    rw [hlin] at h
    change |f r-2*A|  ≤  8*U/n+6*mediaRect T at h
    obtain ⟨p,q⟩ := abs_le.mp h
    obtain ⟨u,v⟩ := abs_le.mp hAx
    dsimp only [C]; rw [add_div,add_div,mul_div_assoc (2:ℝ)]
    rw [mul_assoc (2:ℝ),show (6:ℝ)/n=6*(1/(n:ℝ)) by ring]
    apply abs_le.mpr; constructor <;> linarith only [p,q,u,v,hbad']
  have hmean : VarianzaFila.mediaFilas (fun R : Rect (m+1) n => fun r => Vfila R r i j) =
      (∑ r, f r)/((m:ℝ)+1) := by
    dsimp [VarianzaFila.mediaFilas,f,mediaRect]
    rw [sum_comm,← sum_div,div_div,Nat.cast_succ]
  rw [hmean]
  change |(∑ r, f r)/((m:ℝ)+1)-2*a*(1-a)|  ≤  C/n
  have hMpos : 0<(m:ℝ)+1 := by positivity
  rw [show (∑ r, f r)/((m:ℝ)+1)-2*a*(1-a) =
      (∑ r, (f r-2*a*(1-a)))/((m:ℝ)+1) by
    rw [sum_sub_distrib]; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    field_simp,abs_div,abs_of_pos hMpos]
  apply (div_le_iff₀ hMpos).mpr
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r _ => hh r).trans_eq (by simp [nsmul_eq_mul,mul_comm]))

end Erdos725.Articulo2
