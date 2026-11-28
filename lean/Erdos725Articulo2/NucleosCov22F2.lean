import Erdos725Articulo2.ProyeccionCov22F2
import Erdos725Articulo2.TercerMomentoF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem nucleo_diagonal_cov22F2 (R : Rect (m+1) n) (r : Fin (m+1)) (i j : Fin n) :
    covFibraF2 (borrar r) (cambioParF2 r i j) (cambioParF2 r i j) R = Vfila R r i j := by
  let a (T : Rect (m+1) n) := chi T.val r i j
  let b (T : Rect (m+1) n) := chi T.val r j i
  have hp (T) : (a T+b T)*(a T+b T) = a T+b T + 2*(a T*b T) := by
    dsimp only [a,b,chi]; split_ifs <;> norm_num
  change prom (borrar r) (fun T => (a T+b T)*(a T+b T)) R -
    prom (borrar r) (fun T => a T+b T) R * prom (borrar r) (fun T => a T+b T) R = _
  simp only [hp,prom_sumaF2,prom_escalarF2]
  change _ = alfa R r i j*(1-alfa R r i j)+alfa R r j i*(1-alfa R r j i)+
    2*(conjunta R r i j-alfa R r i j*alfa R r j i)
  change (alfa R r i j+alfa R r j i+2*conjunta R r i j)-
    (alfa R r i j+alfa R r j i)*(alfa R r i j+alfa R r j i)=_
  ring

private theorem integrar_cota {c A : ℝ} {i j : Fin n} (hij : i≠j) (hm : 1 ≤ m) (hs : m+1<n)
    (F : Rect (m+1) n → ℝ) (hf : ∀ R, |F R| ≤ 10)
    (hg : ∀ R, EsBueno c R.val → |F R| ≤ A*(1+|Zbar R i j|)/n)
    (hb : mediaRect (fun R : Rect (m+1) n => if EsBueno c R.val then 0 else 1) ≤ 1/(n:ℝ)^2) :
    mediaRect (fun R => (F R)^2) ≤ (4*A^2+100)/n := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  let I (R : Rect (m+1) n) : ℝ := if EsBueno c R.val then 0 else 1
  have hp (R) : (F R)^2 ≤ (2*A^2/(n:ℝ)^2)*(1+(Zbar R i j)^2)+100*I R := by
    by_cases h : EsBueno c R.val
    · simp only [I,if_pos h,mul_zero,add_zero]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hg R h) 2
      rw [sq_abs,div_pow,mul_pow] at hsq
      refine hsq.trans ?_
      rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right (sq_pos_of_pos hn0)]
      have he : (1+|Zbar R i j|)^2 ≤ 2*(1+(Zbar R i j)^2) := by
        nlinarith [sq_nonneg (1-|Zbar R i j|),sq_abs (Zbar R i j)]
      exact (mul_le_mul_of_nonneg_left he (sq_nonneg A)).trans_eq (by ring)
    · simp only [I,if_neg h,mul_one]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hf R) 2
      rw [sq_abs] at hsq
      linarith [show 0 ≤ (2*A^2/(n:ℝ)^2)*(1+(Zbar R i j)^2) by positivity]
  have hh := mediaRect_monoF2 hp
  simp only [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hs.le] at hh
  have h1 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) (segundo_Zbar_F2 i j hij hm hs))
    (show 0 ≤ 2*A^2/(n:ℝ)^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 100)
  refine hh.trans ((add_le_add h1 h2).trans ?_)
  rw [div_mul_eq_mul_div,show 100*(1/(n:ℝ)^2)=100/(n:ℝ)^2 by ring,←add_div,
    div_le_div_iff₀ (sq_pos_of_pos hn0) hn0]
  have hnn : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn)]
  nlinarith only [mul_le_mul_of_nonneg_left hnn (sq_nonneg A),hnn]

/-- En una fila borrada, las covarianzas condicionales disjuntas y diagonales admiten
un predictor constante con varianza de error O(1/n). -/
theorem nucleos_cov22_F2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
      ∀ (r : Fin (m+1)) (i j k l : Fin n), i≠j → k≠l → i≠k → i≠l → j≠k → j≠l →
      let K := fun a b e g => covFibraF2 (borrar (n:=n) r) (cambioParF2 r a b) (cambioParF2 r e g)
      let t := ((m:ℝ)+1)/n
      mediaRect (fun R => (K i j k l R-0)^2) ≤ C/n ∧
      mediaRect (fun R => (K i j i j R-2*t*(1-t))^2) ≤ C/n := by
  obtain ⟨nC,U,hU,hcells⟩ := control_casillas_bueno casillas_por_insercion hc0 hc
  have ha : 0<2*(radioBueno c)^2 := by dsimp [radioBueno]; have hp := sub_pos.mpr hc; positivity
  obtain ⟨nB,hB⟩ := cola_polinomio_exponencial ha 1 2
  obtain ⟨nT,hT⟩ := exists_nat_ge (40/(1-c)^2)
  let M := 1/(1-c)
  have hM0 : 0 ≤ M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  let A := 12*U+6*M
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨nC+nB+nT+1,4*A^2+100,by positivity,?_⟩
  intro n m hn hm hmc r i j k l hij hkl hik hil hjk hjl K t
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hTn := hT.trans (show (nT:ℝ) ≤ n by exact_mod_cast (show nT ≤ n by omega))
  have hs : m+1<n := by exact_mod_cast (show (m:ℝ)+1<n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have hd : 0<(n:ℝ)-m := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hM : (n:ℝ)/((n:ℝ)-m) ≤ M := (div_le_div_iff₀ hd (sub_pos.mpr hc)).mpr (by linarith)
  have hb := prob_no_bueno hc hTn (show 1 ≤ m+1 by omega) (show ((m+1:ℕ):ℝ) ≤ c*n by simpa using hmc)
  rw [media_subtipo] at hb
  have hbad : mediaRect (fun R : Rect (m+1) n => if EsBueno c R.val then 0 else 1) ≤ 1/(n:ℝ)^2 :=
    hb.trans (by simpa only [Real.rpow_two,one_mul,neg_mul] using hB n (by omega))
  have hg := hcells n m (by omega) hmc
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast hs.le)
  have hv : |2*t*(1-t)| ≤ 2 := by
    rw [abs_of_nonneg (by positivity [sub_nonneg.mpr ht1])]
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1),sq_nonneg t]
  constructor
  · apply integrar_cota hij hm hs _ (fun R => by simpa using (cov_cambios_rango_cov22F2 R r i j k l).trans (by norm_num : (8:ℝ) ≤ 10)) _ hbad
    intro R hR
    rw [sub_zero]
    have hx := cov_pares_distintos_F2 R r i j k l hij hkl hik hil hjk hjl (by omega) (div_nonneg hU hn0.le) (hg R hR r)
    change |K i j k l R| ≤ _ at hx
    refine hx.trans ?_
    rw [le_div_iff₀ hn0,add_mul,mul_assoc,div_mul_cancel₀ _ hn0.ne',
      show 4/((n:ℝ)-m)*n=4*((n:ℝ)/((n:ℝ)-m)) by ring]
    dsimp only [A]
    nlinarith only [hM,hM0,mul_nonneg hA (abs_nonneg (Zbar R i j))]
  · apply integrar_cota hij hm hs _ (fun R => (abs_sub _ _).trans (by linarith only [cov_cambios_rango_cov22F2 R r i j i j,hv])) _ hbad
    intro R hR
    have h1 := cota_buena_puntual R r hij hm hs.le hU hM (hg R hR)
    have h2 := xi_buenaF2 R hij (by omega) (div_nonneg hU hn0.le) (hg R hR)
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (Zbar R i j))
    have he : K i j i j R-2*t*(1-t) = ((Vfila R r i j-Zbar R i j*xi R i j)-2*t*(1-t))+Zbar R i j*xi R i j := by
      dsimp only [K]; rw [nucleo_diagonal_cov22F2]; ring
    rw [he]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    refine (add_le_add h1 h3).trans ?_
    rw [show |Zbar R i j| * (2*(U/n))=(2*U*|Zbar R i j|)/n by ring,←add_div,div_le_div_iff_of_pos_right hn0]
    dsimp only [A]
    nlinarith only [hU,hM0,mul_nonneg hU (abs_nonneg (Zbar R i j)),mul_nonneg hM0 (abs_nonneg (Zbar R i j))]

end Erdos725.Articulo2
