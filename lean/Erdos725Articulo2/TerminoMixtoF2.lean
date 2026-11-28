import Erdos725Articulo2.OscilacionQF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

private theorem prom_mono_mem {A I : Type*} [Fintype A] [DecidableEq I] (u : A → I) (x : A)
    {f g : A → ℝ} (h : ∀ y, u y=u x → f y ≤ g y) : prom u f x ≤ prom u g x :=
  div_le_div_of_nonneg_right (sum_le_sum fun y hy => h y (mem_filter.mp hy).2) (Nat.cast_nonneg _)

private theorem abs_prom_mem {A I : Type*} [Fintype A] [DecidableEq I] (u : A → I) (x : A)
    {f : A → ℝ} {C : ℝ} (h : ∀ y, u y=u x → |f y| ≤ C) : |prom u f x| ≤ C := by
  apply abs_le.mpr
  constructor
  · exact (prom_constante u (-C) x).symm.le.trans (prom_mono_mem u x fun y hy => (abs_le.mp (h y hy)).1)
  · exact (prom_mono_mem u x fun y hy => (abs_le.mp (h y hy)).2).trans_eq (prom_constante u C x)

private theorem cov_absoluta (R : Rect (m+1) n) (r : Fin (m+1)) (i j k : Fin n) :
    |covFibraF2 (borrar r) (cambioParF2 r j k) (cambioParF2 r k i) R| ≤ 4 := by
  let u := borrar (n:=n) r
  let a := cambioParF2 (n:=n) r j k
  let b := cambioParF2 (n:=n) r k i
  have h (f : Rect (m+1) n → ℝ) (C : ℝ) (hf : ∀ T, 0 ≤ f T ∧ f T ≤ C) :
      0 ≤ prom u f R ∧ prom u f R ≤ C := by
    exact ⟨(prom_constante u 0 R).symm.le.trans (prom_mono_mem u R fun y _ => (hf y).1),
      (prom_mono_mem u R fun y _ => (hf y).2).trans_eq (prom_constante u C R)⟩
  have ha := h a 2 fun T => cambio_par_rangoF2 T r j k
  have hb := h b 2 fun T => cambio_par_rangoF2 T r k i
  have hab := h (fun T => a T*b T) 4 (fun T =>
    ⟨mul_nonneg (cambio_par_rangoF2 T r j k).1 (cambio_par_rangoF2 T r k i).1,
    (mul_le_mul (cambio_par_rangoF2 T r j k).2 (cambio_par_rangoF2 T r k i).2
      (cambio_par_rangoF2 T r k i).1 (by norm_num)).trans_eq (by norm_num)⟩)
  change |prom u (fun T=>a T*b T) R-prom u a R*prom u b R| ≤ 4
  exact abs_le.mpr ⟨by linarith [mul_le_mul ha.2 hb.2 hb.1 (by norm_num)],
    by linarith [mul_nonneg ha.1 hb.1]⟩

private theorem delta_fibra (R T : Rect (m+1) n) (r : Fin (m+1)) {a b : Fin n}
    (hab : a ≠ b) (he : borrar r T=borrar r R) :
    deltaCodigoF2 a b R T = cambioParF2 r a b R - cambioParF2 r a b T := by
  have h1 := diferencia_codigo (mem_filter.mp R.property).2 r hab
  have h2 := diferencia_codigo (mem_filter.mp T.property).2 r hab
  change r.removeNth T.val = r.removeNth R.val at he
  rw [he] at h2
  dsimp only [deltaCodigoF2,Zbar,cambioParF2]
  linarith

private theorem media_rect_puntual {f : Rect m n → ℝ} {C : ℝ} (hmn : m ≤ n) (h : ∀ R, |f R| ≤ C) :
    |mediaRect f| ≤ C := (abs_mediaRect_leF2 _).trans ((mediaRect_monoF2 h).trans_eq (mediaRect_constF2 hmn C))

private theorem media_resta (f g : Rect m n → ℝ) :
    mediaRect (fun R => f R-g R) = mediaRect f - mediaRect g := by simp [mediaRect,sum_sub_distrib,sub_div]

theorem termino_mixto_filaF2 (r : Fin (m+1)) (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hm : 1 ≤ m) (hmn : m+1<n) {c U M V : ℝ} (hU : 0≤U) (hV : 0≤V) (hM : (n:ℝ)/((n:ℝ)-m) ≤ M)
    (hbueno : ∀ R : Rect (m+1) n, EsBueno c R.val → ControlCasillas (borrar r R) ((n:ℝ)-m) (U/n))
    (hmalo : mediaRect (fun R : Rect (m+1) n => if EsBueno c R.val then 0 else 1) ≤ 1/(n:ℝ)^2)
    (hv : let t := fun R : Rect (m+1) n => (tripleColumnas R.val i j k : ℝ)
          mediaRect (fun R => (t R-mediaRect t)^2) ≤ V*n) :
    |mediaRect (fun R : Rect (m+1) n => prom (borrar r)
      (fun T => Zbar R i j * deltaCodigoF2 j k R T * deltaCodigoF2 k i R T) R)| ≤
      32+48*U+(40+2*V)*M := by
  let u := borrar (n:=n) r
  let z (R : Rect (m+1) n) := Zbar R i j
  let a := cambioParF2 (n:=n) r j k
  let b := cambioParF2 (n:=n) r k i
  let h := cambioParF2 (n:=n) r i j
  let w (R : Rect (m+1) n) := z R - h R
  let H (R : Rect (m+1) n) := prom u (fun T => (a R-a T)*(b R-b T)) R
  let K (R : Rect (m+1) n) := covFibraF2 u a b R
  let Q (R : Rect (m+1) n) := predictorQF2 (borrar r R) i j k
  let malo (R : Rect (m+1) n) : ℝ := if EsBueno c R.val then 0 else 1
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn2 : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2≤n by omega)
  have hdp : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hM0 : 0≤M := (div_nonneg hnp.le hdp.le).trans hM
  have hw (R T : Rect (m+1) n) (he : u R = u T) : w R = w T := by
    have de := delta_fibra R T r hij he.symm
    dsimp only [deltaCodigoF2] at de
    dsimp only [w,z,h]; linarith
  have hc (R : Rect (m+1) n) : |h R| ≤ 2 :=
    (abs_of_nonneg (cambio_par_rangoF2 R r i j).1).trans_le (cambio_par_rangoF2 R r i j).2
  have hw' (R : Rect (m+1) n) : |w R| ≤ 2*n :=
    (abs_sub _ _).trans (by linarith [cota_Zbar R i j hm hmn.le,hc R])
  have hH (R : Rect (m+1) n) : |H R| ≤ 4 := by
    apply abs_prom_mem
    intro T he
    change borrar r T = borrar r R at he
    rw [← delta_fibra R T r hjk he, ← delta_fibra R T r hik.symm he,abs_mul]
    exact (mul_le_mul (cota_salto_en_fibra R T r he.symm hjk)
      (cota_salto_en_fibra R T r he.symm hik.symm) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have herr (R : Rect (m+1) n) : |w R*(K R-Q R)| ≤ 24*U+6*M + (10*(n:ℝ)^2)*malo R := by
    rw [abs_mul]
    by_cases hb : EsBueno c R.val
    · simp only [malo,if_pos hb,mul_zero,add_zero]
      have he := cov_cambios_predictorF2 R r i j k hij hjk hik (show m<n by omega) (div_nonneg hU hnp.le) (hbueno R hb)
      have hh := mul_le_mul (hw' R) he (abs_nonneg _) (by positivity)
      apply hh.trans
      rw [show (2*(n:ℝ))*(12*(U/n)+3/((n:ℝ)-m)) = 24*U+6*((n:ℝ)/((n:ℝ)-m)) by field_simp; ring]
      linarith
    · simp only [malo,if_neg hb,mul_one]
      have hbound : |K R-Q R| ≤ 5 := (abs_sub _ _).trans (by
        linarith [cov_absoluta R r i j k,Q_absolutoF2 R r i j k (by omega)])
      have hh := mul_le_mul (hw' R) hbound (abs_nonneg _) (by positivity)
      nlinarith [mul_nonneg hnp.le (show 0 ≤ (n:ℝ)-1 by linarith)]
  have herror : |mediaRect (fun R => w R*(K R-Q R))| ≤ 24*U+6*M+10 := by
    have he := (abs_mediaRect_leF2 _).trans (mediaRect_monoF2 herr)
    rw [mediaRect_sumaF2,mediaRect_constF2 hmn.le,mediaRect_escalarF2] at he
    have hm' := mul_le_mul_of_nonneg_left hmalo (show 0≤10*(n:ℝ)^2 by positivity)
    have h10 : 10*(n:ℝ)^2*(1/(n:ℝ)^2)=10 := by field_simp
    rw [h10] at hm'
    change _*mediaRect malo ≤ 10 at hm'
    linarith
  have hQ : |mediaRect (fun R => z R*Q R)| ≤ (14+V)*M := by
    apply (media_Z_QF2 r i j k hij hjk hik hm hmn hv).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hcor : |mediaRect (fun R => h R*Q R)| ≤ 2 := by
    apply media_rect_puntual hmn.le
    intro R
    rw [abs_mul]
    simpa using mul_le_mul (hc R) (Q_absolutoF2 R r i j k (by omega)) (abs_nonneg _) (by norm_num)
  have hsal : |mediaRect (fun R => h R*H R)| ≤ 8 := by
    apply media_rect_puntual hmn.le
    intro R
    rw [abs_mul]
    exact (mul_le_mul (hc R) (hH R) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hl (R : Rect (m+1) n) : prom (borrar r)
      (fun T => Zbar R i j * deltaCodigoF2 j k R T * deltaCodigoF2 k i R T) R = w R*H R + h R*H R := by
    have he := prom_congr_fibraF2 u R (f := fun T => z R*deltaCodigoF2 j k R T*deltaCodigoF2 k i R T)
      (g := fun T => z R*((a R-a T)*(b R-b T))) (fun T he => by
        dsimp only
        rw [delta_fibra R T r hjk he,delta_fibra R T r hik.symm he]; dsimp only [a,b]; ring)
    rw [he,prom_escalarF2]
    dsimp only [w,H]; ring
  have hi : mediaRect (fun R => w R*H R) = mediaRect (fun R => w R*(2*K R)) := by
    unfold mediaRect
    rw [suma_covarianza_reposicionF2 u a b w hw]
  have he (R) : w R*(2*K R) = 2*(w R*(K R-Q R)) + 2*(z R*Q R) - 2*(h R*Q R) := by dsimp only [w]; ring
  simp only [hl,mediaRect_sumaF2,hi,he,media_resta,mediaRect_escalarF2]
  obtain ⟨a₁,a₂⟩ := abs_le.mp herror
  obtain ⟨b₁,b₂⟩ := abs_le.mp hQ
  obtain ⟨c₁,c₂⟩ := abs_le.mp hcor
  obtain ⟨s₁,s₂⟩ := abs_le.mp hsal
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

end Erdos725.Articulo2
