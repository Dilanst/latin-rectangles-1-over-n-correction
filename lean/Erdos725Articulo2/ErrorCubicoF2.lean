import Erdos725Articulo2.CubicoF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem mediaRect_monoF2 {f g : Rect m n → ℝ} (h : ∀ R, f R ≤ g R) :
    mediaRect f ≤ mediaRect g :=
  div_le_div_of_nonneg_right (sum_le_sum fun R _ => h R) (Nat.cast_nonneg _)

theorem mediaRect_constF2 (hmn : m ≤ n) (x : ℝ) : mediaRect (fun _ : Rect m n => x) = x := by
  have hL : (L m n : ℝ) ≠ 0 := by exact_mod_cast (L_pos m n hmn).ne'
  unfold mediaRect
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  change (L m n : ℝ)*x/L m n = x
  field_simp

theorem abs_mediaRect_leF2 (f : Rect m n → ℝ) :
    |mediaRect f| ≤ mediaRect (fun R => |f R|) := by
  have hd : (0 : ℝ) ≤ L m n := Nat.cast_nonneg _
  simp only [mediaRect,abs_div,abs_of_nonneg hd]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) hd

theorem abs_mediaPar_le_en_fibra (f : Rect (m+1) n → Rect (m+1) n → ℝ) {C : ℝ}
    (hmn : m+1 ≤ n) (h : ∀ R r T, borrar r R = borrar r T → |f R T| ≤ C) :
    |mediaParReposicion f| ≤ C := by
  have hr (R : Rect (m+1) n) (r : Fin (m+1)) : |prom (borrar r) (f R) R| ≤ C := by
    have hF : (0 : ℝ) < (fibra (borrar r) R).card := by exact_mod_cast fibra_positiva (borrar r) R
    unfold prom
    rw [abs_div,abs_of_pos hF]
    apply (div_le_iff₀ hF).mpr
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun T hT => h R r T (mem_filter.mp hT).2.symm).trans_eq
      (by simp [nsmul_eq_mul,mul_comm]))
  have hp (R : Rect (m+1) n) : |promedioFilaF2 (fun r => prom (borrar r) (f R) R)| ≤ C := by
    have hM : 0 < (m : ℝ)+1 := by positivity
    rw [promedioFilaF2, abs_div,abs_of_pos hM]
    apply (div_le_iff₀ hM).mpr
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r _ => hr R r).trans_eq (by simp [nsmul_eq_mul,mul_comm]))
  exact (abs_mediaRect_leF2 _).trans ((mediaRect_monoF2 hp).trans_eq (mediaRect_constF2 hmn C))

theorem cota_salto_en_fibra (R T : Rect (m+1) n) (r : Fin (m+1))
    (he : borrar r R = borrar r T) {a b : Fin n} (hab : a ≠ b) : |deltaCodigoF2 a b R T| ≤ 2 := by
  have h1 := diferencia_codigo (mem_filter.mp R.property).2 r hab
  have h2 := diferencia_codigo (mem_filter.mp T.property).2 r hab
  change r.removeNth R.val = r.removeNth T.val at he
  rw [he] at h1
  have hh (S : Rect (m+1) n) (i j : Fin n) : 0 ≤ chi S.val r i j ∧ chi S.val r i j ≤ 1 := by
    unfold chi; split <;> norm_num
  unfold deltaCodigoF2 Zbar
  exact abs_le.mpr ⟨by linarith [(hh R a b).1,(hh R b a).1,(hh T a b).2,(hh T b a).2],
    by linarith [(hh R a b).2,(hh R b a).2,(hh T a b).1,(hh T b a).1]⟩

theorem tres_saltos_acotados (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hmn : m+1 ≤ n) :
    |mediaParReposicion (fun R T : Rect (m+1) n =>
      deltaCodigoF2 i j R T*deltaCodigoF2 j k R T*deltaCodigoF2 k i R T)| ≤ 8 := by
  apply abs_mediaPar_le_en_fibra _ hmn
  intro R r T he
  simp only [abs_mul]
  calc
    _ ≤ (2*2)*2 := mul_le_mul
      (mul_le_mul (cota_salto_en_fibra R T r he hij) (cota_salto_en_fibra R T r he hjk)
        (abs_nonneg _) (by norm_num)) (cota_salto_en_fibra R T r he hik.symm)
      (abs_nonneg _) (by norm_num)
    _ = 8 := by norm_num

theorem xi_absolutoF2 (R : Rect (m+1) n) {a b : Fin n} (hab : a ≠ b) (hm : m<n) :
    |xi R a b| ≤ 2 := by
  have hd : (0 : ℝ) < (n : ℝ)-m := sub_pos.mpr (by exact_mod_cast hm)
  have hh (r : Fin (m+1)) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
      |p-ancho R r a b/((n:ℝ)-m)| ≤ 1 := by
    have hw := ancho_rango R r a b hm.le
    simpa only [sub_zero] using abs_sub_le_of_le_of_le hp.1 hp.2 (div_nonneg hw.1 hd.le) ((div_le_one hd).mpr hw.2)
  simpa only [mul_one] using cota_xi R hm (u := 1)
    (fun r => ⟨hh r _ (rango_alfa R r hab), hh r _ (rango_alfa R r hab.symm)⟩)

theorem xi_buenaF2 (R : Rect (m+1) n) {a b : Fin n} (hab : a ≠ b) (hm : m<n) {u : ℝ} (hu : 0 ≤ u)
    (hh : ∀ r, ControlCasillas (borrar r R) ((n : ℝ)-m) u) : |xi R a b| ≤ 2*u := by
  apply cota_xi R hm
  intro r
  exact ⟨alfa_de_control R r hab hm hu (hh r),
    by simpa only [ancho_sim R r b a] using alfa_de_control R r hab.symm hm hu (hh r)⟩

/-- El término de error de la regresión de un par por dos codegrados centrados tiene media acotada. -/
theorem xi_por_dos_codigosF2 {c U : ℝ} (hU : 0 ≤ U) (hm : 1 ≤ m) (hmn : m+1<n)
    (i j a b d e : Fin n) (hij : i ≠ j) (hab : a ≠ b) (hde : d ≠ e)
    (hbueno : ∀ R : Rect (m+1) n, EsBueno c R.val → ∀ r, ControlCasillas (borrar r R) ((n:ℝ)-m) (U/n))
    (hmalo : mediaRect (fun R : Rect (m+1) n => if EsBueno c R.val then 0 else 1) ≤ 1/(n:ℝ)^2) :
    |mediaRect (fun R : Rect (m+1) n => xi R i j * Zbar R a b * Zbar R d e)| ≤ 2*U+2 := by
  let z (x y : Fin n) (R : Rect (m+1) n) := Zbar R x y
  let malo (R : Rect (m+1) n) : ℝ := if EsBueno c R.val then 0 else 1
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hpt (R : Rect (m+1) n) :
      |xi R i j * z a b R * z d e R| ≤ (U/n)*((z a b R)^2+(z d e R)^2) + (2*(n:ℝ)^2)*malo R := by
    rw [mul_assoc,abs_mul,abs_mul]
    by_cases hb : EsBueno c R.val
    · simp only [malo,if_pos hb,mul_zero,add_zero]
      have hx := xi_buenaF2 R hij (show m<n by omega) (div_nonneg hU hn.le) (hbueno R hb)
      have hzz : |z a b R| * |z d e R| ≤ ((z a b R)^2+(z d e R)^2)/2 := by
        nlinarith [sq_nonneg (|z a b R| - |z d e R|), sq_abs (z a b R),sq_abs (z d e R)]
      exact (mul_le_mul hx hzz (by positivity) (by positivity)).trans_eq (by ring)
    · simp only [malo,if_neg hb,mul_one]
      have hzz := mul_le_mul (cota_Zbar R a b hm hmn.le) (cota_Zbar R d e hm hmn.le)
        (abs_nonneg _) hn.le
      have hx := mul_le_mul (xi_absolutoF2 R hij (by omega)) hzz (by positivity) (by norm_num)
      have h0 : 0 ≤ (U/n)*((z a b R)^2+(z d e R)^2) := by positivity
      dsimp only [z] at *
      nlinarith
  have hh := (abs_mediaRect_leF2 _).trans (mediaRect_monoF2 hpt)
  simp only [mediaRect_sumaF2,mediaRect_escalarF2] at hh
  have h2 := add_le_add (segundo_Zbar_F2 a b hab hm hmn) (segundo_Zbar_F2 d e hde hm hmn)
  have hh1 := mul_le_mul_of_nonneg_left h2 (div_nonneg hU hn.le)
  have hh2 := mul_le_mul_of_nonneg_left hmalo (show 0 ≤ 2*(n:ℝ)^2 by positivity)
  have eq1 : U/n*((n:ℝ)+n) = 2*U := by field_simp; ring
  have eq2 : (2*(n:ℝ)^2)*(1/(n:ℝ)^2) = 2 := by field_simp
  rw [eq1] at hh1
  rw [eq2] at hh2
  exact hh.trans (add_le_add hh1 hh2)

end Erdos725.Articulo2
