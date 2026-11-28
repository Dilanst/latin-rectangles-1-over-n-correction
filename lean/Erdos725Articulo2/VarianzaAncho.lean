import Erdos725Articulo2.TercerMomentoF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

private theorem cota_chi (R : Rect (m+1) n) (r : Fin (m+1)) (i j : Fin n) :
    0 ≤ chi R.val r i j ∧ chi R.val r i j ≤ 1 := by unfold chi; split <;> norm_num

private theorem lipschitz_bernoulli {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |a*(1-a)-b*(1-b)| ≤ |a-b| := by
  rw [show a*(1-a)-b*(1-b)=(a-b)*(1-a-b) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)


/-- La parte lineal centrada se conserva antes de promediar el descenso. -/
theorem ancho_firmado_F2 (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j)
    (hmn : m+1<n) :
    |ancho R r i j-((n:ℝ)-m)*(((m:ℝ)+1)/n)+Zbar R i j| ≤ 2 := by
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hN1 : (0:ℝ)<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hM : (m:ℝ)+1 ≤ n := by exact_mod_cast hmn.le
  have hd : (0:ℝ)<(n:ℝ)-m := by linarith
  let e : ℝ := ((m:ℝ)+1)*m/(n*((n:ℝ)-1))
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := by
    apply (div_le_one (mul_pos hN hN1)).mpr
    exact mul_le_mul hM (by linarith) (Nat.cast_nonneg _) hN.le
  have he : ancho R r i j - ((n:ℝ)-m)*(((m:ℝ)+1)/n) =
      -Zbar R i j + (chi R.val r i j + chi R.val r j i - 1 - e) := by
    have hx := diferencia_codigo (mem_filter.mp R.property).2 r hij
    unfold ancho borrar Zbar centro
    dsimp only [e]
    field_simp [hN.ne',hN1.ne'] at ⊢
    linear_combination ((n:ℝ)*((n:ℝ)-1))*hx
  have hmain : |chi R.val r i j + chi R.val r j i - 1 - e| ≤ 2 := by
    obtain ⟨a,b⟩ := cota_chi R r i j
    obtain ⟨u,v⟩ := cota_chi R r j i
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [he,show -Zbar R i j + _ + Zbar R i j = chi R.val r i j + chi R.val r j i - 1 - e by ring]
  exact hmain 


private theorem bernoulli_corr {x y z D : ℝ} (_hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hD : 0<D) (h : |D*(x-y)+z| ≤ 2) :
    |x*(1-x)-y*(1-y)+(1-2*y)*z/D| ≤ 2/D+(2*z^2+8)/D^2 := by
  have he : |(x-y)+z/D| ≤ 2/D := by
    rw [show x-y+z/D=(D*(x-y)+z)/D by field_simp,abs_div,abs_of_pos hD]
    exact div_le_div_of_nonneg_right h hD.le
  have hs : (D*(x-y))^2 ≤ 2*z^2+8 := by
    have h1 : (D*(x-y)+z)^2 ≤ 2^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr h
    nlinarith [sq_nonneg (D*(x-y)+2*z)]
  have hq : (x-y)^2 ≤ (2*z^2+8)/D^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    nlinarith only [hs]
  have ha : |1-2*y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩
  rw [show x*(1-x)-y*(1-y)+(1-2*y)*z/D = (1-2*y)*(x-y+z/D) - (x-y)^2 by ring]
  calc
    _ ≤ |1-2*y| * |x-y+z/D| + (x-y)^2 := by
      have hh := abs_sub ((1-2*y)*(x-y+z/D)) ((x-y)^2)
      rw [abs_of_nonneg (sq_nonneg (x-y)),abs_mul] at hh
      exact hh
    _ ≤ 1*(2/D) + _ := add_le_add (mul_le_mul ha he (abs_nonneg _) zero_le_one) hq
    _ = _ := by ring


theorem media_bernoulli_ancho_F2 (r : Fin (m+1)) {i j : Fin n} (hij : i ≠ j)
    (hm : 1 ≤ m) (hmn : m+1<n) {M : ℝ} (hM : (n:ℝ)/((n:ℝ)-m) ≤ M) :
    let x := fun R : Rect (m+1) n => ancho R r i j/((n:ℝ)-m)
    let y := ((m:ℝ)+1)/n
    |mediaRect (fun R => x R*(1-x R))-y*(1-y)| ≤ (2*M+10*M^2)/n := by
  intro x y
  let D := (n:ℝ)-m
  let z := fun R : Rect (m+1) n => Zbar R i j
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have hd : 0<D := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hM0 : 0≤M := (div_nonneg hn0.le hd.le).trans hM
  have hy : 0 ≤ y ∧ y ≤ 1 := ⟨by dsimp [y]; positivity, (div_le_one hn0).mpr (by exact_mod_cast hmn.le)⟩
  let t := (1-2*y)/D
  have hpoint (R : Rect (m+1) n) :
      |x R*(1-x R)+(-y*(1-y))+t*z R| ≤ (2/D+8/D^2)+(2/D^2)*(z R)^2 := by
    have hx := ancho_rango R r i j (by omega : m≤n)
    have hxx : 0 ≤ x R ∧ x R ≤ 1 := ⟨div_nonneg hx.1 hd.le,(div_le_one hd).mpr hx.2⟩
    have he := ancho_firmado_F2 R r hij hmn
    have hh : |D*(x R-y)+z R| ≤ 2 := by
      rw [show D*(x R-y)+z R = ancho R r i j-D*y+z R by change D*(ancho R r i j/D-y)+z R=_; rw [mul_sub,mul_div_cancel₀ _ hd.ne']]
      exact he
    convert bernoulli_corr hxx hy hd hh using 1 <;> dsimp [t] <;> ring_nf
  have h := (abs_mediaRect_leF2 _).trans (mediaRect_monoF2 hpoint)
  simp only [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le] at h
  have hz : mediaRect z = 0 := media_Zbar_ceroF2 i j hij hmn.le
  rw [hz,mul_zero,add_zero,neg_mul,← sub_eq_add_neg] at h
  have hv := segundo_Zbar_F2 i j hij hm hmn
  have h1 : 1/D ≤ M/n := by
    rw [div_le_div_iff₀ hd hn0]; simpa only [one_mul] using (div_le_iff₀ hd).mp hM
  have h2 := pow_le_pow_left₀ (by positivity : 0≤1/D) h1 2
  have h2' : 1/D^2 ≤ M^2/(n:ℝ)^2 := by simpa only [div_pow,one_pow] using h2
  have hA : 0 ≤ 2/D^2 := by positivity
  calc
    _ ≤ _ := h
    _ ≤ (2/D+8/D^2)+(2/D^2)*n := by gcongr
    _ = 2*(1/D)+(8+2*(n:ℝ))*(1/D^2) := by ring
    _ ≤ 2*(M/n)+(8+2*(n:ℝ))*(M^2/(n:ℝ)^2) := by gcongr
    _ ≤ 2*(M/n)+ (10*(n:ℝ))*(M^2/(n:ℝ)^2) := by gcongr; linarith
    _ = _ := by field_simp

end Erdos725.Articulo2
