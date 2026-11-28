import Erdos725Articulo2.Cov22CentradaF2
import Erdos725Articulo2.TrazasF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

noncomputable def covRectFisicaF2 (u v : Rect m n→ℝ) :=
  mediaRect (fun R => (u R-mediaRect u)*(v R-mediaRect v))

theorem mediaRect_resta_cov22F2 (u v : Rect m n→ℝ) : mediaRect (fun R => u R-v R)=mediaRect u-mediaRect v := by
  simp only [mediaRect,sum_sub_distrib,sub_div]

theorem covRect_un_ladoF2 (u v : Rect m n→ℝ) (hs : m ≤ n) :
    covRectFisicaF2 u v = mediaRect (fun R => (v R-mediaRect v)*u R) := by
  let w (R) := v R-mediaRect v
  have hw : mediaRect w=0 := by
    change mediaRect (fun R => v R-mediaRect v)=0
    rw [mediaRect_resta_cov22F2,mediaRect_constF2 hs,sub_self]
  have hp (R) : (u R-mediaRect u)*w R = w R*u R-mediaRect u*w R := by ring
  change mediaRect (fun R => (u R-mediaRect u)*w R)=_
  simp only [hp,mediaRect_resta_cov22F2,mediaRect_escalarF2,hw,mul_zero,sub_zero]
  rfl

private theorem cs_modulo (u v : Rect m n→ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : mediaRect (fun R => (u R)^2) ≤ A^2) (h2 : mediaRect (fun R => (v R)^2) ≤ B^2) :
    |mediaRect (fun R => u R*v R)| ≤ A*B := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hA hB)).mp
  rw [sq_abs,mul_pow]
  exact (cs_mediaRect_covF2 u v).trans (mul_le_mul h1 h2 (by unfold mediaRect; positivity) (sq_nonneg _))

private theorem traslada_cov {i j k l : Fin n} (hij : i≠j) (hkl : k≠l) (hm : 1 ≤ m) (hs : m+1<n)
    {t : ℝ} (ht : |t| ≤ 1) :
    let z (a b : Fin n) (R : Rect (m+1) n) := Zbar R a b
    let q (a b : Fin n) (R : Rect (m+1) n) := (z a b R)^2
    |covRectFisicaF2 (fun R => (z i j R-t)^2) (fun R => (z k l R-t)^2)-
      covRectFisicaF2 (q i j) (q k l)| ≤ 8*(n:ℝ)*Real.sqrt n := by
  intro z q
  let Q (a b : Fin n) (R : Rect (m+1) n) := q a b R-mediaRect (q a b)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hr := Real.sqrt_nonneg (n:ℝ)
  have hsqrt := Real.sq_sqrt hn
  have hn1 : (1:ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hn).mpr (by norm_num; exact_mod_cast (show 1 ≤ n by omega))
  have h1 (a b e g : Fin n) (hab : a≠b) (heg : e≠g) :
      |mediaRect (fun R => Q a b R*z e g R)| ≤ (n:ℝ)*Real.sqrt n :=
    cs_modulo _ _ hn hr (varianza_cuadrado_covF2 hab hs) (by rw [hsqrt]; exact segundo_Zbar_F2 e g heg hm hs)
  have h2 : |mediaRect (fun R => z i j R*z k l R)| ≤ (n:ℝ)*Real.sqrt n := by
    have hh := cs_modulo (z i j) (z k l) hr hr (by rw [hsqrt]; exact segundo_Zbar_F2 i j hij hm hs) (by rw [hsqrt]; exact segundo_Zbar_F2 k l hkl hm hs)
    rw [←sq,hsqrt] at hh
    exact hh.trans (le_mul_of_one_le_right hn hn1)
  have hcen (a b : Fin n) (hab : a≠b) (R : Rect (m+1) n) :
      (z a b R-t)^2-mediaRect (fun T => (z a b T-t)^2) = Q a b R-2*t*z a b R := by
    have hp (T) : (z a b T-t)^2 = q a b T+(-2*t)*z a b T+t^2 := by dsimp only [q]; ring
    simp only [hp,mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hs.le]
    have hz : mediaRect (z a b) = 0 := media_Zbar_ceroF2 a b hab hs.le
    rw [hz]
    dsimp only [Q]; ring
  let W := (n:ℝ)*Real.sqrt n
  let P := mediaRect (fun R => Q i j R*z k l R)
  let S := mediaRect (fun R => Q k l R*z i j R)
  let T := mediaRect (fun R => z i j R*z k l R)
  have habsP : |(-2*t)*P| ≤ 2*W := by rw [abs_mul,abs_mul,show |(-2:ℝ)|=2 by norm_num];
                                         exact mul_le_mul ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)) (h1 i j k l hij hkl) (abs_nonneg _) (by norm_num)
  have habsS : |(-2*t)*S| ≤ 2*W := by rw [abs_mul,abs_mul,show |(-2:ℝ)|=2 by norm_num];
                                         exact mul_le_mul ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)) (h1 k l i j hkl hij) (abs_nonneg _) (by norm_num)
  have ht' : |t^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht
  have habsT : |(4*t^2)*T| ≤ 4*W := by
    rw [abs_mul,abs_mul,show |(4:ℝ)|=4 by norm_num]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)) h2 (abs_nonneg _) (by norm_num)
  have hp (R) : (Q i j R-2*t*z i j R)*(Q k l R-2*t*z k l R) = Q i j R*Q k l R+
      ((-2*t)*(Q i j R*z k l R)+(-2*t)*(Q k l R*z i j R)+(4*t^2)*(z i j R*z k l R)) := by ring
  unfold covRectFisicaF2
  simp only [hcen i j hij,hcen k l hkl,hp,mediaRect_sumaF2,mediaRect_escalarF2]
  change |mediaRect (fun R => Q i j R*Q k l R)+((-2*t)*P+(-2*t)*S+4*t^2*T)-mediaRect (fun R => Q i j R*Q k l R)| ≤ _
  rw [add_sub_cancel_left]
  exact ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
    ((add_le_add (add_le_add habsP habsS) habsT).trans_eq (by dsimp [W]; ring))

/-- Lema cov22 para los cuadrados físicos X², uniforme para todos los pares disjuntos. -/
theorem cov22_fisica_F2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 2 ≤ m → (m:ℝ) ≤ c*n →
      ∀ i j k l : Fin n, i≠j → k≠l → i≠k → i≠l → j≠k → j≠l →
      |covRectFisicaF2 (fun R : Rect m n => (codigoCentradoF2 R.val i j)^2)
        (fun R => (codigoCentradoF2 R.val k l)^2)| ≤ C*n*Real.sqrt n := by
  obtain ⟨N,C,hC,h⟩ := cov22_Zbar_F2 hR0 hc0 hc
  refine ⟨N+2,C+8,by positivity,?_⟩
  intro n m hn hm hmc i j k l hij hkl hik hil hjk hjl
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  rw [Nat.cast_succ] at hmc
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hs : m+1<n := by exact_mod_cast hmc.trans_lt hcn
  have hN : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  let a := (m:ℝ)+1
  let t := a^2/n-centro m n
  have ha0 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have ha : a ≤ n := by dsimp [a]; exact_mod_cast hs.le
  have ht : |t| ≤ 1 := by
    have he : t=a*((n:ℝ)-a)/(n*((n:ℝ)-1)) := by dsimp [t,a,centro]; field_simp; ring
    rw [he,abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr ha)) (by positivity)),
      div_le_one (mul_pos hn0 hN)]
    exact mul_le_mul ha (by linarith) (by linarith) hn0.le
  have hX (i' j' : Fin n) (R : Rect (m+1) n) : codigoCentradoF2 R.val i' j'=Zbar R i' j'-t := by
    dsimp [codigoCentradoF2,Zbar,t]; rw [Nat.cast_succ]; dsimp only [a]; ring
  simp_rw [hX]
  have H := traslada_cov hij hkl (show 1 ≤ m by omega) hs ht
  have he := h n m (by omega) (by omega) hmc i j k l hij hkl hik hil hjk hjl
  dsimp only at he H
  rw [←covRect_un_ladoF2 (fun R : Rect (m+1) n => (Zbar R i j)^2) (fun R => (Zbar R k l)^2) hs.le] at he
  let Q := covRectFisicaF2 (fun R : Rect (m+1) n => (Zbar R i j)^2) (fun R => (Zbar R k l)^2)
  let T := covRectFisicaF2 (fun R : Rect (m+1) n => (Zbar R i j-t)^2) (fun R => (Zbar R k l-t)^2)
  have habs : |T| ≤ |T-Q|+|Q| := by simpa only [sub_zero] using abs_sub_le T Q 0
  exact habs.trans (by linarith only [he,H])

end Erdos725.Articulo2
