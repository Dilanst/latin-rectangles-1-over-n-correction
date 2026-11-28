import Erdos725Articulo2.XiAgudaF2
import Erdos725Articulo2.CovDosCuadrados
import Erdos725Articulo2.MediasBloquesGreenF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem cs_mediaRect_covF2 (u v : Rect m n → ℝ) :
    (mediaRect (fun R => u R*v R))^2  ≤  mediaRect (fun R => (u R)^2)*mediaRect (fun R => (v R)^2) := by
  unfold mediaRect
  rw [div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq ..) (sq_nonneg _)

theorem cuarto_Zbar_covF2 {i j : Fin n} (hij : i≠j) (hs : m+1<n) :
    mediaRect (fun R : Rect (m+1) n => (Zbar R i j)^4)  ≤  (n:ℝ)^2 := by
  obtain ⟨h,h',_⟩ := cuarto_codigo_uniforme i j hij (show 1 ≤ m+1 by omega) hs
  rw [media_subtipo] at h
  simpa only [Zbar,centro,Nat.cast_succ,add_sub_cancel_right,mediaRect] using h.trans h'

theorem media_abs_Zbar_covF2 {i j : Fin n} (hij : i≠j) (hm : 1 ≤ m) (hs : m+1<n) :
    mediaRect (fun R : Rect (m+1) n => |Zbar R i j|)  ≤  Real.sqrt n := by
  have h := cuadrado_mediaRect_F2 (fun R : Rect (m+1) n => |Zbar R i j|) hs.le
  simp only [sq_abs] at h
  exact (Real.le_sqrt (by unfold mediaRect; positivity) (Nat.cast_nonneg _)).mpr
    (h.trans (segundo_Zbar_F2 i j hij hm hs))

theorem producto_Zbar_segundo_covF2 {i j k l : Fin n} (hij : i≠j) (hkl : k≠l) (hs : m+1<n) :
    mediaRect (fun R : Rect (m+1) n => (Zbar R i j*Zbar R k l)^2)  ≤  (n:ℝ)^2 := by
  let u (R : Rect (m+1) n) := Zbar R i j
  let v (R : Rect (m+1) n) := Zbar R k l
  have h := mediaRect_monoF2 (fun R => (show (u R*v R)^2  ≤  (1/2)*((u R)^4+(v R)^4) by
    nlinarith [sq_nonneg ((u R)^2-(v R)^2)]))
  rw [mediaRect_escalarF2,mediaRect_sumaF2] at h
  linarith only [h,cuarto_Zbar_covF2 hij hs,cuarto_Zbar_covF2 hkl hs]

theorem varianza_cuadrado_covF2 {i j : Fin n} (hij : i≠j) (hs : m+1<n) :
    let v (R : Rect (m+1) n) := (Zbar R i j)^2
    mediaRect (fun R => (v R-mediaRect v)^2)  ≤  (n:ℝ)^2 := by
  intro v
  let A := mediaRect v
  have hp (R) : (v R-A)^2 = (Zbar R i j)^4+(-2*A)*v R+A^2 := by dsimp only [v]; ring
  change mediaRect (fun R => (v R-A)^2) ≤ _
  simp only [hp,mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hs.le]
  change _+(-2*A)*A+A^2  ≤  _
  nlinarith only [cuarto_Zbar_covF2 hij hs,sq_nonneg A]

theorem error_xi_cov22_F2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
      ∀ i j k l : Fin n, i≠j → k≠l →
      let v (R : Rect (m+1) n) := (Zbar R k l)^2
      |mediaRect (fun R => (v R-mediaRect v)*Zbar R i j*xi R i j)|  ≤  C := by
  obtain ⟨N,C,hC,h⟩ := segundo_xi_agudoF2 hR0 hc0 hc
  refine ⟨max N 1, Real.sqrt C, Real.sqrt_nonneg _,?_⟩
  intro n m hn hm hmc i j k l hij hkl v
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hs : m+1<n := by exact_mod_cast hmc.trans_lt hcn
  let w (R : Rect (m+1) n) := v R-mediaRect v
  have hx (R : Rect (m+1) n) : (Zbar R i j)^2  ≤  (n:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cota_Zbar R i j hm hs.le) 2
  have h2 := mediaRect_monoF2 (fun R => (show (w R*Zbar R i j)^2  ≤  (n:ℝ)^2*(w R)^2 by
    rw [mul_pow,mul_comm]; exact mul_le_mul_of_nonneg_right (hx R) (sq_nonneg _)))
  rw [mediaRect_escalarF2] at h2
  have hw : mediaRect (fun R => (w R*Zbar R i j)^2)  ≤  (n:ℝ)^4 :=
    h2.trans ((mul_le_mul_of_nonneg_left (varianza_cuadrado_covF2 hkl hs) (sq_nonneg _)).trans_eq (by ring))
  have he := cs_mediaRect_covF2 (fun R => w R*Zbar R i j) (fun R => xi R i j)
  have h' := mul_le_mul hw (h n m (by omega) hm hmc i j hij) (by unfold mediaRect; positivity) (by positivity)
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt hC]
  exact he.trans (h'.trans_eq (by field_simp))

end Erdos725.Articulo2
