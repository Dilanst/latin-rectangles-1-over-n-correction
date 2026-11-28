import Erdos725Articulo2.ProyeccionCov22F2
import Erdos725Articulo2.MomentosCovCuadradosF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem peso_cuadratico_cov22F2 (r : Fin (m+1)) {i j k l a b e g : Fin n}
    (hij : i≠j) (hkl : k≠l) (hab : a≠b) (heg : e≠g) (hm : 1 ≤ m) (hs : m+1<n) (t : ℝ) :
    let f (R : Rect (m+1) n) := Zbar R a b*Zbar R e g-t
    let K := covFibraF2 (borrar r) (cambioParF2 r i j) (cambioParF2 r k l)
    |mediaRect (fun R => prom (borrar r) (fun T => f R*(deltaCodigoF2 i j R T*deltaCodigoF2 k l R T)) R)-
      2*mediaRect (fun R => f R*K R)| ≤ 160*Real.sqrt n := by
  intro f K
  let w (a b : Fin n) (R : Rect (m+1) n) := Zbar R a b-cambioParF2 r a b R
  have hconst (a b : Fin n) (h : a≠b) (R T : Rect (m+1) n) (he : borrar r R=borrar r T) : w a b R=w a b T := by
    have hd := delta_en_fibra_cov22F2 R T r h he.symm
    dsimp only [deltaCodigoF2] at hd
    dsimp only [w]; linarith
  let W (R : Rect (m+1) n) := w a b R*w e g R-t
  have hW (R T : Rect (m+1) n) (he : borrar r R=borrar r T) : W R=W T := by simp only [W,hconst a b hab R T he,hconst e g heg R T he]
  have hc (x y : Fin n) (R : Rect (m+1) n) : |cambioParF2 r x y R| ≤ 2 :=
    (abs_of_nonneg (cambio_par_rangoF2 R r x y).1).trans_le (cambio_par_rangoF2 R r x y).2
  have hp (R) : |f R-W R| ≤ 2*|Zbar R a b|+2*|Zbar R e g|+4 := by
    let x := Zbar R a b; let y := Zbar R e g
    let p := cambioParF2 r a b R; let q := cambioParF2 r e g R
    have hid : f R-W R = q*x+p*y-p*q := by dsimp only [f,W,w,q,p,x,y]; ring
    rw [hid]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le ..) (le_refl _)).trans
    simp only [abs_mul]
    linarith only [mul_le_mul_of_nonneg_right (hc e g R) (abs_nonneg x),
      mul_le_mul_of_nonneg_right (hc a b R) (abs_nonneg y),
      mul_le_mul (hc a b R) (hc e g R) (abs_nonneg _) (by norm_num)]
  have h := mediaRect_monoF2 hp
  simp only [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hs.le] at h
  have hn1 : (1:ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by norm_num; exact_mod_cast (show 1 ≤ n by omega))
  have hh : mediaRect (fun R => |f R-W R|) ≤ 8*Real.sqrt n := by
    linarith only [h,media_abs_Zbar_covF2 hab hm hs,media_abs_Zbar_covF2 heg hm hs,hn1]
  exact (proyectar_peso_cov22F2 r hij hkl f W hW).trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 20)).trans_eq (by ring))

theorem producto_kernel_cov22F2 (f K : Rect m n → ℝ) {t D : ℝ} (hn : 0<n) (hD : 0 ≤ D)
    (hf : mediaRect (fun R => (f R)^2) ≤ (n:ℝ)^2)
    (hK : mediaRect (fun R => (K R-t)^2) ≤ D/(n:ℝ)) :
    |mediaRect (fun R => f R*K R)-t*mediaRect f| ≤ Real.sqrt D*Real.sqrt n := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have h := cs_mediaRect_covF2 f (fun R => K R-t)
  have hh := mul_le_mul hf hK (by unfold mediaRect; positivity) (sq_nonneg _)
  have hp (R) : f R*(K R-t)=f R*K R+(-t)*f R := by ring
  simp only [hp,mediaRect_sumaF2,mediaRect_escalarF2] at h
  rw [neg_mul,←sub_eq_add_neg] at h
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt hD,Real.sq_sqrt hn0.le]
  exact h.trans (hh.trans_eq (by field_simp))

end Erdos725.Articulo2
