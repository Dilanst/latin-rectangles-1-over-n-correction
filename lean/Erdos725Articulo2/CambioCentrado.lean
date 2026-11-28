import Erdos725Articulo2.TrazasF2
import Erdos725Articulo2.ErrorCubicoF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

private theorem traslada_producto (a b c t : ℝ) (ht : |t| ≤ 1) :
    |(a-t)*(b-t)*(c-t)-a*b*c| ≤ 2*(a^2+b^2+c^2)+4 := by
  have hab (x y : ℝ) : |x*y| ≤ (x^2+y^2)/2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have ha (x : ℝ) : |x| ≤ (x^2+1)/2 := by simpa using hab x 1
  have h2 : |t^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht
  have h3 : |t^3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht
  have hprod : |a*b+b*c+c*a| ≤ a^2+b^2+c^2 := by
    linarith [abs_add_le (a*b+b*c) (c*a),abs_add_le (a*b) (b*c),hab a b,hab b c,hab c a]
  have hsum : |a+b+c| ≤ (a^2+b^2+c^2+3)/2 := by
    linarith [abs_add_le (a+b) c,abs_add_le a b,ha a,ha b,ha c]
  rw [show (a-t)*(b-t)*(c-t)-a*b*c = t^2*(a+b+c)-t*(a*b+b*c+c*a)-t^3 by ring]
  calc
    _ ≤ (|t^2*(a+b+c)|+|t*(a*b+b*c+c*a)|)+|t^3| :=
      (abs_sub ..).trans (add_le_add (abs_sub ..) le_rfl)
    _ ≤ (1*((a^2+b^2+c^2+3)/2)+1*(a^2+b^2+c^2))+1 := by
      simp only [abs_mul]
      exact add_le_add (add_le_add (mul_le_mul h2 hsum (abs_nonneg _) (by norm_num))
        (mul_le_mul ht hprod (abs_nonneg _) (by norm_num))) h3
    _ ≤ _ := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]

theorem cota_cambio_centrado {m n : ℕ} (hm : 1 ≤ m) (hmn : m+1 < n)
    (i j k : Fin n) (hij : i≠j) (hjk : j≠k) (hik : i≠k) :
    |mediaLat (m+1) n (fun R => productoCiclicoF2 R i j k) -
      mediaRect (fun R : Rect (m+1) n => Zbar R i j*Zbar R j k*Zbar R k i)| ≤ 6*(n:ℝ)+4 := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2≤n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hd : 0 < (n:ℝ)-1 := by linarith
  let h := (m:ℝ)+1
  have h0 : 1 ≤ h := by dsimp [h]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have he : h ≤ n := by dsimp [h]; exact_mod_cast hmn.le
  let t := h^2/n-centro m n
  have ht : |t| ≤ 1 := by
    have roll : t = h*((n:ℝ)-h)/((n:ℝ)*((n:ℝ)-1)) := by dsimp [t,h,centro]; field_simp; ring
    rw [roll,abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr he)) (by positivity)),
      div_le_one (mul_pos hn0 hd)]
    exact mul_le_mul he (by linarith) (by linarith) hn0.le
  let z := fun a b (R : Rect (m+1) n) => Zbar R a b
  have hcode (a b) (R : Rect (m+1) n) : codigoCentradoF2 R.val a b = z a b R-t := by
    dsimp [codigoCentradoF2,z,Zbar,t,h]; push_cast; ring
  have hpoint (R : Rect (m+1) n) :
      |productoCiclicoF2 R.val i j k-z i j R*z j k R*z k i R| ≤
        2*((z i j R)^2+(z j k R)^2+(z k i R)^2)+4 := by
    simp only [productoCiclicoF2,hcode]
    exact traslada_producto _ _ _ t ht
  rw [media_subtipo]
  change |mediaRect _ - mediaRect _| ≤ _
  have hsub (f g : Rect (m+1) n → ℝ) :
      mediaRect (fun R => f R-g R) = mediaRect f - mediaRect g := by
    unfold mediaRect; rw [sum_sub_distrib,sub_div]
  rw [← hsub]
  apply (abs_mediaRect_leF2 _).trans ((mediaRect_monoF2 hpoint).trans _)
  simp only [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le]
  dsimp only [z]
  linarith [segundo_Zbar_F2 i j hij hm hmn,segundo_Zbar_F2 j k hjk hm hmn,
    segundo_Zbar_F2 k i hik.symm hm hmn]

theorem cota_producto_de_reposicion {m n : ℕ} (hm : 1 ≤ m) (hmn : m+1 < n)
    (i j k : Fin n) (hij : i≠j) (hjk : j≠k) (hik : i≠k) {C : ℝ}
    (h : |mediaRect (fun R : Rect (m+1) n => Zbar R i j*Zbar R j k*Zbar R k i)| ≤ C*n) :
    |mediaLat (m+1) n (fun R => productoCiclicoF2 R i j k)| ≤ (C+10)*n := by
  have hi := cota_cambio_centrado hm hmn i j k hij hjk hik
  have ht := abs_sub_le (mediaLat (m+1) n (fun R => productoCiclicoF2 R i j k))
    (mediaRect (fun R : Rect (m+1) n => Zbar R i j*Zbar R j k*Zbar R k i)) 0
  simp only [sub_zero] at ht
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  linarith

end Erdos725.Articulo2
