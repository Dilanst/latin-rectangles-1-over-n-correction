import Erdos725Articulo2.MediaBernoulliFila

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem media_ancho_exacta_F2 (i j : Fin n) (hij : i ≠ j) (hmn : m+1<n) :
    VarianzaFila.mediaFilas (fun R : Rect (m+1) n => fun r => ancho R r i j/((n:ℝ)-m)) =
      m/((n:ℝ)-1) := by
  have hn : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hN : (n:ℝ)-1 ≠ 0 := (sub_pos.mpr hn).ne'
  have hM : (0:ℝ)<(m:ℝ)+1 := by positivity
  have hd : (n:ℝ)-m ≠ 0 := (sub_pos.mpr (show (m:ℝ)<n by exact_mod_cast (show m<n by omega))).ne'
  have hL : (L (m+1) n:ℝ) ≠ 0 := by exact_mod_cast (L_pos (m+1) n hmn.le).ne'
  have hZ := media_Zbar_ceroF2 i j hij hmn.le
  simp only [mediaRect,Zbar,centro,sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at hZ
  have hsum : (∑ R : Rect (m+1) n, (Codigo R.val i j:ℝ)) = L (m+1) n*(((m:ℝ)+1)*m/((n:ℝ)-1)) := by
    apply sub_eq_zero.mp
    exact (div_eq_zero_iff.mp hZ).resolve_right hL
  simp only [VarianzaFila.mediaFilas,← sum_div,suma_ancho _ _ _ hij,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul,← mul_sum,hsum,Nat.cast_succ]
  rw [show (Lat (m+1) n).card = L (m+1) n by rfl]
  field_simp; ring

private theorem diferencia_cuadrados {z w : ℝ} (h : |w+z| ≤ 3) : |w^2-z^2| ≤ 6*|z|+9 := by
  have h1 : |w-z| ≤ |w+z|+2*|z| := by
    rw [show w-z=w+z-2*z by ring]
    simpa [abs_mul] using abs_sub (w+z) (2*z)
  rw [sq_sub_sq, abs_mul]
  have hh := mul_le_mul h h1 (abs_nonneg (w-z)) (by norm_num)
  nlinarith

theorem media_ancho_cuadrado_F2 (r : Fin (m+1)) (i j : Fin n) (hij : i ≠ j)
    (hm : 1 ≤ m) (hmn : m+1<n) :
    let d := (n:ℝ)-m
    let t := (m:ℝ)/((n:ℝ)-1)
    |mediaRect (fun R : Rect (m+1) n => (ancho R r i j-d*t)^2)-
      mediaRect (fun R : Rect (m+1) n => (Zbar R i j)^2)| ≤ 15*Real.sqrt n := by
  intro d t
  have hN : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hn : 0<(n:ℝ) := by linarith
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hdN : d ≤ n := by dsimp [d]; linarith [Nat.cast_nonneg (α:=ℝ) m]
  let a := ((m:ℝ)+1)/n
  have hta : a-t = (d-1)/(n*((n:ℝ)-1)) := by dsimp [a,t,d]; field_simp [(sub_pos.mpr hN).ne']; ring
  have hm1 : (m:ℝ)+1 ≤ n := by exact_mod_cast hmn.le
  have hda : |d*(a-t)| ≤ 1 := by
    rw [hta,abs_of_nonneg (mul_nonneg hd.le (div_nonneg (by dsimp [d]; linarith) (by positivity [sub_pos.mpr hN])))]
    rw [← mul_div_assoc,div_le_one (mul_pos hn (sub_pos.mpr hN))]
    exact mul_le_mul hdN (by linarith) (by dsimp [d]; linarith) hn.le
  let z := fun R : Rect (m+1) n => Zbar R i j
  let v := fun R : Rect (m+1) n => (ancho R r i j-d*t)^2
  have hh (R : Rect (m+1) n) : |v R-(z R)^2| ≤ 6*|z R|+9 := by
    apply diferencia_cuadrados
    have h0 := ancho_firmado_F2 R r hij hmn
    change |ancho R r i j-d*a+z R| ≤ 2 at h0
    rw [show ancho R r i j-d*t+z R = (ancho R r i j-d*a+z R)+ d*(a-t) by ring]
    exact (abs_add_le ..).trans (by linarith)
  have hμ := (abs_mediaRect_leF2 _).trans (mediaRect_monoF2 hh)
  have hre : mediaRect (fun R => v R-(z R)^2) = mediaRect v - mediaRect (fun R => (z R)^2) := by
    unfold mediaRect; rw [sum_sub_distrib,sub_div]
  simp only [hre,mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le] at hμ
  have hvar := segundo_Zbar_F2 i j hij hm hmn
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Rect (m+1) n => (1:ℝ)) (fun R => |z R|)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,sq_abs] at hcs
  have hL : 0 < (L (m+1) n:ℝ) := by exact_mod_cast L_pos _ _ hmn.le
  have hzμ : mediaRect (fun R => |z R|) ≤ Real.sqrt n := by
    apply (div_le_iff₀ hL).mpr
    apply (sq_le_sq₀ (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hn.le]
    change (∑ x, |z x|)^2 ≤ (L (m+1) n:ℝ)*∑ x, (z x)^2 at hcs
    apply hcs.trans
    have hv : ∑ R, (z R)^2 ≤ n * L (m+1) n := (div_le_iff₀ hL).mp hvar
    nlinarith only [mul_le_mul_of_nonneg_left hv hL.le]
  have hs : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.mpr hN.le
  linarith

end Erdos725.Articulo2
