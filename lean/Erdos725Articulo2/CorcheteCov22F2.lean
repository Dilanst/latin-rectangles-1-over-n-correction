import Erdos725Articulo2.PesosCov22F2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem media_filas_acota_cov22F2 (H : Rect (m+1) n → Rect (m+1) n → ℝ) {B : ℝ}
    (h : ∀ r, |mediaRect (fun R => prom (borrar r) (H R) R)| ≤ B) : |mediaParReposicion H| ≤ B := by
  have he : mediaParReposicion H = promedioFilaF2 (fun r => mediaRect (fun R => prom (borrar r) (H R) R)) := by
    simp only [mediaParReposicion,mediaRect,promedioFilaF2,←sum_div,div_div]
    rw [sum_comm,mul_comm ((m:ℝ)+1)]
  have hM : 0<(m:ℝ)+1 := by positivity
  rw [he,promedioFilaF2,abs_div,abs_of_pos hM,div_le_iff₀ hM]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r _ => h r).trans_eq (by simp [nsmul_eq_mul,mul_comm]))

theorem mediaPar_dom_izquierda_cov22F2 (F : Rect (m+1) n → Rect (m+1) n → ℝ)
    (A : Rect (m+1) n → ℝ) (h : ∀ R r T, borrar r T=borrar r R → |F R T| ≤ A R) :
    |mediaParReposicion F| ≤ mediaRect A := by
  apply media_filas_acota_cov22F2
  intro r
  exact (abs_mediaRect_leF2 _).trans (mediaRect_monoF2 (fun R =>
    abs_prom_dom_cov22F2 (borrar r) R (F R) (h R r)))

theorem corchete_aproximado_cov22F2 {i j k l : Fin n} (hij : i≠j) (hkl : k≠l)
    (hm : 1 ≤ m) (hs : m+1<n) :
    let x := fun R : Rect (m+1) n => Zbar R i j
    let y := fun R : Rect (m+1) n => Zbar R k l
    let d := deltaCodigoF2 (m:=m) i j
    let e := deltaCodigoF2 (m:=m) k l
    |mediaParReposicion (fun R T => (x R^2-x T^2)*(y R^2-y T^2))-
      4*mediaParReposicion (fun R T => (x R*y R)*(d R T*e R T))| ≤ 48*Real.sqrt n := by
  intro x y d e
  let H (R T : Rect (m+1) n) := (x R^2-x T^2)*(y R^2-y T^2)-4*((x R*y R)*(d R T*e R T))
  let G (R : Rect (m+1) n) := 16*|x R|+16*|y R|+16
  have hp (R r T) (he : borrar r T=borrar r R) : |H R T| ≤ G R := by
    let a := d R T; let b := e R T
    have ha : |a| ≤ 2 := cota_salto_en_fibra R T r he.symm hij
    have hb : |b| ≤ 2 := cota_salto_en_fibra R T r he.symm hkl
    have hab : |a*b| ≤ 4 := by rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have habb : |(a*b)*b| ≤ 8 := by rw [abs_mul]; exact (mul_le_mul hab hb (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have haba : |(a*b)*a| ≤ 8 := by rw [abs_mul]; exact (mul_le_mul hab ha (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hab2 : |(a*b)^2| ≤ 16 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans_eq (by norm_num)
    have hid : H R T = (-2*x R)*((a*b)*b)+(-2*y R)*((a*b)*a)+(a*b)^2 := by
      dsimp only [H,a,b,d,e,x,y,deltaCodigoF2]; ring
    rw [hid]
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) hab2).trans
    rw [abs_mul (-2*x R),abs_mul (-2*y R),abs_mul (-2),abs_mul (-2)]
    rw [show |(-2:ℝ)|=2 by norm_num]
    dsimp only [G]
    linarith only [mul_le_mul_of_nonneg_left habb (by positivity : 0 ≤ 2*|x R|),
      mul_le_mul_of_nonneg_left haba (by positivity : 0 ≤ 2*|y R|)]
  have hh := mediaPar_dom_izquierda_cov22F2 H G hp
  change |mediaParReposicion (fun R T => _-_)| ≤ mediaRect (fun R => 16*|x R|+16*|y R|+16) at hh
  rw [mediaPar_resta,mediaPar_escalar_F2] at hh
  simp only [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hs.le] at hh
  have hn1 : (1:ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by norm_num; exact_mod_cast (show 1 ≤ n by omega))
  linarith only [hh,media_abs_Zbar_covF2 hij hm hs,media_abs_Zbar_covF2 hkl hm hs,hn1]

end Erdos725.Articulo2
