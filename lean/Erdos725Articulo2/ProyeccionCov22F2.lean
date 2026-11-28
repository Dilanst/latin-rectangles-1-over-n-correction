import Erdos725Articulo2.CovParesDistintos
import Erdos725Articulo2.TerminoMixtoF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem abs_prom_dom_cov22F2 {A I : Type*} [Fintype A] [DecidableEq I] (u : A→I) (x : A)
    (f : A→ℝ) {D : ℝ} (h : ∀ y, u y=u x → |f y| ≤ D) : |prom u f x| ≤ D := by
  have hF : (0:ℝ)<(fibra u x).card := by exact_mod_cast fibra_positiva u x
  rw [prom,abs_div,abs_of_pos hF,div_le_iff₀ hF]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun y hy => h y (mem_filter.mp hy).2).trans_eq
    (by simp [fibra,nsmul_eq_mul,mul_comm]))

theorem delta_en_fibra_cov22F2 (R T : Rect (m+1) n) (r : Fin (m+1)) {a b : Fin n}
    (hab : a≠b) (he : borrar r T=borrar r R) :
    deltaCodigoF2 a b R T = cambioParF2 r a b R-cambioParF2 r a b T := by
  have h1 := diferencia_codigo (mem_filter.mp R.property).2 r hab
  have h2 := diferencia_codigo (mem_filter.mp T.property).2 r hab
  change r.removeNth T.val = r.removeNth R.val at he
  rw [he] at h2
  dsimp only [deltaCodigoF2,Zbar,cambioParF2]
  linarith

theorem cov_cambios_rango_cov22F2 (R : Rect (m+1) n) (r : Fin (m+1)) (i j k l : Fin n) :
    |covFibraF2 (borrar r) (cambioParF2 r i j) (cambioParF2 r k l) R| ≤ 8 := by
  let a := cambioParF2 (n:=n) r i j
  let b := cambioParF2 (n:=n) r k l
  have ha (T) : |a T| ≤ 2 := (abs_of_nonneg (cambio_par_rangoF2 T r i j).1).trans_le (cambio_par_rangoF2 T r i j).2
  have hb (T) : |b T| ≤ 2 := (abs_of_nonneg (cambio_par_rangoF2 T r k l).1).trans_le (cambio_par_rangoF2 T r k l).2
  have hab (T) : |a T*b T| ≤ 4 := by rw [abs_mul]; exact (mul_le_mul (ha T) (hb T) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have h1 := abs_prom_dom_cov22F2 (borrar r) R a (fun T _ => ha T)
  have h2 := abs_prom_dom_cov22F2 (borrar r) R b (fun T _ => hb T)
  have h3 := abs_prom_dom_cov22F2 (borrar r) R (fun T => a T*b T) (fun T _ => hab T)
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith [mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)]

/-- Substituir un peso por una función de la fila borrada cuesta su oscilación media. -/
theorem proyectar_peso_cov22F2 (r : Fin (m+1)) {i j k l : Fin n} (hij : i≠j) (hkl : k≠l)
    (f w : Rect (m+1) n→ℝ) (hw : ∀ R T, borrar r R=borrar r T → w R=w T) :
    let K := covFibraF2 (borrar r) (cambioParF2 r i j) (cambioParF2 r k l)
    |mediaRect (fun R => prom (borrar r) (fun T => f R*(deltaCodigoF2 i j R T*deltaCodigoF2 k l R T)) R)-
      2*mediaRect (fun R => f R*K R)| ≤ 20*mediaRect (fun R => |f R-w R|) := by
  intro K
  let u := borrar (n:=n) r
  let a := cambioParF2 (n:=n) r i j
  let b := cambioParF2 (n:=n) r k l
  let D (R : Rect (m+1) n) := prom u (fun T => (a R-a T)*(b R-b T)) R
  have hD (R) : |D R| ≤ 4 := by
    apply abs_prom_dom_cov22F2
    intro T he
    change borrar r T=borrar r R at he
    dsimp only [a,b]
    rw [←delta_en_fibra_cov22F2 R T r hij he,←delta_en_fibra_cov22F2 R T r hkl he,abs_mul]
    exact (mul_le_mul (cota_salto_en_fibra R T r he.symm hij)
      (cota_salto_en_fibra R T r he.symm hkl) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hinit (R : Rect (m+1) n) : prom (borrar r) (fun T => f R*(deltaCodigoF2 i j R T*deltaCodigoF2 k l R T)) R=f R*D R := by
    rw [prom_escalarF2]; congr 1
    exact prom_congr_fibraF2 u R fun T he => by
      rw [delta_en_fibra_cov22F2 R T r hij he,delta_en_fibra_cov22F2 R T r hkl he]
  have hproj : mediaRect (fun R => w R*D R) = mediaRect (fun R => w R*(2*K R)) := by
    unfold mediaRect
    rw [suma_covarianza_reposicionF2 u a b w hw]
  have herr (R) : |(f R-w R)*(D R-2*K R)| ≤ 20*|f R-w R| := by
    rw [abs_mul,mul_comm (20:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
    linarith only [hD R,cov_cambios_rango_cov22F2 R r i j k l]
  have he := (abs_mediaRect_leF2 _).trans (mediaRect_monoF2 herr)
  rw [mediaRect_escalarF2] at he
  simp_rw [hinit]
  have hp (R) : (f R-w R)*(D R-2*K R) = f R*D R+(-2)*(f R*K R) + (w R*(2*K R)+(-1)*(w R*D R)) := by ring
  simp only [hp,mediaRect_sumaF2,mediaRect_escalarF2,←hproj] at he
  convert he using 2
  ring_nf

end Erdos725.Articulo2
