import Erdos725Articulo2.CuartoIntercambio

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem mediaPar_escalar_F2 (q : ℝ) (f : Rect (m+1) n → Rect (m+1) n → ℝ) :
    mediaParReposicion (fun R T => q*f R T) = q*mediaParReposicion f := by
  simp only [mediaParReposicion,mediaRect,promedioFilaF2,prom,← mul_sum,mul_div_assoc]

/-- Identidad bilineal de reposición, sin hipótesis de independencia entre las dos estadísticas. -/
theorem forma_bilineal_reposicion_F2 (f g : Rect (m+1) n → ℝ) :
    mediaParReposicion (fun R T => (f R-f T)*(g R-g T)) =
    2*mediaParReposicion (fun R T => g R*(f R-f T)) := by
  let h := fun R T => g R*(f R-f T)
  have hp (R T) : (f R-f T)*(g R-g T) = h R T+h T R := by dsimp [h]; ring
  simp only [hp,mediaPar_suma,← reposicion_simetrica_F2 h]
  change mediaParReposicion h+mediaParReposicion h=2*mediaParReposicion h
  ring

/-- Regresión exacta para la covarianza de dos cuadrados [momentos_f.tex, lem:cov22]. -/
theorem identidad_cov_cuadrados_F2 (a b e f : Fin n) (hab : a ≠ b) (hm : 1 ≤ m) (hmn : m < n) :
    let z := fun R : Rect (m+1) n => Zbar R a b
    let t := fun R : Rect (m+1) n => (Zbar R e f)^2
    let q := fun R => t R - mediaRect t
    let d := deltaCodigoF2 (m:=m) a b
    mediaParReposicion (fun R T => (z R^2-z T^2)*(t R-t T))/2 =
      2*lambda m n*mediaRect (fun R => q R*z R^2) +
        2*mediaRect (fun R => q R*z R*xi R a b) -
        mediaParReposicion (fun R T => q R*(d R T)^2) := by
  intro z t q d
  have hh := forma_bilineal_reposicion_F2 (fun R => z R^2) q
  have hdiff (R T) : q R-q T = t R-t T := by dsimp only [q]; ring
  have hp (R T) : q R*(z R^2-z T^2) = 2*((q R*z R)*d R T)-q R*(d R T)^2 := by
    dsimp [z,d,deltaCodigoF2]; ring
  simp only [hdiff,hp,mediaPar_resta,mediaPar_escalar_F2] at hh
  have hd := mediaPar_salto_codigo (fun R => q R*z R) hab hm hmn
  change mediaParReposicion (fun R T => (q R*z R)*d R T) =
    mediaRect (fun R => (q R*z R)*(lambda m n * z R+xi R a b)) at hd
  have hpt (R) : (q R*z R)*(lambda m n*z R+xi R a b) =
      lambda m n*(q R*z R^2)+q R*z R*xi R a b := by ring
  simp only [hpt,mediaRect_sumaF2,mediaRect_escalarF2] at hd
  rw [hd] at hh
  linarith only [hh]

end Erdos725.Articulo2
