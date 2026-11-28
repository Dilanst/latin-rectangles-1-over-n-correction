import Erdos725Articulo2.CubicoF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem reposicion_simetrica_F2 (H : Rect (m+1) n → Rect (m+1) n → ℝ) :
    mediaParReposicion H = mediaParReposicion (fun R T => H T R) := by
  classical
  have hx (r : Fin (m+1)) :
      (∑ R : Rect (m+1) n, prom (borrar r) (H R) R) =
       ∑ R : Rect (m+1) n, prom (borrar r) (fun T => H T R) R := by
    simp only [prom,fibra,sum_filter,sum_div]
    rw [sum_comm]
    apply sum_congr rfl; intro R _
    apply sum_congr rfl; intro T _
    by_cases he : borrar r R = borrar r T
    · simp [he]
    · simp [he,Ne.symm he]
  simp only [mediaParReposicion,mediaRect,promedioFilaF2,← sum_div]
  congr 2
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun r _ => hx r

theorem tres_deltas_cero_F2 (i j k l a b : Fin n) :
    mediaParReposicion (fun R T : Rect (m+1) n => deltaCodigoF2 i j R T*deltaCodigoF2 k l R T*
      deltaCodigoF2 a b R T)=0 := by
  let f := fun R T : Rect (m+1) n => deltaCodigoF2 i j R T*deltaCodigoF2 k l R T*deltaCodigoF2 a b R T
  have h := reposicion_simetrica_F2 f
  have hp (R T : Rect (m+1) n) : f T R = 0-f R T := by dsimp only [f,deltaCodigoF2]; ring
  have hf : (fun R T => f T R) = (fun R T => 0-f R T) := funext fun R => funext (hp R)
  rw [hf,mediaPar_resta] at h
  rw [show mediaParReposicion (fun _ _ : Rect (m+1) n => (0:ℝ))=0 by
    simp [mediaParReposicion,mediaRect,promedioFilaF2,prom]] at h
  change mediaParReposicion f=0
  linarith

/-- Identidad de cuarto orden; los cuatro pares de columnas pueden coincidir. -/
theorem identidad_cuatro_F2 (a b c d e f g h : Fin n) (h0 : a ≠ b) (h1 : c ≠ d) (h2 : e ≠ f) (h3 : g ≠ h)
    (hm : 1 ≤ m) (hmn : m<n) :
    let z0 := fun R : Rect (m+1) n => Zbar R a b
    let d0 := deltaCodigoF2 (m:=m) a b
    let z1 := fun R : Rect (m+1) n => Zbar R c d
    let d1 := deltaCodigoF2 (m:=m) c d
    let z2 := fun R : Rect (m+1) n => Zbar R e f
    let d2 := deltaCodigoF2 (m:=m) e f
    let z3 := fun R : Rect (m+1) n => Zbar R g h
    let d3 := deltaCodigoF2 (m:=m) g h
    4*lambda m n * mediaRect (fun R => z0 R*z1 R*z2 R*z3 R) =
      mediaParReposicion (fun R T =>
        d0 R T*d1 R T*z2 R*z3 R +
        d0 R T*z1 R*d2 R T*z3 R +
        z0 R*d1 R T*d2 R T*z3 R +
        d0 R T*z1 R*z2 R*d3 R T +
        z0 R*d1 R T*z2 R*d3 R T +
        z0 R*z1 R*d2 R T*d3 R T -
        (d0 R T*d1 R T*d2 R T*z3 R +
         d0 R T*d1 R T*z2 R*d3 R T +
         d0 R T*z1 R*d2 R T*d3 R T +
         z0 R*d1 R T*d2 R T*d3 R T) + d0 R T*d1 R T*d2 R T*d3 R T) -
      mediaRect (fun R => xi R a b*(z1 R*z2 R*z3 R) +
        xi R c d*(z0 R*z2 R*z3 R) +
        xi R e f*(z0 R*z1 R*z3 R) +
        xi R g h*(z0 R*z1 R*z2 R)) := by
  intro z0 d0 z1 d1 z2 d2 z3 d3
  let W := fun R : Rect (m+1) n => z0 R*z1 R*z2 R*z3 R
  let A := fun R T : Rect (m+1) n => d0 R T*d1 R T*z2 R*z3 R+
    d0 R T*z1 R*d2 R T*z3 R+
    z0 R*d1 R T*d2 R T*z3 R+
    d0 R T*z1 R*z2 R*d3 R T+
    z0 R*d1 R T*z2 R*d3 R T+
    z0 R*z1 R*d2 R T*d3 R T-
    (d0 R T*d1 R T*d2 R T*z3 R+
     d0 R T*d1 R T*z2 R*d3 R T+
     d0 R T*z1 R*d2 R T*d3 R T+
     z0 R*d1 R T*d2 R T*d3 R T)+d0 R T*d1 R T*d2 R T*d3 R T
  let E := fun R : Rect (m+1) n => xi R a b*(z1 R*z2 R*z3 R)+
    xi R c d*(z0 R*z2 R*z3 R)+
    xi R e f*(z0 R*z1 R*z3 R)+
    xi R g h*(z0 R*z1 R*z2 R)
  have hp (R T : Rect (m+1) n) : W R-W T =
      ((z1 R*z2 R*z3 R)*d0 R T+
       (z0 R*z2 R*z3 R)*d1 R T+
       (z0 R*z1 R*z3 R)*d2 R T+
       (z0 R*z1 R*z2 R)*d3 R T)-A R T := by
    dsimp only [W,A,z0,z1,z2,z3,d0,d1,d2,d3,deltaCodigoF2]; ring
  have H := congrArg mediaParReposicion (funext fun R => funext (hp R))
  simp only [mediaPar_suma,mediaPar_resta,mediaPar_izquierda,mediaPar_derecha,sub_self] at H
  rw [mediaPar_salto_codigo (fun R => z1 R*z2 R*z3 R) h0 hm hmn,
    mediaPar_salto_codigo (fun R => z0 R*z2 R*z3 R) h1 hm hmn,
    mediaPar_salto_codigo (fun R => z0 R*z1 R*z3 R) h2 hm hmn,
    mediaPar_salto_codigo (fun R => z0 R*z1 R*z2 R) h3 hm hmn] at H
  rw [← mediaRect_sumaF2,← mediaRect_sumaF2,← mediaRect_sumaF2] at H
  have eq1 (R : Rect (m+1) n) :
      (z1 R*z2 R*z3 R)*(lambda m n*Zbar R a b+xi R a b)+
      (z0 R*z2 R*z3 R)*(lambda m n*Zbar R c d+xi R c d)+
      (z0 R*z1 R*z3 R)*(lambda m n*Zbar R e f+xi R e f)+
      (z0 R*z1 R*z2 R)*(lambda m n*Zbar R g h+xi R g h) =
        (4*lambda m n)*W R+E R := by dsimp only [W,E,z0,z1,z2,z3]; ring
  simp only [eq1,mediaRect_sumaF2,mediaRect_escalarF2] at H
  change 4*lambda m n*mediaRect W=mediaParReposicion A-mediaRect E
  linarith

end Erdos725.Articulo2
