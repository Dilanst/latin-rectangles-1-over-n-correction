import Erdos725Articulo2.VarianzaTripleF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

/-- Promedio uniforme en la fila a borrar, a altura m+1. -/
noncomputable def promedioFilaF2 (f : Fin (m+1) → ℝ) : ℝ := (∑ r, f r) / ((m : ℝ)+1)

/-- Integral de un observable de (R,R') al reponer la fila elegida en su fibra verdadera. -/
noncomputable def mediaParReposicion (H : Rect (m+1) n → Rect (m+1) n → ℝ) : ℝ :=
  mediaRect (fun R => promedioFilaF2 (fun r => prom (borrar r) (H R) R))

/-- Cambio de un codegrado en el par de reposición, con el signo R−R'. -/
noncomputable def deltaCodigoF2 (a b : Fin n) (R T : Rect (m+1) n) : ℝ :=
  Zbar R a b - Zbar T a b

theorem mediaPar_izquierda (f : Rect (m+1) n → ℝ) :
    mediaParReposicion (fun R _ => f R) = mediaRect f := by
  have hM : (m : ℝ)+1 ≠ 0 := by positivity
  simp [mediaParReposicion, prom_constante, promedioFilaF2, nsmul_eq_mul, hM]

theorem mediaPar_derecha (f : Rect (m+1) n → ℝ) :
    mediaParReposicion (fun _ T => f T) = mediaRect f := by
  have h (r : Fin (m+1)) : (∑ R, prom (borrar r) f R) = ∑ R, f R := by
    simpa only [one_mul, prom_constante] using prom_adjunto (borrar r) (fun _ => 1) f
  have hM : (m : ℝ)+1 ≠ 0 := by positivity
  unfold mediaParReposicion mediaRect promedioFilaF2
  rw [← sum_div,sum_comm]
  simp only [h, sum_const, card_univ, Fintype.card_fin, Nat.cast_succ, nsmul_eq_mul]
  field_simp [hM]

theorem mediaPar_suma (f g : Rect (m+1) n → Rect (m+1) n → ℝ) :
    mediaParReposicion (fun R T => f R T + g R T) = mediaParReposicion f + mediaParReposicion g := by
  simp only [mediaParReposicion, prom, promedioFilaF2, mediaRect,sum_add_distrib,add_div]

theorem mediaPar_resta (f g : Rect (m+1) n → Rect (m+1) n → ℝ) :
    mediaParReposicion (fun R T => f R T - g R T) = mediaParReposicion f - mediaParReposicion g := by
  simp only [mediaParReposicion, prom, promedioFilaF2, mediaRect,sum_sub_distrib,sub_div]

theorem mediaRect_sumaF2 (f g : Rect m n → ℝ) :
    mediaRect (fun R => f R + g R) = mediaRect f + mediaRect g := by simp [mediaRect,sum_add_distrib,add_div]

theorem mediaRect_escalarF2 (a : ℝ) (f : Rect m n → ℝ) :
    mediaRect (fun R => a*f R) = a*mediaRect f := by simp [mediaRect,← mul_sum,mul_div_assoc]

private theorem prom_delta (R : Rect (m+1) n) (r : Fin (m+1)) {a b : Fin n} (hab : a ≠ b) :
    prom (borrar r) (deltaCodigoF2 a b R) R =
      chi R.val r a b + chi R.val r b a - (alfa R r a b + alfa R r b a) := by
  let c (T : Rect (m+1) n) := chi T.val r a b + chi T.val r b a
  have hc : prom (borrar r) (deltaCodigoF2 a b R) R = prom (borrar r) (fun T => c R - c T) R := by
    unfold prom
    congr 1
    apply sum_congr rfl
    intro T hT
    have he : r.removeNth T.val = r.removeNth R.val := (mem_filter.mp hT).2
    have h1 := diferencia_codigo (mem_filter.mp R.property).2 r hab
    have h2 := diferencia_codigo (mem_filter.mp T.property).2 r hab
    rw [he] at h2
    dsimp only [deltaCodigoF2,Zbar,c]
    linarith
  rw [hc]
  have hp : (↑(fibra (borrar r) R).card : ℝ) ≠ 0 := by exact_mod_cast (fibra_positiva (borrar r) R).ne'
  simp [prom, alfa, c, sum_sub_distrib, sum_add_distrib,sub_div,add_div,nsmul_eq_mul,hp]

theorem mediaPar_salto_codigo (q : Rect (m+1) n → ℝ) {a b : Fin n} (hab : a ≠ b)
    (hm : 1 ≤ m) (hmn : m<n) :
    mediaParReposicion (fun R T => q R * deltaCodigoF2 a b R T) =
      mediaRect (fun R => q R * (lambda m n * Zbar R a b + xi R a b)) := by
  unfold mediaParReposicion
  congr 1
  funext R
  have hlin (r) : prom (borrar r) (fun T => q R*deltaCodigoF2 a b R T) R =
      q R * prom (borrar r) (deltaCodigoF2 a b R) R := by simp only [prom, ← mul_sum,mul_div_assoc]
  have hM : (m : ℝ)+1 ≠ 0 := by positivity
  simp only [promedioFilaF2, hlin, prom_delta R _ hab, ← mul_sum, regresion_fila R a b hab hm hmn]
  change _ = q R * (lambda m n * Zbar R a b + xi R a b)
  dsimp only [lambda,Zbar,centro]
  field_simp [hM]

/-- Identidad exacta de los ocho términos del producto tras la reposición [momentos_b.tex, eq:identidad-W]. -/
theorem identidad_W (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hm : 1 ≤ m) (hmn : m < n) :
    let z₁ := fun R : Rect (m+1) n => Zbar R i j
    let z₂ := fun R : Rect (m+1) n => Zbar R j k
    let z₃ := fun R : Rect (m+1) n => Zbar R k i
    let d₁ := deltaCodigoF2 (m := m) i j
    let d₂ := deltaCodigoF2 (m := m) j k
    let d₃ := deltaCodigoF2 (m := m) k i
    3*lambda m n * mediaRect (fun R => z₁ R * z₂ R * z₃ R) =
      mediaParReposicion (fun R T => z₁ R*d₂ R T*d₃ R T + z₂ R*d₃ R T*d₁ R T +
        z₃ R*d₁ R T*d₂ R T - d₁ R T*d₂ R T*d₃ R T) -
      mediaRect (fun R => xi R i j*z₂ R*z₃ R + xi R j k*z₃ R*z₁ R + xi R k i*z₁ R*z₂ R) := by
  intro z₁ z₂ z₃ d₁ d₂ d₃
  let W (R : Rect (m+1) n) := z₁ R*z₂ R*z₃ R
  let M (R T : Rect (m+1) n) := z₁ R*d₂ R T*d₃ R T + z₂ R*d₃ R T*d₁ R T +
      z₃ R*d₁ R T*d₂ R T - d₁ R T*d₂ R T*d₃ R T
  let X (R : Rect (m+1) n) := xi R i j*z₂ R*z₃ R + xi R j k*z₃ R*z₁ R + xi R k i*z₁ R*z₂ R
  have hpt (R T : Rect (m+1) n) : W R - W T =
      ((z₂ R*z₃ R)*d₁ R T + (z₃ R*z₁ R)*d₂ R T + (z₁ R*z₂ R)*d₃ R T) - M R T := by
    dsimp only [W,M,z₁,z₂,z₃,d₁,d₂,d₃,deltaCodigoF2]
    ring
  have hsum := congrArg mediaParReposicion (funext fun R => funext (hpt R))
  simp only [mediaPar_resta,mediaPar_izquierda,mediaPar_derecha,sub_self,mediaPar_suma] at hsum
  rw [mediaPar_salto_codigo (fun R => z₂ R*z₃ R) hij hm hmn,
    mediaPar_salto_codigo (fun R => z₃ R*z₁ R) hjk hm hmn,
    mediaPar_salto_codigo (fun R => z₁ R*z₂ R) hik.symm hm hmn] at hsum
  rw [← mediaRect_sumaF2, ← mediaRect_sumaF2] at hsum
  have hx (R : Rect (m+1) n) :
      z₂ R*z₃ R*(lambda m n*Zbar R i j+xi R i j) +
      z₃ R*z₁ R*(lambda m n*Zbar R j k+xi R j k) +
      z₁ R*z₂ R*(lambda m n*Zbar R k i+xi R k i) = (3*lambda m n)*W R + X R := by
    dsimp only [W,X,z₁,z₂,z₃]; ring
  simp only [hx,mediaRect_sumaF2,mediaRect_escalarF2] at hsum
  change 3*lambda m n*mediaRect W = mediaParReposicion M - mediaRect X
  linarith

end Erdos725.Articulo2
