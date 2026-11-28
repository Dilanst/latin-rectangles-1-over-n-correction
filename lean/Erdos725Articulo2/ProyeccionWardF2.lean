import Erdos725Articulo2.GreenRegularF2
import Erdos725Articulo1.WardMargenes

open Finset Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2

variable {n : ℕ}

/-- Proyección en el espacio de funciones de una casilla que son suma de dos potenciales de línea. -/
noncomputable def proyWardF2 (p : Matrix (Fin n) (Fin n) ℝ) (f : Fin n × Fin n → ℝ)
    (e : Fin n × Fin n) : ℝ :=
  ∑ l : Fin n × Fin n, pesoTorre (p l.1 l.2)*f l*greenCasillas p e l

theorem proy_aditivaF2 (p : Matrix (Fin n) (Fin n) ℝ)
    (hu : IsUnit (hessianoAjustado (p.map pesoTorre)).det) (u v : Fin n → ℝ) (e : Fin n × Fin n) :
    proyWardF2 p (fun f => u f.1 + v f.2) e = u e.1 + v e.2 := by
  have h (i j) : pesoTorre (p i j)*(u i+v j)*greenCasillas p e (i,j) =
    u i*(pesoTorre (p i j)*greenCasillas p (i,j) e) +
      v j*(pesoTorre (p i j)*greenCasillas p (i,j) e) := by
    rw [green_casillas_simetrica_H7 p e (i,j)]; ring
  obtain ⟨hr,hc⟩ := ward_margenes_green p hu e
  simp only [proyWardF2,Fintype.sum_prod_type,h,sum_add_distrib]
  rw [sum_comm (f := fun i j => v j*(pesoTorre (p i j)*greenCasillas p (i,j) e))]
  simp [← mul_sum,hr,hc]

theorem proy_es_aditivaF2 (p : Matrix (Fin n) (Fin n) ℝ) (f : Fin n × Fin n → ℝ) :
    ∃ u v : Fin n → ℝ, ∀ e, proyWardF2 p f e = u e.1+v e.2 := by
  let g (a : LineaT n) := ∑ l : Fin n × Fin n, pesoTorre (p l.1 l.2)*f l*
    (greenTorre p a (.inl l.1)+greenTorre p a (.inr l.2))
  refine ⟨fun i => g (.inl i), fun j => g (.inr j), ?_⟩
  intro e
  dsimp only [g,proyWardF2]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  dsimp only [greenCasillas]
  ring

theorem proy_idempotenteF2 (p : Matrix (Fin n) (Fin n) ℝ)
    (hu : IsUnit (hessianoAjustado (p.map pesoTorre)).det) (f : Fin n × Fin n → ℝ) (e : Fin n × Fin n) :
    proyWardF2 p (proyWardF2 p f) e = proyWardF2 p f e := by
  obtain ⟨u,v,he⟩ := proy_es_aditivaF2 p f
  rw [funext he,proy_aditivaF2 p hu]

theorem proy_autoadjuntaF2 (p : Matrix (Fin n) (Fin n) ℝ) (f g : Fin n × Fin n → ℝ) :
    (∑ e, pesoTorre (p e.1 e.2)*f e*proyWardF2 p g e) =
      ∑ e, pesoTorre (p e.1 e.2)*proyWardF2 p f e*g e := by
  simp only [proyWardF2,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [green_casillas_simetrica_H7 p b a]
  ring

theorem proy_contraccion_residuoF2 (p : Matrix (Fin n) (Fin n) ℝ)
    (hu : IsUnit (hessianoAjustado (p.map pesoTorre)).det) (hnn : ∀ i j, 0 ≤ pesoTorre (p i j))
    (f : Fin n × Fin n → ℝ) :
    ∑ e, pesoTorre (p e.1 e.2)*(f e-proyWardF2 p f e)^2 ≤
      ∑ e, pesoTorre (p e.1 e.2)*(f e)^2 := by
  let g := proyWardF2 p f
  have he := proy_autoadjuntaF2 p f g
  simp only [g,proy_idempotenteF2 p hu] at he
  change (∑ e, pesoTorre (p e.1 e.2)*f e*g e) = ∑ e, pesoTorre (p e.1 e.2)*g e*g e at he
  have hh e : pesoTorre (p e.1 e.2)*(f e-g e)^2 =
      pesoTorre (p e.1 e.2)*(f e)^2 - 2*(pesoTorre (p e.1 e.2)*f e*g e) +
        pesoTorre (p e.1 e.2)*g e*g e := by ring
  change (∑ e, pesoTorre (p e.1 e.2)*(f e-g e)^2) ≤ _
  simp only [hh,sum_add_distrib,sum_sub_distrib,← mul_sum,he]
  have hpos : 0 ≤ ∑ e : Fin n × Fin n, pesoTorre (p e.1 e.2)*g e*g e := sum_nonneg fun e _ =>
    by rw [mul_assoc,← sq]; exact mul_nonneg (hnn _ _) (sq_nonneg _)
  linarith

/-- La corrección de Ward en el soporte depende de Q menos su proyección. -/
theorem correction_Q_regularF2 {d : ℕ} (hn : 0<n) (hd : 3≤d)
    (M : Fin n → Fin n → Prop) [DecidableRel M] {M₀ γ : ℝ}
    (hγ : 0<γ) (hcl : MascaraRegularClase M d M₀ γ) {i j : Fin n} (hij : M i j) :
    let x := 1/(d:ℝ)
    let p := x • matriz M
    let q := fun f : Fin n × Fin n => CoefResidual.Q (p-U n) f.1 f.2
    correccionWard p (i,j) = ((1-x)/(2*(1-2*x)))*(2*derivPesoTorre x/(escalaGreenF2 d))*
      (q (i,j)-proyWardF2 p q (i,j)) := by
  intro x p q
  let s := escalaGreenF2 d
  let b := p-U n
  let g := ((n:ℝ)-d)/d
  let A (a : Fin n) := derivLogTorre x - 2 + derivPesoTorre x * s⁻¹ *
     (2-1/(n:ℝ)+CoefResidual.D b g (.inl a))
  let B (t : Fin n) := derivPesoTorre x * s⁻¹ * CoefResidual.D b g (.inr t)
  let c := 2*derivPesoTorre x/s
  have hp (a t : Fin n) (hat : M a t) : p a t=x := by simp [p,matriz,hat]
  have herr (a t : Fin n) (hat : M a t) : errorWard p (a,t)=A a+B t-c*q (a,t) := by
    dsimp only [errorWard]
    rw [hp a t hat,green_diagonal_soporteF2 hn hd M hγ hcl hat]
    dsimp only [A,B,c,q,b,s,g,p,x]; ring
  obtain ⟨_,_,_,hgap⟩ := punto_torre_regular M hd hcl
  have hdet : IsUnit (hessianoAjustado (p.map pesoTorre)).det :=
    isUnit_iff_ne_zero.mpr (det_hessiano_pos_de_brecha _ hγ hgap).ne'
  have he : proyWardF2 p (errorWard p) (i,j) =
      proyWardF2 p (fun l => A l.1+B l.2) (i,j)-c*proyWardF2 p q (i,j) := by
    unfold proyWardF2
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    rcases l with ⟨a,t⟩
    by_cases hat : M a t
    · dsimp only
      rw [herr a t hat]; ring
    · have h0 : p a t=0 := by simp [p,matriz,hat]
      simp [h0,pesoTorre]
  rw [proy_aditivaF2 p hdet] at he
  have he' : (∑ a, ∑ t, pesoTorre (p a t)*errorWard p (a,t)*greenCasillas p (i,j) (a,t)) =
      A i+B j-c*proyWardF2 p q (i,j) := by
    simpa only [proyWardF2,Fintype.sum_prod_type] using he
  unfold correccionWard
  rw [hp i j hij,he',herr i j hij]
  dsimp only [c,s]; ring

end Erdos725.Articulo2
