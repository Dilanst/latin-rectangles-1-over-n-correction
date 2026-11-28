import Erdos725Articulo2.A17Entradas
import Erdos725Articulo1.CotasFormaTorre

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

namespace FormaA17

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
noncomputable abbrev nuc {n : ℕ} (b : Mat n) := CoefResidual.K b
noncomputable def v {n : ℕ} (b : Mat n) (i : LineasMenor n) : ℝ :=
  -nuc b i i - diagGramMenor b i
noncomputable def iz {n : ℕ} (b : Mat n) (i j : Fin n) := -(nuc b (.inl i) (.inl j))
noncomputable def de {n : ℕ} (b : Mat n) (i j : Fin n) := -(nuc b (.inr i) (.inr j))
noncomputable def y {n : ℕ} (b : Mat n) (i j : Fin n) := nuc b (.inl i) (.inr j) - b i j
noncomputable def j₀ {n : ℕ} (b : Mat n) := ∑ i : Fin n, v b (.inr i)
noncomputable def t₂ {n : ℕ} (b : Mat n) := ∑ i : Fin n, ∑ j : Fin n, de b i j*de b j i
noncomputable def q₂ {n : ℕ} (b : Mat n) := ∑ i : LineasMenor n, v b i*v b i
noncomputable def q₃ {n : ℕ} (b : Mat n) := ∑ i : LineasMenor n, ∑ j : LineasMenor n,
  v b i*nuc b i j*v b j
noncomputable def cIz {n : ℕ} (b : Mat n) := ∑ i, ∑ j, iz b i j*iz b i j*iz b i j
noncomputable def cDe {n : ℕ} (b : Mat n) := ∑ i, ∑ j, de b i j*de b i j*de b i j
noncomputable def cBy {n : ℕ} (b : Mat n) := ∑ i, ∑ j, b i j*y b i j*y b i j
noncomputable def cY {n : ℕ} (b : Mat n) := ∑ i, ∑ j, y b i j*y b i j*y b i j

/-- Las ocho sumas y el cuadrado de j₀ que hay que trasladar en A.17. -/
theorem forma {n : ℕ} {D : Mat n} (h : ‖D-U n‖<1) :
    let b := D-U n
    phiTorre D = t₂ b + (1/2)*(j₀ b*j₀ b) + (-(3/2))*j₀ b +
      (n:ℝ)*((-(3/4))*q₂ b + (1/2)*q₃ b + (-(1/3))*(cIz b + cDe b) +
        2*cBy b + (2/3)*cY b) - 1/12 := by
  let b := D-U n
  have hI (i j : Fin n) : iz b i j = CoefResidual.Izq b i j := by simp [iz,CoefResidual.K]
  have hD (i j : Fin n) : de b i j = CoefResidual.Der b i j := by simp [de,CoefResidual.K]
  have hY (i j : Fin n) : y b i j = (b*CoefResidual.G b-b) i j := rfl
  have htr : t₂ b = ((CoefResidual.B b)^2*(CoefResidual.G b)^2).trace := by
    rw [cuadrado_resolvente_torre b h]
    simp [t₂,hD,Matrix.trace,Matrix.mul_apply]
  have hj : j₀ b=(CoefResidual.B b*CoefResidual.G b).trace-(CoefResidual.B b).trace := by
    simp [j₀,v,diagGramMenor,CoefResidual.K,CoefResidual.Der,CoefResidual.B,
      Matrix.trace,sum_sub_distrib]
  have hv : v b = -(Matrix.diag (nuc b)) -
      Sum.elim (Matrix.diag (b*bᵀ)) (Matrix.diag (CoefResidual.B b)) := rfl
  have hq : terminoCuadratico (nuc b) (v b) = (-(3/4))*q₂ b + (1/2)*q₃ b := by
    have he : v b ⬝ᵥ (nuc b *ᵥ v b) = q₃ b := by
      simp only [dotProduct,Matrix.mulVec,q₃,Finset.mul_sum,← mul_assoc]
    rw [terminoCuadratico,he]
    change -(3/4)*q₂ b+q₃ b/2=_
    ring
  have hCI : cIz b = sumaCeldas (fun i j => CoefResidual.Izq b i j^3) := by simp [cIz,sumaCeldas,hI,pow_succ]
  have hCD : cDe b = sumaCeldas (fun i j => CoefResidual.Der b i j^3) := by simp [cDe,sumaCeldas,hD,pow_succ]
  have hCY : cY b = sumaCeldas (fun i j => (b*CoefResidual.G b-b) i j^3) := by simp [cY,sumaCeldas,hY,pow_succ]
  have hCB : cBy b = sumaCeldas (fun i j => b i j*(b*CoefResidual.G b-b) i j^2) := by
    simp [cBy,sumaCeldas,hY,pow_two,mul_assoc]
  change phiTorre D = t₂ b + _ + _ + _ - _
  unfold phiTorre
  change _ + _ - _ + (n:ℝ)*(terminoCuadratico (nuc b) _ - _ + _ + _) - _ = _
  rw [← hv,hq,htr,hj,hCI,hCD,hCY,hCB]
  ring

end FormaA17
end Erdos725.Articulo2
