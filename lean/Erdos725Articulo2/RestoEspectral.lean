import Erdos725Articulo1.Coeficiente

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

private theorem resto_log_positivo {x : ℝ} (hx : 0≤x) (hx' : x<1) :
    let R := -Real.log (1-x)-x-x^2/2-x^3/3
    0≤R ∧ R≤x^4/(4*(1-x)) := by
  let f := fun u : ℝ => -Real.log (1-u)-u-u^2/2-u^3/3
  let g := fun u : ℝ => u^4/(4*(1-u))-f u
  have hf (u : ℝ) (hu : u<1) : HasDerivAt f (u^3/(1-u)) u := by
    have hlog := (((hasDerivAt_id u).const_sub 1).log (by dsimp; linarith))
    have hsum := (((hlog.neg.sub (hasDerivAt_id u)).sub (((hasDerivAt_id u).pow 2).div_const 2)).sub
      (((hasDerivAt_id u).pow 3).div_const 3))
    convert hsum using 1
    dsimp
    field_simp [(sub_pos.mpr hu).ne']
    ring
  have hg (u : ℝ) (hu : u<1) : HasDerivAt g (u^4/(4*(1-u)^2)) u := by
    have H := ((((hasDerivAt_id u).pow 4).div (((hasDerivAt_id u).const_sub 1).const_mul 4)
      (by dsimp; linarith)).sub (hf u hu))
    convert H using 1
    dsimp
    field_simp [(sub_pos.mpr hu).ne']
    ring
  have mono (p v : ℝ→ℝ) (h : ∀ u, u<1 → HasDerivAt p (v u) u)
      (hp : ∀ u, 0≤u → u<1 → 0≤v u) : p 0 ≤ p x := by
    let D := Set.Ico (0:ℝ) 1
    have hm := monotoneOn_of_deriv_nonneg (convex_Ico (0:ℝ) 1)
      (fun u (hu : u∈D) => (h u hu.2).continuousAt.continuousWithinAt)
      (fun u hu => (h u (interior_subset hu).2).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' : u∈D := interior_subset hu
        rw [(h u hu'.2).deriv]; exact hp u hu'.1 hu'.2)
    exact hm (by simp) ⟨hx,hx'⟩ hx
  have h1 := mono f _ hf (fun u h0 hu => div_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr hu.le))
  have h2 := mono g _ hg (fun u h0 _ => div_nonneg (pow_nonneg h0 4) (by positivity))
  simp [g,f] at h1 h2
  exact ⟨by linarith,by linarith⟩

private theorem log_det_gram_espectro {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : ‖A‖<1) :
    let H := (gram_semidefinida A).isHermitian
    Real.log (1-Aᵀ*A).det=∑ i,Real.log (1-H.eigenvalues i) := by
  let H := (gram_semidefinida A).isHermitian
  let V := H.eigenvectorUnitary
  let x := H.eigenvalues
  let e := Unitary.conjStarAlgAut ℝ _ V
  have hspec : Aᵀ*A=e (diagonal x) := by
    simpa [e,V,x,Function.comp_def] using H.spectral_theorem
  have hd : (1 : Matrix (Fin n) (Fin n) ℝ)-diagonal x=diagonal (fun i => 1-x i) := by
    ext i j
    by_cases hh : i=j <;> simp [hh]
  have hdiag : (1-Aᵀ*A)=e (diagonal (fun i => 1-x i)) := by
    rw [hspec,← map_one e,← map_sub,hd]
  have hnorm : ‖A‖^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr h) (by positivity : 0<1+‖A‖)]
  have hlt (i) : x i<1 := (espectro_gram A i).2.trans_lt hnorm
  dsimp only
  rw [hdiag]
  dsimp only [e]
  rw [Unitary.conjStarAlgAut_apply,det_mul,det_mul,mul_right_comm,← det_mul,
    ← Unitary.coe_star,Unitary.coe_mul_star_self,det_one,one_mul,det_diagonal,
    Real.log_prod (fun i _ => (sub_pos.mpr (hlt i)).ne')]

theorem desarrollo_W_por_espectro {m n : ℕ} (R : Fin m → Equiv.Perm (Fin n)) (h : ‖Centrada R‖<1) :
    let B := (Centrada R)ᵀ*Centrada R
    let Z := Wfila R - (B^2).trace/4-(B^3).trace/6
    0≤Z ∧ Z ≤ (B^4).trace/(8*(1-‖Centrada R‖^2)) := by
  let A := Centrada R
  let B := Aᵀ*A
  let H := (gram_semidefinida A).isHermitian
  let x := H.eigenvalues
  have hpos : 0<1-‖A‖^2 := by
    have hh : ‖A‖<1 := h
    nlinarith [norm_nonneg A,mul_pos (sub_pos.mpr hh) (by positivity : 0<1+‖A‖)]
  have hlt (i) : x i<1 := (espectro_gram A i).2.trans_lt (by linarith)
  have htr (p : ℕ) : (B^p).trace = ∑ i, x i^p := by
    simpa only [pow_zero,mul_one,one_mul] using traza_potencias_resolvente H hlt p 0
  have htr1 : B.trace=∑ i,x i := by simpa using htr 1
  have hlog : Real.log (1-B).det=∑ i,Real.log (1-x i) := log_det_gram_espectro h
  let f := fun i => -Real.log (1-x i)-x i-x i^2/2-x i^3/3
  have hp (i) : 0≤f i := (resto_log_positivo (espectro_gram A i).1 (hlt i)).1
  have hu (i) : f i≤x i^4/(4*(1-‖A‖^2)) := by
    apply (resto_log_positivo (espectro_gram A i).1 (hlt i)).2.trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith [(espectro_gram A i).2]
  have hs := sum_le_sum (s:=univ) (fun i _ => hu i)
  rw [← sum_div,← htr] at hs
  have hf : (∑ i,f i)=2*(Wfila R-(B^2).trace/4-(B^3).trace/6) := by
    change _=2*(-Real.log (1-B).det/2-B.trace/2-_/4-_/6)
    rw [hlog,htr1,htr,htr]
    simp only [f,sum_sub_distrib,← sum_div,sum_neg_distrib]; ring
  have hs0 := sum_nonneg (s:=univ) (fun i _ => hp i)
  rw [hf] at hs hs0
  change 0 ≤ Wfila R-(B^2).trace/4-(B^3).trace/6 ∧ _ ≤ (B^4).trace/(8*(1-‖A‖^2))
  constructor
  · linarith
  · have eq : (B^4).trace/(4*(1-‖A‖^2))/2=(B^4).trace/(8*(1-‖A‖^2)) := by field_simp; ring
    rw [←eq]; linarith

end Erdos725.Articulo2
