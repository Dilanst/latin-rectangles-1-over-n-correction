import Erdos725Articulo2.PesoLargoFisicoE
import Erdos725Articulo2.ColaMuFisicaE

open MeasureTheory Set
open scoped ENNReal

namespace Erdos725.Articulo2

theorem expansion_una_fila : HipExpansionUnaFila := by
  intro a ha
  obtain ⟨K,hK,hpt⟩ := peso_largo_fisicoE a ha
  obtain ⟨Q,hQ,hZn⟩ := peso_y_coeficiente_arbolE a ha
  refine ⟨max K Q,le_trans hQ (le_max_right ..),?_⟩
  intro n hn
  obtain ⟨_,hZ,hy⟩ := hZn n hn
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  refine ⟨hZ,hy.trans (div_le_div_of_nonneg_right (le_max_right ..) hN.le),?_⟩
  intro G hG
  let Z := pesoUnaFila a n
  let T := (n:ℝ)/8
  let X := (ciclosCuatro G:ℝ)
  let D := K*(X+1)/(n:ℝ)^5
  let A := Ici T
  let H := fun t : ℝ => Real.exp (-t+(n:ℝ)*psiArbol a t)
  let V := fun t : ℝ => t⁻¹^4*H t
  let f := fun t : ℝ => Real.exp (-t)*polinomioMu G t
  have hzi : (∫ t in A,H t)=Z := rfl
  have hpos : 0<Z := hZ
  have hI : IntegrableOn H A := by
    by_contra h
    exact hpos.ne' (hzi.symm.trans (integral_undef h))
  have hvi : IntegrableOn V A := by
    apply hI.mono' (((by fun_prop : Measurable (fun t : ℝ => t⁻¹^4)).aestronglyMeasurable.mul
      hI.aestronglyMeasurable))
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=A) measurableSet_Ici] with t ht
    have ht1 : 1≤t := by
      have hN' : (8:ℝ)≤n := by exact_mod_cast (show 8≤n by omega)
      exact (show (1:ℝ)≤(n:ℝ)/8 by linarith).trans ht
    have hi : t⁻¹≤1 := inv_le_one_of_one_le₀ ht1
    have hi' : 0≤t⁻¹ := inv_nonneg.mpr (by linarith)
    have hH : 0≤H t := (Real.exp_pos _).le
    change ‖V t‖ ≤ H t
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤V t by exact mul_nonneg (pow_nonneg hi' _) hH)]
    exact mul_le_of_le_one_left hH (pow_le_one₀ hi' hi)
  have hfi : IntegrableOn f A := (integrable_integrando_muE G).mono_set
    (fun _ ht => (show 0<T by dsimp [T]; positivity).trans_le ht)
  let l := fun t => H t+X*V t
  let u := fun t => l t+D*H t
  have hl : IntegrableOn l A := hI.add (hvi.const_mul X)
  have hu : IntegrableOn u A := hl.add (hI.const_mul D)
  have hcross (t : ℝ) (ht : t∈A) : l t ≤ f t ∧ f t ≤ u t := by
    obtain ⟨h1,h2⟩ := hpt n hn G hG t ht
    change H t*(1+X*t⁻¹^4)≤f t at h1
    change f t≤H t*(1+X*t⁻¹^4+D) at h2
    constructor
    · exact le_trans (le_of_eq (by dsimp [l,V]; ring)) h1
    · exact h2.trans_eq (by dsimp [u,l,V]; ring)
  have hvl : (∫ t in A,V t)=yUnaFila a n*Z := by
    change _ = ((∫ t in A,V t)/Z)*Z
    rw [div_mul_cancel₀ _ hpos.ne']
  have hli : (∫ t in A,l t)=Z+X*(yUnaFila a n*Z) := by
    change (∫ t in A,H t+X*V t)=_
    rw [integral_add hI (hvi.const_mul X),integral_const_mul,hvl,hzi]
  have hui : (∫ t in A,u t)=Z+X*(yUnaFila a n*Z)+D*Z := by
    change (∫ t in A,l t+D*H t)=_
    rw [integral_add hl (hI.const_mul D),integral_const_mul,hli,hzi]
  have hlo := setIntegral_mono_on hl hfi (show MeasurableSet A from measurableSet_Ici)
    (fun t ht => (hcross t ht).1)
  have hhi := setIntegral_mono_on hfi hu (show MeasurableSet A from measurableSet_Ici)
    (fun t ht => (hcross t ht).2)
  rw [hli] at hlo
  rw [hui] at hhi
  have h1 : 1+X*yUnaFila a n≤(∫ t in A,f t)/Z := (le_div_iff₀ hpos).2 (by linarith)
  have h2 : (∫ t in A,f t)/Z≤1+X*yUnaFila a n+D := (div_le_iff₀ hpos).2 (by linarith)
  have htail := (cola_mu_fisicaE ha hn hG).2
  change |(evitaSoporte 1 G:ℝ)/Z-(∫ t in A,f t)/Z|≤_ at htail
  obtain ⟨hlow,hup⟩ := abs_le.mp htail
  have hX : 0≤X := Nat.cast_nonneg _
  have hD : D ≤ max K Q*(X+1)/(n:ℝ)^5 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith)) (by positivity)
  change -errorUnaFila a n≤(evitaSoporte 1 G:ℝ)/Z-1-X*yUnaFila a n ∧
    (evitaSoporte 1 G:ℝ)/Z-1-X*yUnaFila a n≤ max K Q*(X+1)/(n:ℝ)^5+errorUnaFila a n
  constructor <;> linarith

end Erdos725.Articulo2
