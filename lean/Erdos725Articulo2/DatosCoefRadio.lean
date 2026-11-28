import Erdos725Articulo2.CombinacionDiscoRadio
import Erdos725Articulo2.RestoRadio
import Erdos725Articulo1.EstaticaDeResto

open Finset Set Metric Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo2

noncomputable def cotaHradio (M : ℝ) := 4*(2+Real.exp M)*M
noncomputable def cotaG radioM := cotaPrefactor radioM (3/4)*(41*radioM^2)

theorem datos_coef_radio {M : ℝ} (hM : 1≤M) {n : ℕ} (hn : 0<n)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D∈doublyStochastic ℝ (Fin n)) (hm : ∀ i j, D i j≤M/n)
    (hr : radioLineas D≤1/4) (σ : Fin n→ℝ) (hs : ∀ i, 0≤σ i ∧ σ i≤1/4)
    (ht : ∑ i,(σ i)^2≤M*radioLineas D)
    (hdet : ∀ z : ℂ, raizEspectral σ z^2=(1-z^2 • ((D-U n)ᵀ*(D-U n)).map Complex.ofRealHom).det) :
    let F := fun z => prefactorVentana σ z-1
    let G := fun z => prefactorVentana σ z*coefFisico D z
    let Z := closedBall (1:ℂ) (3/8)
    DifferentiableOn ℂ F Z ∧ DifferentiableOn ℂ G Z ∧
    (∀ z∈Z, ‖F z‖≤cotaHradio M*radioLineas D) ∧
    (∀ z∈Z, ‖G z‖≤cotaG M*radioLineas D) ∧ F 1=0 ∧
    fe D=(G 1).re+(coefEnUno F 2).re ∧
    (∀ s : ℝ, |s-1|≤3/16 → |(prefactorVentana σ s).re|≤cotaPrefactor M (3/4) ∧
       Real.sqrt (detNormal D)*polinomioMenores (D-U n) s =
       (prefactorVentana σ s).re*(interpolantePolar (D-U n) σ s).re) := by
  let H := prefactorVentana σ
  let f := coefFisico D
  let F (z : ℂ) := H z-1
  let G (z : ℂ) := H z*f z
  let Z := closedBall (1:ℂ) (3/8)
  have hM0 : 0≤M := by linarith
  have hr0 : 0≤radioLineas D := (norm_nonneg _).trans (norma_radio hn D)
  have htM : ∑ i,(σ i)^2≤M := ht.trans (mul_le_of_le_one_right hM0 (hr.trans (by norm_num)))
  have hgap : ‖D-U n‖≤1-3/4 := (norma_radio hn D).trans (hr.trans_eq (by norm_num))
  have hh z (hz : z∈Z) : ‖z‖≤1+3/8 := by
    have h := norm_sub_le (z-1) (-1:ℂ)
    change dist z 1≤3/8 at hz
    rw [dist_eq_norm] at hz
    simp only [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_one] at h
    linarith
  have hx z hz := datos_disco_fisico D hn hD hM (by norm_num : 0<(3/4:ℝ)) (by norm_num)
    hm hgap σ (fun i => ⟨(hs i).1,(hs i).2.trans_eq (by norm_num)⟩) htM hdet z
    ((hh z hz).trans (by norm_num [Propagador.radio]))
  have hz3 z hz : ‖z‖≤3/2 := (hh z hz).trans (by norm_num)
  have Hdiff : DifferentiableOn ℂ H Z := fun z hz => (hx z hz).2.1.differentiableWithinAt
  have fDiff : DifferentiableOn ℂ f Z := fun z hz => (hx z hz).2.2.1.differentiableWithinAt
  have h1 : (1:ℂ)∈Z := mem_closedBall_self (by norm_num)
  have he1 : H 1=1 := div_self (hx _ h1).1
  have hmem (s : ℝ) (hh : |s-1|≤3/8) : (s:ℂ)∈Z := by
    change dist _ _≤_
    rw [dist_eq_norm,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hh
  have hsig (s : ℝ) (h : |s-1|≤3/8) (i) : s^2*(σ i)^2<1 := by
    have ht' := hz3 _ (hmem s h)
    rw [Complex.norm_real,Real.norm_eq_abs] at ht'
    have hp := mul_le_mul ht' (hs i).2 (hs i).1 (by norm_num : 0≤(3/2:ℝ))
    have hc := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (hs i).1) hp 2
    rw [mul_pow,sq_abs] at hc
    exact hc.trans_lt (by norm_num)
  have hs1 i : (σ i)^2<1 := by simpa using hsig 1 (by norm_num) i
  have hAna := Hdiff.analyticAt (closedBall_mem_nhds _ (by norm_num : 0<(3/8:ℝ)))
  have hT := segundo_del_prefactor D σ (by norm_num : 0<(3/8:ℝ)) (hgap.trans_lt (by norm_num)) hAna
    (fun s hs => prefactor_ventana_real _ σ hdet s hs1 (hsig s hs.le))
  have he2 : coefEnUno F 2=coefEnUno H 2 := by
    unfold coefEnUno F
    rw [iteratedDeriv_fun_sub hAna.contDiffAt contDiffAt_const,iteratedDeriv_const]
    norm_num
  refine ⟨Hdiff.sub (differentiableOn_const 1),Hdiff.mul fDiff,?_,?_,sub_eq_zero.mpr he1,?_,?_⟩
  · intro z hz
    exact prefactor_disco_radio (fun i => by rw [abs_of_nonneg (hs i).1]; exact (hs i).2)
      hM0 hr0 hr ht (hz3 z hz)
  · intro z hz
    rw [norm_mul]
    exact (mul_le_mul (hx z hz).2.2.2.1 (coeficiente_disco_radio hn hD hM hm hr (hz3 z hz))
      (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by dsimp [cotaG]; ring)
  · change fe D=(H 1*f 1).re+(coefEnUno F 2).re
    rw [he2,he1,one_mul]; exact hT
  · intro s hs'
    have hi := hs'.trans (by norm_num : (3/16:ℝ)≤3/8)
    exact ⟨(Complex.abs_re_le_norm _).trans (hx _ (hmem s hi)).2.2.2.1,
      producto_ventana_fisico D σ hdet s hs1 (hsig s hi)⟩

end Erdos725.Articulo2
