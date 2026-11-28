import Erdos725Articulo2.CotasExponentesFisicos
import Erdos725Articulo2.ComparacionExponentesGamma

open Set MeasureTheory Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

noncomputable def exponenteFisicoDos {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (s : ℝ) : ℝ :=
  exponenteGramDos ((D-U K)ᵀ*(D-U K)) s + (coefFisico D s).re/K+segundoWickFisico D s

/-- Expansión gamma sobre la clase: al retirar las trazas de orden ≥3 del
logaritmo determinantal, la pérdida es C tr(B³)/√K. -/
theorem reduccion_gamma_traza_tres {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ k0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ K : ℕ, k0≤K → ∀ D : Matrix (Fin K) (Fin K) ℝ,
      D∈doublyStochastic ℝ (Fin K) → (∀ i j, D i j≤M/K) → ‖D-U K‖≤1-γ →
      let B := (D-U K)ᵀ*(D-U K)
      let Y := integralExponenteGamma K (γ/4) (fun t => exponenteFisicoDos D ((K:ℝ)/t))
      0<Y ∧ |calE D-Real.log Y|≤C/(K:ℝ)^3+C*(B^3).trace/Real.sqrt K := by
  obtain ⟨k₁,L,hL,h₁⟩ := gamma_segundo_determinante hM hγ hg
  obtain ⟨k₂,Q,hQ,h₂⟩ := cotas_ordenes_wick hM hγ hg
  obtain ⟨k₃,h₃⟩ := comparar_exponentes_gamma (show 0<γ/4 by positivity)
  let A := 9*M+Q+Q
  let C := (4*Real.exp (2*A))*(12/γ)
  refine ⟨max 1 (max k₁ (max k₂ k₃)),max L C,hL.trans (le_max_left _ _),?_⟩
  intro K hK D hD he hgap
  let b := D-U K
  let B := bᵀ*b
  let s (t : ℝ) := (K:ℝ)/t
  let δ := γ/4
  let Z := ventanaFisica K δ
  let p (x : ℝ) := (coefFisico D x).re/K
  let q := segundoWickFisico D
  let H (x : ℝ) := hDet B x/hDet B 1
  let X (t : ℝ) := (Real.log (H (s t))+p (s t))+q (s t)
  let Y (t : ℝ) := exponenteFisicoDos D (s t)
  have hk : 0<K := by omega
  have hn : (1:ℝ)≤K := by exact_mod_cast (show 1≤K by omega)
  have hm := (margenes_centrados_traza hk D hD he).2.2
  have hb3 := (potencias_gram_acotadas b (hgap.trans (by linarith)) (j:=3) (by decide)).1
  have hz := ventana_fisica_medible K δ
  have hs : Measurable s := measurable_const.div measurable_id
  have hp : Measurable p := by simpa only [Diagramas.base_exceso_fisico hk] using base_wick_medible D
  have hq := segundo_wick_medible D
  have hH : Measurable H := by
    dsimp only [H,hDet]
    apply Measurable.div _ measurable_const
    apply Measurable.pow_const
    simp only [Matrix.det_apply',Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have hX : Measurable X := ((Real.measurable_log.comp (hH.comp hs)).add (hp.comp hs)).add (hq.comp hs)
  have hY : Measurable Y := by
    have hB : Measurable (fun x : ℝ => exponenteGramDos B x) := by unfold exponenteGramDos; fun_prop
    exact ((hB.comp hs).add (hp.comp hs)).add (hq.comp hs)
  have hb t (ht : t∈Z) : |X t|≤A ∧ |Y t|≤A ∧
      |X t-Y t|≤0+(12/γ*(B^3).trace) * |(K:ℝ)/t-1| := by
    obtain ⟨hP,hS⟩ := h₂ K (by omega) D hD he hgap (s t) ht.2
    have hp' := hP.trans (div_le_self hQ hn)
    have hq' := hS.trans (div_le_self hQ (one_le_pow₀ hn))
    have hB := cota_exponente_gram b hγ hg hgap hm ht.2
    have hX' : |X t|≤A := (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans
      (add_le_add (add_le_add hB.2 hp') hq'))
    have hY' : |Y t|≤A := (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans
      ((add_le_add (add_le_add hB.1 hp') hq').trans (by dsimp [A]; linarith)))
    refine ⟨hX',hY',?_⟩
    have hh := (prefactor_gram_hasta_dos b hγ hg hgap ht.2).2
    change |(Real.log (H (s t))+p (s t)+q (s t))-(exponenteGramDos B (s t)+p (s t)+q (s t))|≤_
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,exponenteGramDos,←sub_sub]
    exact hh.trans_eq (by dsimp [B,b,s]; ring)
  obtain ⟨hx,hy,herr⟩ := h₃ K (by omega) X Y hX hY A 0 (12/γ*(B^3).trace) (le_refl _) (by positivity) hb
  obtain ⟨_,hcal⟩ := h₁ K (by omega) D hD he hgap
  have hrep : integralExponenteGamma K δ X =
      ∫ t in Z, H (s t)*Real.exp (p (s t)+q (s t))*densidadGamma K t := by
    apply setIntegral_congr_fun hz
    intro t ht
    have hh := (prefactor_gram_hasta_dos b hγ hg hgap ht.2).1
    dsimp only [X]
    rw [show Real.log (H (s t))+p (s t)+q (s t)=Real.log (H (s t))+(p (s t)+q (s t)) by ring,
      Real.exp_add,Real.exp_log hh]
  change |calE D-Real.log (∫ t in Z, H (s t)*Real.exp (p (s t)+q (s t))*densidadGamma K t)|≤_ at hcal
  rw [←hrep] at hcal
  refine ⟨hy,(abs_sub_le _ (Real.log (integralExponenteGamma K δ X)) _).trans ?_⟩
  have hb' : |Real.log (integralExponenteGamma K δ X)-Real.log (integralExponenteGamma K δ Y)|≤
      C*(B^3).trace/Real.sqrt K := herr.trans_eq (by dsimp [C]; ring)
  apply (add_le_add hcal hb').trans
  exact add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hb3) (Real.sqrt_nonneg _))

end Erdos725.Articulo2
