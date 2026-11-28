import Erdos725Articulo2.PrefactorTrazaTres
import Erdos725Articulo2.TrazasFactoresPolares

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

private theorem dentro_espectral {K : ℕ} {γ : ℝ} (hγ : 0<γ) (hg : γ≤1) (σ : Fin K→ℝ)
    (hσ : ∀i, 0≤σ i ∧ σ i≤1-γ) {s : ℝ} (hs : |s-1|≤γ/4) :
    ∀i, s^2*(σ i)^2<1 := by
  intro i
  have hsn := abs_le.mp hs
  have hsp : 0<s := by linarith
  have h := mul_le_mul (show s≤1+γ/4 by linarith) (hσ i).2 (hσ i).1 (by linarith)
  have hu : s*σ i<1 := h.trans_lt (by nlinarith [sq_nonneg γ])
  have hp := mul_nonneg hsp.le (hσ i).1
  rw [←mul_pow]
  nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0<1+s*σ i)]

/-- Expansión del prefactor determinantal en las trazas de la matriz física.
La única información espectral requerida es la brecha de clase. -/
theorem prefactor_gram_hasta_dos {K : ℕ} (b : Matrix (Fin K) (Fin K) ℝ) {γ s : ℝ}
    (hγ : 0<γ) (hg : γ≤1) (hb : ‖b‖≤1-γ) (hs : |s-1|≤γ/4) :
    let B := bᵀ*b
    0 < hDet B s/hDet B 1 ∧
    |Real.log (hDet B s/hDet B 1) - (s^2-1)/2*B.trace - (s^4-1)/4*(B^2).trace| ≤
      (12/γ) * |s-1| * (B^3).trace := by
  obtain ⟨σ,X,Y,hXY,hX,hY,hh,_⟩ := factorizacion_espectral_polar b
  have hdet := raizEspectral_cuadrado b X Y σ hXY hX hY
  have hσ i := And.intro (hh i).1 ((hh i).2.trans hb)
  have h1 : ∀ i, (σ i)^2<1 := by
    simpa using dentro_espectral hγ hg σ hσ (s:=1) (by simp only [sub_self,abs_zero]; positivity)
  have hnorm := prefactor_ventana_real (bᵀ*b) σ hdet s h1 (dentro_espectral hγ hg σ hσ hs)
  have h := prefactor_hasta_traza_dos hγ hg σ hσ hs
  rw [hnorm,Complex.ofReal_re] at h
  have hr := traza_potencias_factores b X Y σ hXY hX hY
  have htr₁ : (bᵀ*b).trace=∑ i, σ i^2 := by simpa using hr 1
  have htr₂ : ((bᵀ*b)^2).trace=∑ i, σ i^4 := hr 2
  have htr₃ : ((bᵀ*b)^3).trace=∑ i, σ i^6 := hr 3
  simpa only [←htr₁,←htr₂,←htr₃] using h

/-- La integral de segundo orden no depende de la elección de los valores
singulares y lleva directamente el cociente de determinantes. -/
theorem gamma_segundo_determinante {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ k0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ K : ℕ, k0≤K → ∀ D : Matrix (Fin K) (Fin K) ℝ,
      D∈doublyStochastic ℝ (Fin K) → (∀ i j, D i j≤M/K) → ‖D-U K‖≤1-γ →
      let B := (D-U K)ᵀ*(D-U K)
      let Y := ∫ t in {t : ℝ | 0<t ∧ |(K:ℝ)/t-1|≤γ/4},
        hDet B ((K:ℝ)/t)/hDet B 1 *
        Real.exp ((coefFisico D (((K:ℝ)/t:ℝ):ℂ)).re/K+segundoWickFisico D ((K:ℝ)/t)) * densidadGamma K t
      0<Y ∧ |calE D-Real.log Y| ≤ C/(K:ℝ)^3 := by
  obtain ⟨k,C,hC,h⟩ := gamma_segundo_sin_resto_interior hM hγ hg
  refine ⟨k,C,hC,?_⟩
  intro K hK D hD he hgap
  obtain ⟨σ,hσ,hdet,hy,hlog⟩ := h K hK D hD he hgap
  let B := (D-U K)ᵀ*(D-U K)
  let s (t : ℝ) := (K:ℝ)/t
  let Z := {t : ℝ | 0<t ∧ |s t-1|≤γ/4}
  let F (t : ℝ) := Real.exp ((coefFisico D (s t)).re/K+segundoWickFisico D (s t))
  have h1 : ∀ i, (σ i)^2<1 := by
    simpa using dentro_espectral hγ hg σ hσ (s:=1) (by simp only [sub_self,abs_zero]; positivity)
  have hZ : MeasurableSet Z := measurableSet_Ioi.inter (measurableSet_le
    (show Measurable (fun t : ℝ => |(K:ℝ)/t-1|) by fun_prop) measurable_const)
  have hi : (∫ t in Z, (prefactorVentana σ (s t)).re*F t*densidadGamma K t) =
      ∫ t in Z, (hDet B (s t)/hDet B 1)*F t*densidadGamma K t := by
    apply MeasureTheory.setIntegral_congr_fun hZ
    intro t ht
    dsimp only
    rw [prefactor_ventana_real B σ hdet _ h1 (dentro_espectral hγ hg σ hσ ht.2),Complex.ofReal_re]
  change 0<(∫ t in Z, (prefactorVentana σ (s t)).re*F t*densidadGamma K t) at hy
  change |calE D-Real.log (∫ t in Z, (prefactorVentana σ (s t)).re*F t*densidadGamma K t)| ≤ _ at hlog
  rw [hi] at hy hlog
  exact ⟨hy,hlog⟩

end Erdos725.Articulo2
