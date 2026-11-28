import Erdos725Articulo2.GammaFisicaSegundo
import Erdos725Articulo2.MedibilidadWick

open Set MeasureTheory Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

/-- Comparación multiplicativa de integrales positivas. La positividad de
la integral de F exp(r) ya garantiza su integrabilidad. -/
private theorem log_integral_sin_resto (Z : Set ℝ) (hZ : MeasurableSet Z) (F r : ℝ→ℝ)
    (hF : Measurable F) (hpos : ∀ t∈Z, 0≤F t) {δ : ℝ} (hr : ∀ t∈Z, |r t|≤δ)
    (hI : 0 < ∫ t in Z, F t*Real.exp (r t)) :
    0 < (∫ t in Z, F t) ∧
    |Real.log (∫ t in Z, F t*Real.exp (r t))-Real.log (∫ t in Z, F t)| ≤ δ := by
  let G := fun t => F t*Real.exp (r t)
  have hi : IntegrableOn G Z := by
    by_contra h
    exact hI.ne' (integral_undef h)
  have hFG (t : ℝ) (ht : t∈Z) : F t ≤ Real.exp δ*G t := by
    have ha := (abs_le.mp (hr t ht)).1
    have he : 1≤Real.exp (δ+r t) := Real.one_le_exp (by linarith)
    rw [Real.exp_add] at he
    simpa only [G,mul_left_comm,mul_one] using mul_le_mul_of_nonneg_left he (hpos t ht)
  have hGF (t : ℝ) (ht : t∈Z) : G t ≤ Real.exp δ*F t := by
    rw [mul_comm (Real.exp δ)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hr t ht)).2) (hpos t ht)
  have hiF : IntegrableOn F Z := by
    apply (hi.const_mul (Real.exp δ)).mono' hF.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hZ] with t ht
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hpos t ht)] using hFG t ht
  have hu := setIntegral_mono_on hi (hiF.const_mul (Real.exp δ)) hZ hGF
  have hl := setIntegral_mono_on hiF (hi.const_mul (Real.exp δ)) hZ hFG
  rw [integral_const_mul] at hu hl
  have hf0 := pos_of_mul_pos_right (hI.trans_le hu) (Real.exp_pos δ).le
  have hlog₁ := Real.log_le_log hI hu
  have hlog₂ := Real.log_le_log hf0 hl
  rw [Real.log_mul (Real.exp_pos δ).ne' hf0.ne',Real.log_exp] at hlog₁
  rw [Real.log_mul (Real.exp_pos δ).ne' hI.ne',Real.log_exp] at hlog₂
  exact ⟨hf0,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- La media gamma central contiene sólo el prefactor espectral y las dos
funciones físicas explícitas. El error total está fuera del logaritmo. -/
theorem gamma_segundo_sin_resto_interior {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ k0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ K : ℕ, k0≤K → ∀ D : Matrix (Fin K) (Fin K) ℝ,
      D∈doublyStochastic ℝ (Fin K) → (∀ i j, D i j≤M/K) → ‖D-U K‖≤1-γ →
      ∃ (σ : Fin K→ℝ), (∀ i, 0≤σ i ∧ σ i≤1-γ) ∧
      (∀ z : ℂ, raizEspectral σ z^2=(1-z^2 • ((D-U K)ᵀ*(D-U K)).map Complex.ofRealHom).det) ∧
      let Y := ∫ t in {t : ℝ | 0<t ∧ |(K:ℝ)/t-1|≤γ/4},
        (prefactorVentana σ (((K:ℝ)/t:ℝ):ℂ)).re *
        Real.exp ((coefFisico D (((K:ℝ)/t:ℝ):ℂ)).re/K+segundoWickFisico D ((K:ℝ)/t)) * densidadGamma K t
      0<Y ∧ |calE D-Real.log Y| ≤ C/(K:ℝ)^3 := by
  obtain ⟨k,A,hA,h⟩ := representacion_gamma_segundo hM hγ hg
  refine ⟨max 1 k,2*A,by positivity,?_⟩
  intro K hK D hD he hgap
  have hk : 0<K := by omega
  obtain ⟨σ,r,hσ,hdet,hr,hy,hlog⟩ := h K (by omega) D hD he hgap
  let s (t : ℝ) := (K:ℝ)/t
  let H (t : ℝ) := (prefactorVentana σ (s t)).re
  let e (t : ℝ) := (coefFisico D (s t)).re/K+segundoWickFisico D (s t)
  let Z := {t : ℝ | 0<t ∧ |s t-1|≤γ/4}
  let F (t : ℝ) := H t*Real.exp (e t)*densidadGamma K t
  let R (t : ℝ) := r (s t)
  have hs : Measurable s := measurable_const.div measurable_id
  have hz : MeasurableSet Z := measurableSet_Ioi.inter (measurableSet_le ((hs.sub measurable_const).abs) measurable_const)
  have hmf : Measurable F := by
    have hp : Measurable (fun s : ℝ => (coefFisico D s).re/K) := by
      simpa only [base_exceso_fisico hk] using base_wick_medible D
    have he' : Measurable e := (hp.comp hs).add ((segundo_wick_medible D).comp hs)
    have hd : Measurable (densidadGamma K) := by unfold densidadGamma; fun_prop
    exact (((prefactor_medible σ).comp hs).mul (Real.measurable_exp.comp he')).mul hd
  have hpos t (ht : t∈Z) : 0≤F t := by
    have hl := abs_le.mp ht.2
    have hsp : 0<s t := by linarith
    have hcov (u : ℝ) (hu : 0≤u) (hb : u≤1+γ/2) (i : Fin K) : u^2*(σ i)^2<1 := by
      have hh := mul_le_mul hb (hσ i).2 (hσ i).1 (by linarith : (0:ℝ)≤1+γ/2)
      have hu' : u*σ i<1 := hh.trans_lt (by nlinarith [sq_nonneg γ])
      have hn := mul_nonneg hu (hσ i).1
      rw [←mul_pow]; nlinarith [mul_pos (sub_pos.mpr hu') (by linarith : 0<1+u*σ i)]
    have hbase (i) : (σ i)^2<1 := by simpa using hcov 1 zero_le_one (by linarith) i
    have hst := hcov (s t) hsp.le (by linarith)
    have hb₁ := raiz_real ((D-U K)ᵀ*(D-U K)) σ hdet 1 (by simpa using hbase)
    have hb₂ := raiz_real ((D-U K)ᵀ*(D-U K)) σ hdet (s t) hst
    have hm : 0≤H t := by
      dsimp only [H,prefactorVentana]
      rw [show (1:ℂ)=((1:ℝ):ℂ) by simp,hb₁.2,hb₂.2,←Complex.ofReal_div,Complex.ofReal_re]
      positivity
    have ht0 := ht.1
    dsimp only [F,densidadGamma]
    positivity
  have eqfun : (fun t => H t*Real.exp (e t+R t)*densidadGamma K t) = (fun t => F t*Real.exp (R t)) := by
    ext t
    dsimp only [F]
    rw [Real.exp_add]; ring
  change 0 < ∫ t in Z, H t*Real.exp (e t+R t)*densidadGamma K t at hy
  change |calE D-Real.log (∫ t in Z, H t*Real.exp (e t+R t)*densidadGamma K t)| ≤ A/(K:ℝ)^3 at hlog
  rw [eqfun] at hy hlog
  have hh := log_integral_sin_resto Z hz F R hmf hpos (fun t ht => hr (s t) ht.2) hy
  refine ⟨σ,hσ,hdet,hh.1,?_⟩
  apply (abs_sub_le _ (Real.log (∫ t in Z, F t*Real.exp (R t))) (Real.log (∫ t in Z, F t))).trans
  exact (add_le_add hlog hh.2).trans_eq (by ring)

end Erdos725.Articulo2
