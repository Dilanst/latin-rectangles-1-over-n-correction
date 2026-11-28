import Erdos725Articulo2.LogWickFisico
import Erdos725Articulo2.ColaGammaCubica
import Erdos725Articulo1.VentanaCompleta

open Finset Set Matrix MeasureTheory Erdos725.Articulo1 Erdos725.Articulo1.Diagramas
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

/-- La normalización de F1 es ≥1/2 en toda la clase a partir de un mismo umbral. -/
theorem media_fisica_inferior {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ k0 : ℕ, ∀ K : ℕ, k0≤K → ∀ D : Matrix (Fin K) (Fin K) ℝ,
      D∈doublyStochastic ℝ (Fin K) → (∀ i j, D i j≤M/K) → ‖D-U K‖≤1-γ →
      1/2 ≤ mediaGamma K (integrandoEstatico D) := by
  obtain ⟨k₁,R,_,h₁⟩ := restoW_clase hM hγ hg
  let A := presupuestoVentana M γ R
  let B := cotaMediaGamma A (γ/4)
  have ha : 0≤A := presupuesto_pos _ _ _
  have hb : 0≤B := by dsimp [B,cotaMediaGamma,cotaCoefGamma]; positivity
  obtain ⟨k₂,h₂⟩ := exists_nat_ge (8/γ)
  obtain ⟨k₃,h₃⟩ := exists_nat_ge (2*(2*A+B))
  refine ⟨max 8 (max k₁ (max k₂ k₃)),?_⟩
  intro K hK D hD he hgap
  have hk : 0<K := by omega
  have hn : 1≤(K:ℝ) := by exact_mod_cast (show 1≤K by omega)
  have hn0 : (0:ℝ)<K := by linarith
  have h8 : 8≤(K:ℝ)*γ := (div_le_iff₀ hγ).mp (h₂.trans (show (k₂:ℝ)≤K by exact_mod_cast (show k₂≤K by omega)))
  obtain ⟨σ,X,Y,hXY,hX,hY,hσ,htr⟩ := factorizacion_espectral_polar (D-U K)
  have hdet := raizEspectral_cuadrado (D-U K) X Y σ hXY hX hY
  have hs i := And.intro (hσ i).1 ((hσ i).2.trans hgap)
  obtain ⟨V⟩ := forma_ventana_completa D hD hM hγ hg h8 he hgap σ hs
    (htr.le.trans (margenes_centrados_traza hk D hD he).2.2) hdet
    (h₁ K (by omega) D hD he hgap σ hdet hs)
  have haF : |fe D|≤2*A := by
    rw [V.termino]
    exact (abs_add_le ..).trans ((add_le_add V.coeficientes.1 V.coeficientes.2.2.1).trans_eq (by ring))
  have hf := media_estatica_de_ventana D (by omega) ha (by positivity) V
  have hh := abs_sub_le (mediaGamma K (integrandoEstatico D)) (1+fe D/K) 1
  rw [add_sub_cancel_left,abs_div,abs_of_pos hn0] at hh
  have hN2 : (K:ℝ)≤(K:ℝ)^2 := by nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn)]
  have hb' := div_le_div_of_nonneg_left hb hn0 hN2
  have hclose : |mediaGamma K (integrandoEstatico D)-1|≤(2*A+B)/K :=
    hh.trans ((add_le_add (hf.trans hb') (div_le_div_of_nonneg_right haF hn0.le)).trans_eq (by ring))
  have hh' : (2*A+B)/K ≤ 1/2 := (div_le_iff₀ hn0).mpr
    (by have H := h₃.trans (show (k₃:ℝ)≤K by exact_mod_cast (show k₃≤K by omega)); linarith)
  linarith [(abs_le.mp (hclose.trans hh')).1]

/-- Sustitución de la media total por la ventana, ya tomada la escala logarítmica. -/
private theorem log_corte {x y e : ℝ} (hx : 1/2≤x) (he : |x-y|≤e) (hes : e≤1/4) :
    0<y ∧ |Real.log x-Real.log y| ≤ 4*e := by
  have hh := abs_le.mp he
  have hy : 1/4≤y := by linarith
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := by linarith
  have ha : Real.log x-Real.log y ≤ 4*e := by
    rw [← Real.log_div hx0.ne' hy0.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hx0 hy0)).trans
    have he0 := (abs_nonneg _).trans he
    have hh' : x/y-1=(x-y)/y := by field_simp
    rw [hh']
    exact (div_le_iff₀ hy0).mpr (by nlinarith [mul_nonneg he0 (sub_nonneg.mpr hy)])
  have hb : Real.log y-Real.log x ≤ 4*e := by
    rw [← Real.log_div hy0.ne' hx0.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hy0 hx0)).trans
    have he0 := (abs_nonneg _).trans he
    have hh' : y/x-1=(y-x)/x := by field_simp
    rw [hh']
    exact (div_le_iff₀ hx0).mpr (by nlinarith [mul_nonneg he0 (show 0≤x-1/4 by linarith)])
  exact ⟨hy0,abs_le.mpr ⟨by linarith,ha⟩⟩

/-- Representación central de la estática con la clase Wick física de exceso dos.
El error dentro del exponente y el error exterior del logaritmo son O(K⁻³)
uniformemente en la clase y en la ventana. -/
theorem representacion_gamma_segundo {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ k0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ K : ℕ, k0≤K → ∀ D : Matrix (Fin K) (Fin K) ℝ,
      D∈doublyStochastic ℝ (Fin K) → (∀ i j, D i j≤M/K) → ‖D-U K‖≤1-γ →
      ∃ (σ : Fin K→ℝ) (r : ℝ→ℝ),
      (∀ i, 0≤σ i ∧ σ i≤1-γ) ∧
      (∀ z : ℂ, raizEspectral σ z^2=(1-z^2 • ((D-U K)ᵀ*(D-U K)).map Complex.ofRealHom).det) ∧
      (∀ s, |s-1|≤γ/4 → |r s|≤C/(K:ℝ)^3) ∧
      let Y := ∫ t in {t : ℝ | 0<t ∧ |(K:ℝ)/t-1|≤γ/4},
        (prefactorVentana σ (((K:ℝ)/t:ℝ):ℂ)).re *
        Real.exp ((coefFisico D (((K:ℝ)/t:ℝ):ℂ)).re/K+segundoWickFisico D ((K:ℝ)/t)+r ((K:ℝ)/t)) * densidadGamma K t
      0<Y ∧ |calE D-Real.log Y|≤C/(K:ℝ)^3 := by
  obtain ⟨k₁,B,hB,h₁⟩ := log_wick_exceso_dos hM hγ hg
  obtain ⟨k₂,A,hA,h₂⟩ := cola_gamma_cubica (M:=M) hγ hg
  obtain ⟨k₃,h₃⟩ := media_fisica_inferior hM hγ hg
  obtain ⟨k₄,h₄⟩ := exists_nat_ge (4*A)
  refine ⟨max 1 (max k₁ (max k₂ (max k₃ k₄))),max B (4*A),hB.trans (le_max_left _ _),?_⟩
  intro K hK D hD he hgap
  have hk : 0<K := by omega
  have hN : 1≤(K:ℝ) := by exact_mod_cast (show 1≤K by omega)
  have hN0 : 0<(K:ℝ) := by linarith
  obtain ⟨σ,X,Y,hXY,hX,hY,hσ,_⟩ := factorizacion_espectral_polar (D-U K)
  have hdet := raizEspectral_cuadrado (D-U K) X Y σ hXY hX hY
  have hsig i := And.intro (hσ i).1 ((hσ i).2.trans hgap)
  have hW := h₁ K (by omega) D hD he hgap σ hdet hsig
  let W (s : ℝ) := (interpolantePolar (D-U K) σ s).re
  let p (s : ℝ) := (coefFisico D s).re/K
  let r (s : ℝ) := Real.log (W s)-p s-segundoWickFisico D s
  refine ⟨σ,r,hsig,hdet,fun s hs => (hW s hs).2.2.trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),?_⟩
  let Z := {t : ℝ | 0<t ∧ |(K:ℝ)/t-1|≤γ/4}
  have hz : MeasurableSet Z := measurableSet_Ioi.inter (measurableSet_le
    (show Measurable (fun t : ℝ => |(K:ℝ)/t-1|) by fun_prop) measurable_const)
  have hspec (s : ℝ) (hs : |s-1|≤γ/4) (i) : s^2*(σ i)^2<1 := by
    have hab := abs_le.mp hs
    have hspos : 0<s := by linarith
    have hmul := mul_le_mul (show s≤1+γ/2 by linarith) (hsig i).2 (hsig i).1 (by linarith : (0:ℝ)≤1+γ/2)
    have hu : s*σ i<1 := hmul.trans_lt (by nlinarith [sq_nonneg γ])
    have hnon := mul_nonneg hspos.le (hsig i).1
    rw [←mul_pow]
    nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0<1+s*σ i)]
  have hsub (s : ℝ) (hs : |s-1|≤γ/4) :
      (prefactorVentana σ s).re*Real.exp (p s+segundoWickFisico D s+r s) =
        Real.sqrt (detNormal D)*polinomioMenores (D-U K) s := by
    have hr : p s+segundoWickFisico D s+r s = Real.log (W s) := by dsimp [r]; ring
    rw [hr,Real.exp_log (hW s hs).1]
    exact (producto_ventana_fisico D σ hdet s
      (fun i => by simpa using hspec 1 (by simp only [sub_self,abs_zero]; positivity) i) (hspec s hs)).symm
  have htotal := h₃ K (by omega) D hD he hgap
  have hcut := h₂ K (by omega) D hD he hgap
  have hn3 : (K:ℝ)≤(K:ℝ)^3 := by simpa using (pow_le_pow_right₀ hN (show 1≤3 by decide))
  have he4 : A/(K:ℝ)^3≤1/4 := (div_le_iff₀ (pow_pos hN0 3)).mpr
    (by have hh := h₄.trans ((show (k₄:ℝ)≤K by exact_mod_cast (show k₄≤K by omega)).trans hn3); linarith)
  have hl := log_corte htotal hcut he4
  have hmean : 0 < mediaGamma K (integrandoEstatico D) := by linarith
  have hd := (det_normal_en_unidad D (hgap.trans_lt (by linarith))).1
  have hlog : calE D = Real.log (mediaGamma K (integrandoEstatico D)) := by
    rw [media_estatica_F1 D hk] at hmean ⊢
    have hp := pos_of_mul_pos_right hmean (Real.sqrt_nonneg _)
    rw [Real.log_mul (Real.sqrt_pos.mpr hd).ne' hp.ne',Real.log_sqrt hd.le]
    change _+Real.log (detNormal D)/2=_
    ring
  let F (t : ℝ) := (prefactorVentana σ (((K:ℝ)/t:ℝ):ℂ)).re*
    Real.exp (p ((K:ℝ)/t)+segundoWickFisico D ((K:ℝ)/t)+r ((K:ℝ)/t))*densidadGamma K t
  have hF : (∫ t in Z, F t) = ∫ t in Z, integrandoEstatico D t*densidadGamma K t := by
    apply setIntegral_congr_fun hz
    intro t ht
    dsimp only [F,integrandoEstatico]
    rw [hsub _ ht.2]
  change 0<(∫ t in Z, F t) ∧ |calE D-Real.log (∫ t in Z, F t)|≤_
  rw [hF,hlog]
  exact ⟨hl.1,hl.2.trans ((by ring : 4*(A/(K:ℝ)^3)=4*A/(K:ℝ)^3).le.trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))⟩

end Erdos725.Articulo2
