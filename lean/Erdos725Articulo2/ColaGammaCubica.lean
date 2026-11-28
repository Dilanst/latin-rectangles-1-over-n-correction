import Erdos725Articulo1.ContornoClase

open Finset Set Matrix MeasureTheory Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

/-- Cola exponencial con presupuesto uniforme en K⁻³. Se aplica el control
cuadrático a la mitad del exponente y después se eleva al cuadrado. -/
theorem exponencial_cubica {c a x : ℝ} (hc : 0<c) (hx : 1≤x) :
    Real.exp (-c*x+a*Real.sqrt x) ≤
    (16*Real.exp ((a/2)^2/(2*(c/2)))/(c/2)^2)^2/x^3 := by
  have hx0 : 0<x := by linarith
  have hh := cota_exponencial_cuadratica (c:=c/2) (C:=a/2) (by positivity) hx0
  have hs := pow_le_pow_left₀ (Real.exp_pos _).le hh 2
  rw [← Real.exp_nat_mul] at hs
  let p := (16*Real.exp ((a/2)^2/(2*(c/2)))/(c/2)^2)
  have hs' : Real.exp (-c*x+a*Real.sqrt x) ≤ p^2/(x^3*x) := by
    convert hs using 1
    · push_cast; congr 1; ring
    · dsimp only [p]; ring
  exact hs'.trans (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hx0 3)
    (le_mul_of_one_le_right (pow_nonneg hx0.le 3) hx))

/-- La integral exterior física de (F4), con la normalización exacta de F1. -/
theorem cola_gamma_cubica {M γ : ℝ} (hγ : 0<γ) (hg : γ≤1) :
    ∃ K0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ K : ℕ, K0≤K → ∀ D : Matrix (Fin K) (Fin K) ℝ,
      D ∈ doublyStochastic ℝ (Fin K) → (∀ i j, D i j ≤ M/K) → ‖D-U K‖≤1-γ →
      |mediaGamma K (integrandoEstatico D) -
        ∫ t in {t : ℝ | 0<t ∧ |(K:ℝ)/t-1|≤γ/4},
          integrandoEstatico D t * densidadGamma K t| ≤ C/(K:ℝ)^3 := by
  let c := γ^2/400
  let a := cotaEspectralCola M γ
  let C := (16*Real.exp ((a/2)^2/(2*(c/2)))/(c/2)^2)^2
  have hc : 0<c := by dsimp [c]; positivity
  obtain ⟨k,hk⟩ := exists_nat_ge (8/γ)
  refine ⟨max 1 k,3*C,by dsimp [C]; positivity,?_⟩
  intro K hK D hD he hgap
  let Z := {t : ℝ | 0<t ∧ |(K:ℝ)/t-1|≤γ/4}
  let F := fun t => integrandoEstatico D t * densidadGamma K t
  let S := exteriorGamma K (γ/4)
  have hz : MeasurableSet Z := measurableSet_Ioi.inter (measurableSet_le
    (show Measurable (fun t : ℝ => |(K:ℝ)/t-1|) by fun_prop) measurable_const)
  have hS := exteriorGamma_medible K (γ/4)
  have hdj : Disjoint Z S := Set.disjoint_left.mpr (fun t ht h => not_lt_of_ge ht.2 h.2)
  have hI : Z∪S=Set.Ioi 0 := by
    ext t
    change (0<t ∧ _≤_) ∨ (0<t ∧ _<_) ↔ 0<t
    constructor
    · rintro (h|h) <;> exact h.1
    · intro ht; rcases le_or_gt (|(K:ℝ)/t-1|) (γ/4) with h|h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr ⟨ht,h⟩
  have hInt : IntegrableOn F (Set.Ioi 0) := by
    dsimp [F,integrandoEstatico,polinomioMenores,densidadGamma]
    simp only [mul_sum,sum_mul]
    apply integrable_finset_sum
    intro I _
    have hl : I.card≤K := by simpa using card_le_univ I
    convert (integrable_gamma_potencia hl).const_mul (Real.sqrt (detNormal D)*sumaMenores (D-U K) I) using 1
    ext t
    ring
  have hiZ : IntegrableOn F Z := hInt.mono_set (fun _ h => h.1)
  have hiS : IntegrableOn F S := hInt.mono_set (fun _ h => h.1)
  have hun := setIntegral_union hdj hS hiZ hiS
  rw [hI] at hun
  change |(∫ t in Set.Ioi 0, F t) - (∫ t in Z, F t)|≤_
  rw [hun,add_sub_cancel_left]
  have hn : 1≤(K:ℝ) := by exact_mod_cast (show 1≤K by omega)
  have h8 : 8≤γ*K := by
    have hh := (div_le_iff₀ hγ).mp (hk.trans (show (k:ℝ)≤K by exact_mod_cast (show k≤K by omega)))
    linarith
  have hspec := F4_clase D hD hγ hg h8 he hgap
  have hsqrt : Real.sqrt (detNormal D) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (detNormal_le_uno D (hgap.trans_lt (by linarith)))
  have hden (t : ℝ) (ht : 0<t) : 0≤densidadGamma K t := by dsimp [densidadGamma]; positivity
  apply abs_integral_le_integral_abs.trans
  calc
    _ = Real.sqrt (detNormal D)* ∫ t in S, |polinomioMenores (D-U K) ((K:ℝ)/t)| * densidadGamma K t := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun hS
      intro t ht
      dsimp only [F,integrandoEstatico]
      rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (hden t ht.1),mul_assoc]
    _ ≤ ∫ t in S, |polinomioMenores (D-U K) ((K:ℝ)/t)| * densidadGamma K t := by
      apply mul_le_of_le_one_left _ hsqrt
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem hS] with t ht
      exact mul_nonneg (abs_nonneg _) (hden t ht.1)
    _ ≤ 3*Real.exp (-c*K+a*Real.sqrt K) := by
      convert hspec using 2
      dsimp only [c,a]; congr 1; ring
    _ ≤ 3*(C/(K:ℝ)^3) := mul_le_mul_of_nonneg_left (exponencial_cubica (a:=a) hc hn) (by norm_num)
    _ = _ := by ring

end Erdos725.Articulo2
