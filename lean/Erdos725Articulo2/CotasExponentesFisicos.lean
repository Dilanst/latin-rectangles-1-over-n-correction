import Erdos725Articulo2.PrefactorGramFisico

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

theorem potencias_gram_acotadas {K : ℕ} (b : Matrix (Fin K) (Fin K) ℝ) (hb : ‖b‖≤1)
    {j : ℕ} (hj : 1≤j) : 0≤((bᵀ*b)^j).trace ∧ ((bᵀ*b)^j).trace≤(bᵀ*b).trace := by
  obtain ⟨σ,X,Y,hXY,hX,hY,hh,_⟩ := factorizacion_espectral_polar b
  have hr := traza_potencias_factores b X Y σ hXY hX hY
  have ht : (bᵀ*b).trace=∑ i, σ i^2 := by simpa using hr 1
  rw [hr,ht]
  exact ⟨sum_nonneg (fun i _ => pow_nonneg (hh i).1 _),sum_le_sum (fun i _ =>
    pow_le_pow_of_le_one (hh i).1 ((hh i).2.trans hb) (by omega))⟩

/-- Cotas de ambos términos de Wick independientes de la selección espectral. -/
theorem cotas_ordenes_wick {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ k0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ K : ℕ, k0≤K → ∀ D : Matrix (Fin K) (Fin K) ℝ,
      D∈doublyStochastic ℝ (Fin K) → (∀ i j, D i j≤M/K) → ‖D-U K‖≤1-γ →
      ∀ s : ℝ, |s-1|≤γ/4 → |(coefFisico D s).re/K|≤C/K ∧ |segundoWickFisico D s|≤C/(K:ℝ)^2 := by
  obtain ⟨k,L,hL,h⟩ := log_wick_exceso_dos hM hγ hg
  refine ⟨max k 1,max L (cotaCoefFisico M γ),hL.trans (le_max_left _ _),?_⟩
  intro K hK D hD he hgap s hs
  have hk : 0<K := by omega
  have hn : (0:ℝ)<K := by exact_mod_cast hk
  obtain ⟨σ,X,Y,hXY,hX,hY,hσ,_⟩ := factorizacion_espectral_polar (D-U K)
  have hdet := raizEspectral_cuadrado (D-U K) X Y σ hXY hX hY
  have hh := (h K (by omega) D hD he hgap σ hdet (fun i => ⟨(hσ i).1,(hσ i).2.trans hgap⟩) s hs).2.1
  refine ⟨?_,hh.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  have hab := abs_le.mp hs
  have hz : ‖(s:ℂ)‖≤Propagador.radio γ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<s)]
    exact (show s≤1+γ/2 by linarith).trans (radio_ventana hγ).1
  rw [abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right (((Complex.abs_re_le_norm _).trans
    (Propagador.primer_orden_disco hk hD hM hγ he hg hgap hz)).trans (le_max_right _ _)) hn.le

/-- Parte polinómica del logaritmo del prefactor de Gram y cota de su incremento. -/
noncomputable def exponenteGramDos {K : ℕ} (B : Matrix (Fin K) (Fin K) ℝ) (s : ℝ) : ℝ :=
  (s^2-1)/2*B.trace+(s^4-1)/4*(B^2).trace

theorem cota_exponente_gram {K : ℕ} (b : Matrix (Fin K) (Fin K) ℝ) {γ s M : ℝ}
    (hγ : 0<γ) (hg : γ≤1) (hb : ‖b‖≤1-γ) (hM : (bᵀ*b).trace≤M) (hs : |s-1|≤γ/4) :
    let B := bᵀ*b
    |exponenteGramDos B s|≤6*M ∧ |Real.log (hDet B s/hDet B 1)|≤9*M := by
  let B := bᵀ*b
  have hb1 : ‖b‖≤1 := hb.trans (by linarith)
  have hr0 : 0≤B.trace := by simpa only [pow_one] using (potencias_gram_acotadas b hb1 (j:=1) le_rfl).1
  have hr2 := potencias_gram_acotadas b hb1 (j:=2) (by decide)
  have hr3 := potencias_gram_acotadas b hb1 (j:=3) (by decide)
  have hM0 := hr0.trans hM
  have hab := abs_le.mp hs
  have hs0 : 0≤s := by linarith
  have hs1 : s≤3/2 := by linarith
  have hq2 := pow_le_pow_left₀ hs0 hs1 2
  have hq4 := pow_le_pow_left₀ hs0 hs1 4
  have ha2 : |(s^2-1)/2|≤2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
  have ha4 : |(s^4-1)/4|≤4 := by rw [abs_le]; constructor <;> nlinarith [pow_nonneg hs0 4]
  have hp : |exponenteGramDos B s|≤6*M := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hr0,abs_of_nonneg hr2.1]
    exact (add_le_add (mul_le_mul ha2 hM hr0 (by norm_num)) (mul_le_mul ha4 (hr2.2.trans hM) hr2.1
      (by norm_num))).trans_eq (by ring)
  have hF := (prefactor_gram_hasta_dos b hγ hg hb hs).2
  have hh : |Real.log (hDet B s/hDet B 1)-exponenteGramDos B s| ≤ 3*M := by
    rw [exponenteGramDos,←sub_sub]
    apply hF.trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity : 0≤12/γ)) (hr3.2.trans hM) hr3.1
      (by positivity)).trans_eq
    field_simp; ring
  have h := abs_sub_le (Real.log (hDet B s/hDet B 1)) (exponenteGramDos B s) 0
  rw [sub_zero,sub_zero] at h
  exact ⟨hp,h.trans ((add_le_add hh hp).trans_eq (by ring))⟩

end Erdos725.Articulo2
