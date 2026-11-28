import Erdos725Articulo1.F3Clase
import Erdos725Articulo1.DiscoFisico

open Finset Matrix PowerSeries Erdos725.Articulo1 Erdos725.Articulo1.Diagramas
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

/-- Clase exacta sobre soportes de líneas distintas. Cada bloque de la composición
da la valencia menos dos de su vértice. -/
noncomputable def claseWickFisica {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → ι → ℝ) (j : ℕ) : ℝ :=
  ∑ c : Composition (2*j), ∑ s ∈ (univ : Finset ι).powersetCard c.length,
    pesoGrados (gradosTipo c s) * wick V (c.length+j) (patasGrados (gradosTipo c s))

theorem evalua_clase_fisica {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ι → ι → PowerSeries ℝ} {V : ι → ι → ℝ}
    (h : ∀ a b, Evalua (G a b) (V a b)) (j : ℕ) :
    Evalua (claseExceso G j) (claseWickFisica V j) := by
  apply evalua_suma
  intro c _
  apply evalua_suma
  intro s _
  exact (evalua_constante _).producto (evalua_wick G V h _ _)

/-- Segundo término del logaritmo escrito con la clase física completa:
se retira la coincidencia diagonal de exceso uno y el producto de dos
contribuciones de primer orden. -/
noncomputable def segundoWickFisico {K : ℕ} (D : Matrix (Fin K) (Fin K) ℝ) (s : ℝ) : ℝ :=
  let V := covFisica D s
  claseWickFisica V 2 - cubicaDiagonal V - (baseExceso V)^2/2

/-- Sustituye la truncación de F3 por su suma física, conservando el resto cúbico. -/
theorem exceso_dos_fisico {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ K0 : ℕ, ∀ K : ℕ, K0≤K → ∀ D : Matrix (Fin K) (Fin K) ℝ,
      D ∈ doublyStochastic ℝ (Fin K) → (∀ i j, D i j ≤ M/K) → ‖D-U K‖≤1-γ →
      ∀ σ : Fin K→ℝ, (∀ z : ℂ, raizEspectral σ z^2 =
        (1-z^2 • ((D-U K)ᵀ*(D-U K)).map Complex.ofRealHom).det) →
      (∀ i, 0≤σ i ∧ σ i≤1-γ) →
      ∀ s : ℝ, |s-1|≤γ/4 →
        let W := (interpolantePolar (D-U K) σ s).re
        let V := covFisica D s
        |W-1-baseExceso V+cubicaDiagonal V-claseWickFisica V 2| ≤ 29*(lambdaF3 M γ)^3/(K:ℝ)^3 ∧
        |claseWickFisica V 2| ≤ 2*(lambdaF3 M γ)^2/(K:ℝ)^2 := by
  let r := 1+γ/4
  let L := lambdaF3 M γ
  let c := cotaEspectralCola M γ
  have hM0 : 0<M := by linarith
  have hL : 0<L := by dsimp [L,lambdaF3]; positivity
  have hr : 1<r := by dsimp [r]; linarith
  have hr0 : 0<r := by linarith
  have hc : 0≤c := by
    apply div_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    dsimp [Propagador.radio]
    nlinarith only [hγ,mul_nonneg (sq_nonneg γ) (show 0≤γ+7 by linarith)]
  obtain ⟨k₁,h₁⟩ := F3_clase hM hγ hg
  obtain ⟨k₂,h₂⟩ := umbral_corte_F3 (d:=0) hr hc hL (by norm_num : (0:ℝ)<1)
  obtain ⟨k₃,h₃⟩ := exists_nat_ge (4*L)
  refine ⟨max k₁ (max k₂ k₃),?_⟩
  intro K hK D hD he hgap σ hdet hσ s hs
  obtain ⟨hk,_,_,ht⟩ := h₂ K (by omega)
  have hkp : 0<(K:ℝ) := by exact_mod_cast hk
  have hLk : 4*L ≤ (K:ℝ) := h₃.trans (by exact_mod_cast (show k₃≤K by omega))
  let N := corteF3 r c K
  have hsabs := abs_le.mp hs
  have hs0 : 0<s := by linarith
  have hsr : s≤r := by dsimp [r]; linarith
  have hrad : r*|s|≤Propagador.radio γ := by
    rw [abs_of_pos hs0]
    exact (mul_le_mul_of_nonneg_left hsr hr0.le).trans_eq (by dsimp [r,Propagador.radio]; ring)
  let G := fun a b => X*nucleoEscalado (D-U K) s a b
  let V := covFisica D s
  have hev : ∀ a b, Evalua (G a b) (V a b) := evalua_propagador_escalado _ s hr.le
    (mayorada_propagador_escalado hk hD hM hγ he hg hgap hr0.le hrad)
  have hval := evalua_clase_fisica hev 2
  have hclass : Mayorada r (claseExceso G 2) ((2*(L/K))^2/2) := by
    simpa only [Nat.cast_ofNat] using mayorada_clase_escalada hk hD hM hγ he hg hgap hr0.le hrad 2 (by decide)
  have hratio : 0 ≤ L/(K:ℝ) := by positivity
  have hsmall : L/(K:ℝ) ≤ 1/4 := (div_le_iff₀ hkp).mpr (by linarith)
  have hsmall2 : (2*(L/K))^2/2 ≤ L/K/2 := by nlinarith [mul_nonneg hratio (sub_nonneg.mpr hsmall)]
  have hrest := hclass.resto hr.le N
  rw [show valorSerie (claseExceso G 2)=claseWickFisica V 2 from hval.2.tsum_eq] at hrest
  have htail : |claseWickFisica V 2 - sumaInicial (claseExceso G 2) N| ≤ (L/K)^3 := by
    apply hrest.trans
    apply (div_le_div_of_nonneg_right hsmall2 (pow_pos hr0 N).le).trans
    exact (le_add_of_nonneg_left (by positivity)).trans ht
  have hF := (h₁ K (by omega) D hD he hgap σ hdet hσ s hs).1
  rw [← base_exceso_fisico hk] at hF
  dsimp only
  refine ⟨?_,(hval.cota hclass hr.le).trans_eq (by dsimp [L]; ring)⟩
  calc
    _ ≤ |(interpolantePolar (D-U K) σ s).re-1-baseExceso V+cubicaDiagonal V-
          sumaInicial (claseExceso G 2) N| + |claseWickFisica V 2 - sumaInicial (claseExceso G 2) N| := by
      rw [abs_sub_comm (claseWickFisica V 2)]
      exact abs_sub_le _ _ _
    _ ≤ _ := (add_le_add hF htail).trans_eq (by dsimp [L]; ring)

end Erdos725.Articulo2
