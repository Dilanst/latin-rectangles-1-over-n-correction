import Erdos725Articulo2.ExcesoRadio
import Erdos725Articulo2.LogPrefactorRadio

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas
open scoped Matrix.Norms.L2Operator
open private costoTipoRadio from Erdos725Articulo2.ExcesoRadio

namespace Erdos725.Articulo2

theorem resto_interpolante_radio {M : ℝ} (hM : 1≤M) :
    ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, N≤n → ∀ D : Matrix (Fin n) (Fin n) ℝ,
    D∈doublyStochastic ℝ (Fin n) → (∀ i j, D i j≤M/n) →
    1/(n:ℝ)≤radioLineas D → radioLineas D≤1/4 →
    ∀ σ : Fin n→ℝ, (∀i, 0≤σ i ∧ σ i≤1/4) → (∀ z : ℂ, raizEspectral σ z^2 =
      (1-z^2 • ((D-U n)ᵀ*(D-U n)).map Complex.ofRealHom).det) →
    ∀ s : ℝ, |s-1|≤3/16 → |(interpolantePolar (D-U n) σ s).re-
      (1+(coefFisico D s).re/n)| ≤ C*radioLineas D/(n:ℝ)^2 := by
  let γ := (3/4:ℝ)
  obtain ⟨N,hN⟩ := exceso_dos_fisico hM (by norm_num : 0<γ) (by norm_num : γ≤1)
  let K := ∑ c : Composition 4, costoTipoRadio M c.length
  let T := 29*(lambdaF3 M γ)^3
  let J := 5*(4*M)^3/3
  have hM0 : 0≤M := by linarith
  have hK : 0≤K := sum_nonneg fun c _ => by unfold costoTipoRadio; positivity
  have hT : 0≤T := by dsimp [T,lambdaF3,γ]; positivity
  have hJ : 0≤J := by dsimp [J]; positivity
  refine ⟨max N 1,T+K+J,by positivity,?_⟩
  intro n hsize D hD he hlo hr σ hσ hd s hs
  have hn : 0<n := by omega
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  let ρ := radioLineas D
  have hρ : 0≤ρ := (one_div_nonneg.mpr hn0.le).trans hlo
  have hρ1 : ρ≤1 := hr.trans (by norm_num)
  have hgap : ‖D-U n‖≤1-γ := (norma_radio hn D).trans (hr.trans_eq (by norm_num [γ]))
  have habs := abs_le.mp hs
  have hsabs : |s|≤3/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  let V := covFisica D s
  let W := (interpolantePolar (D-U n) σ s).re
  have hσ' i := And.intro (hσ i).1 ((hσ i).2.trans_eq (by norm_num [γ] : (1/4:ℝ)=1-γ))
  have hE := (hN n (by omega) D hD he hgap σ hd hσ' s (by dsimp only [γ]; linarith)).1
  have hdiag (i : Fin n⊕Fin n) : |V i i| ≤ (4*M*ρ)/n := by
    have hx := nucleo_radio_complejo hn hD hM he hr
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hsabs : ‖(s:ℂ)‖≤3/2) i i
    dsimp only at hx; rw [nucleo_real_a_complejo] at hx
    have hm : |V i i| ≤ mayoranteRadio D i i := by
      simpa only [Matrix.map_apply,Complex.ofRealHom_eq_coe,Complex.norm_real,Real.norm_eq_abs] using hx
    exact hm.trans ((diagonal_radio hn hD hM he hr i).trans_eq (by dsimp [ρ]; ring))
  have hdc := cota_cubica_diagonal hn (by simp [two_mul] : Fintype.card (Fin n⊕Fin n)=2*n) V hdiag
  have hp : ρ^3≤ρ := by simpa using pow_le_pow_of_le_one hρ hρ1 (by decide : 1≤3)
  have hj : |cubicaDiagonal V| ≤ J*ρ/(n:ℝ)^2 := hdc.trans
    (div_le_div_of_nonneg_right (by
      dsimp only [J]; rw [mul_pow]; nlinarith only [mul_le_mul_of_nonneg_left hp (show 0≤(4*M)^3 by positivity)]) (sq_nonneg _))
  have ht : T/(n:ℝ)^3 ≤ T*ρ/(n:ℝ)^2 := by
    rw [show T/(n:ℝ)^3=T*(1/n)/(n:ℝ)^2 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hT) (sq_nonneg _)
  have hexc := exceso_fisico_radio hn hD hM he hr hsabs
  rw [← base_exceso_fisico hn]
  change |W-(1+baseExceso V)| ≤ _
  rw [show W-(1+baseExceso V)=(W-1-baseExceso V+cubicaDiagonal V-claseWickFisica V 2)+
      claseWickFisica V 2+(-cubicaDiagonal V) by ring]
  apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
  rw [abs_neg]
  exact (add_le_add (add_le_add (hE.trans ht) hexc) hj).trans_eq (by dsimp [K,ρ]; ring)

end Erdos725.Articulo2
