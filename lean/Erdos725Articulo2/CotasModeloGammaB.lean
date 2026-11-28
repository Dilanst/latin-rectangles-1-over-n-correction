import Erdos725Articulo2.EntradaTresLazosB
import Erdos725Articulo2.LipschitzTresLazos

open Set Erdos725.Articulo1

namespace Erdos725.Articulo2

theorem variacion_pol_tres_lazos_B : VariacionTresLazosB polTresLazos := by
  intro M _
  obtain ⟨A,hA,h⟩ := lipschitz_tres_lazos_en_uno M 2
  refine ⟨A,hA,?_⟩
  intro g hg hM s hs
  exact h g s (by rwa [abs_of_nonneg hg]) (abs_le.mpr (by have hh := abs_le.mp hs; have hv := ventana_modelo_B.2; constructor <;> linarith))

/-- El exponente polinómico está acotado por una única constante en toda la ventana física. -/
theorem cota_modelo_gamma_B (M : ℝ) : ∃ A : ℝ, 0≤A ∧ ∀ n : ℕ, 1≤n → ∀ g e s : ℝ,
    |g|≤M → |e|≤M → |s-1|≤ventanaResidualDos → |modeloGammaB n g e s|≤A := by
  let F (p : ℝ×ℝ×ℝ×ℝ) := let g := p.1; let e := p.2.1; let s := p.2.2.1; let q := p.2.2.2
    (s^2-1)/2*g+(s^4-1)/4*e+((-(3/2)*s^4*g^2+(2/3)*s^3*g*(g-1))*q-
      2*g^3*s^6/3*q^2+e*q*(-3*g*s^6+2*(g-1)*s^5))+(3*g/2+13*g^2/2+3*g^3)*q^2
  have hF : Continuous (fun p => |F p|) := by dsimp [F]; fun_prop
  obtain ⟨A,hA⟩ := ((isCompact_Icc (a:= -M) (b:=M)).prod ((isCompact_Icc (a:= -M) (b:=M)).prod
    ((isCompact_Icc (a:=(-2:ℝ)) (b:=2)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))))).bddAbove_image hF.continuousOn
  refine ⟨max 0 A,le_max_left ..,?_⟩
  intro n hn g e s hg he hs
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hq : (n:ℝ)⁻¹∈Icc (0:ℝ) 1 := ⟨by positivity,inv_le_one_of_one_le₀ hn1⟩
  have hs2 : s∈Icc (-2:ℝ) 2 := by have hh := abs_le.mp hs; have hv := ventana_modelo_B.2; constructor <;> linarith
  have hval : modeloGammaB n g e s=F (g,e,s,(n:ℝ)⁻¹) := by dsimp only [modeloGammaB,polDosLazos,F]; ring
  rw [hval]
  exact (hA ⟨(g,e,s,(n:ℝ)⁻¹),⟨abs_le.mp hg,abs_le.mp he,hs2,hq⟩,rfl⟩).trans (le_max_right ..)

end Erdos725.Articulo2

