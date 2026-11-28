import Erdos725Articulo2.PatronesPrincipales

namespace Erdos725.Articulo2

theorem valor_tres_lazos_en_uno (g : ℝ) :
    polTresLazos g 1=3*g/2+13*g^2/2+3*g^3 := by
  unfold polTresLazos
  ring

/-- Cota uniforme para reemplazar el valor de s por 1 dentro de la integral gamma. -/
theorem lipschitz_tres_lazos_en_uno (G S : ℝ) :
    ∃ A : ℝ, 0≤A ∧ ∀ g s : ℝ, |g|≤G → |s|≤S →
      |polTresLazos g s-(3*g/2+13*g^2/2+3*g^3)|≤A*|s-1| := by
  let H (p : ℝ×ℝ) := (3/2)*(p.1-p.1^2+p.1^3)*(p.2^3+p.2^2+p.2+1)+
    8*p.1^2*(1-p.1)*(p.2^4+p.2^3+p.2^2+p.2+1)+
    (19/2)*p.1^3*(p.2^5+p.2^4+p.2^3+p.2^2+p.2+1)
  have hc : Continuous (fun p => |H p|) := by dsimp only [H]; fun_prop
  obtain ⟨A,hA⟩ := ((isCompact_Icc (a := -G) (b := G)).prod
    (isCompact_Icc (a := -S) (b := S))).bddAbove_image hc.continuousOn
  refine ⟨max 0 A,le_max_left ..,?_⟩
  intro g s hg hs
  have hh : |H (g,s)| ≤ max 0 A :=
    (hA ⟨(g,s),⟨abs_le.mp hg,abs_le.mp hs⟩,rfl⟩).trans (le_max_right ..)
  have he : polTresLazos g s-(3*g/2+13*g^2/2+3*g^3)=H (g,s)*(s-1) := by
    dsimp only [polTresLazos,H]
    ring
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

end Erdos725.Articulo2

