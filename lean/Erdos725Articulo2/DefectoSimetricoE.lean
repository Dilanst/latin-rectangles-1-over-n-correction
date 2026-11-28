import Erdos725Articulo2.ChoqueDePuntosE

open Finset

namespace Erdos725.Articulo2

variable {m n : ℕ}

noncomputable def indicadoraE (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem indicadoraE_verdadera {p : Prop} (h : p) : indicadoraE p=1 := by simp [indicadoraE,h]
theorem indicadoraE_falsa {p : Prop} (h : ¬p) : indicadoraE p=0 := by simp [indicadoraE,h]
theorem indicadoraE_no_negativa (p : Prop) : 0 ≤ indicadoraE p := by classical unfold indicadoraE; split <;> norm_num

def inversa_marcadaE (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) :
    PermMarcadaE S ρ ≃ PermMarcadaE (S.image ρ) ρ.symm where
  toFun π := ⟨π.val.symm,mem_filter.mpr ⟨mem_univ _,fun y hy => by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [←(mem_filter.mp π.property).2 x hx,π.val.symm_apply_apply,(mem_filter.mp π.property).2 x hx,ρ.symm_apply_apply]⟩⟩
  invFun τ := ⟨τ.val.symm,mem_filter.mpr ⟨mem_univ _,fun x hx => by
    have h := (mem_filter.mp τ.property).2 (ρ x) (mem_image_of_mem _ hx)
    rw [ρ.symm_apply_apply] at h
    exact τ.val.symm_apply_eq.mpr h.symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem marcas_inversas_simplesE (g : Fin m→Fin n) (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m))
    (h : marcasSimplesE g S ρ) : marcasSimplesE g (S.image ρ) ρ.symm := by
  intro x hx y hy hxy hgrupo he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  simp only [ρ.symm_apply_apply] at he
  exact h u hu v hv (fun hh => hxy (congrArg ρ hh)) he hgrupo

theorem choque_inversoE (g : Fin m→Fin n) (π : Equiv.Perm (Fin m)) (v : Fin m) :
    banderaChoqueE g π (π.symm v) ↔ banderaChoqueE g π.symm v := by
  constructor
  · rintro ⟨y,hy,hg,hg'⟩
    refine ⟨π y,fun h => hy (π.eq_symm_apply.mpr h.symm).symm,?_,?_⟩
    · simpa only [π.apply_symm_apply] using hg'
    · simpa only [π.symm_apply_apply] using hg
  · rintro ⟨y,hy,hg,hg'⟩
    exact ⟨π.symm y,π.symm.injective.ne hy,hg',by simpa only [π.apply_symm_apply] using hg⟩

private theorem simple_fuera {g : Fin m→Fin n} {π τ : Equiv.Perm (Fin m)} {u z : Fin m}
    (hπ : simpleParticionE g π) (hu : ¬banderaChoqueE g τ u) (hz : ¬banderaChoqueE g τ z)
    (h : ∀ i, i≠u → i≠z → τ i=π i) : simpleParticionE g τ := by
  intro i j hij hg hc
  by_cases h₁ : i=u
  · subst i; exact hu ⟨j,hij,hg,hc⟩
  by_cases h₂ : i=z
  · subst i; exact hz ⟨j,hij,hg,hc⟩
  by_cases h₃ : j=u
  · subst j; exact hu ⟨i,hij.symm,hg.symm,hc.symm⟩
  by_cases h₄ : j=z
  · subst j; exact hz ⟨i,hij.symm,hg.symm,hc.symm⟩
  rw [h i h₁ h₂,h j h₃ h₄] at hc
  exact hπ i j hij hg hc

theorem cambio_simple_por_defectosE (g : Fin m→Fin n) (π : Equiv.Perm (Fin m)) (u z : Fin m) :
    let τ := (Equiv.swap u z).trans π
    |indicadoraE (simpleParticionE g τ)-indicadoraE (simpleParticionE g π)| ≤
      indicadoraE (banderaChoqueE g τ u)+indicadoraE (banderaChoqueE g τ z)+
      indicadoraE (banderaChoqueE g π u)+indicadoraE (banderaChoqueE g π z) := by
  intro τ
  have he (i : Fin m) (hi : i≠u) (hz : i≠z) : τ i=π i := by simp [τ,Equiv.swap_apply_of_ne_of_ne hi hz]
  classical
  by_cases h₁ : simpleParticionE g π <;> by_cases h₂ : simpleParticionE g τ
  · simp only [indicadoraE_verdadera h₁,indicadoraE_verdadera h₂,sub_self,abs_zero]
    exact add_nonneg (add_nonneg (add_nonneg (indicadoraE_no_negativa _) (indicadoraE_no_negativa _)) (indicadoraE_no_negativa _)) (indicadoraE_no_negativa _)
  · have h₃ : banderaChoqueE g τ u ∨ banderaChoqueE g τ z := by
      by_contra! h; exact h₂ (simple_fuera h₁ h.1 h.2 he)
    rw [indicadoraE_falsa h₂,indicadoraE_verdadera h₁]; norm_num
    rcases h₃ with h | h <;> rw [indicadoraE_verdadera h] <;> linarith only [indicadoraE_no_negativa (banderaChoqueE g τ u),indicadoraE_no_negativa (banderaChoqueE g τ z),indicadoraE_no_negativa (banderaChoqueE g π u),indicadoraE_no_negativa (banderaChoqueE g π z)]
  · have h₃ : banderaChoqueE g π u ∨ banderaChoqueE g π z := by
      by_contra! h; exact h₁ (simple_fuera h₂ h.1 h.2 (fun i hi hz => (he i hi hz).symm))
    rw [indicadoraE_verdadera h₂,indicadoraE_falsa h₁]; norm_num
    rcases h₃ with h | h <;> rw [indicadoraE_verdadera h] <;> linarith only [indicadoraE_no_negativa (banderaChoqueE g τ u),indicadoraE_no_negativa (banderaChoqueE g τ z),indicadoraE_no_negativa (banderaChoqueE g π u),indicadoraE_no_negativa (banderaChoqueE g π z)]
  · simp only [indicadoraE_falsa h₁,indicadoraE_falsa h₂,sub_self,abs_zero]
    exact add_nonneg (add_nonneg (add_nonneg (indicadoraE_no_negativa _) (indicadoraE_no_negativa _)) (indicadoraE_no_negativa _)) (indicadoraE_no_negativa _)

end Erdos725.Articulo2
