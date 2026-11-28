import Erdos725Articulo2.DefectoSimetricoE

open Finset

namespace Erdos725.Articulo2

variable {m n : ℕ}

/-- Un intercambio de puntos altera la probabilidad de simplicidad en O(a²/(m-4)).
Los defectos en el origen inverso se integran bajo la ley de la permutación inversa. -/
theorem paso_simple_configE (g : Fin m→Fin n) {A : ℕ} (hg : ∀ v, (univ.filter fun x => g x=v).card ≤ A)
    (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) {u : Fin m} (hu : u∉S) (hm : 4 < m)
    (hc : (insert u S).card ≤ 4) (hcomp : marcasSimplesE g (insert u S) ρ) :
    |mediaSimpleMarcadaE g S ρ-mediaSimpleMarcadaE g (insert u S) ρ| ≤
      4*((A:ℝ)*(((A:ℝ)+1)/((m-4:ℕ):ℝ))) := by
  classical
  let T := PermMarcadaE (insert u S) ρ
  let Z := OrigenLibreE S
  haveI : Nonempty Z := ⟨⟨u,mem_compl.mpr hu⟩⟩
  let e := separarPasoE S ρ hu
  let D := (A:ℝ)*(((A:ℝ)+1)/((m-4:ℕ):ℝ))
  let I (π : Equiv.Perm (Fin m)) := indicadoraE (simpleParticionE g π)
  let f (p : T×Z) := I (e.symm p).val
  let h (p : T×Z) := I p.1.val
  let bad (π : Equiv.Perm (Fin m)) (x : Fin m) := indicadoraE (banderaChoqueE g π x)
  have hS := (card_le_card (subset_insert u S)).trans hc
  have hs : marcasSimplesE g S ρ := fun x hx y hy hxy hxy' => hcomp x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy hxy'
  have hley (s : Finset (Fin m)) : mediaSimpleMarcadaE g s ρ=promedioFinE (fun π : PermMarcadaE s ρ => I π.val) := by
    unfold mediaSimpleMarcadaE; congr 1
  have hf := (hley S).trans (promedio_equivE e _)
  have hh : promedioFinE h=mediaSimpleMarcadaE g (insert u S) ρ := by rw [promedio_prodE]; simp only [h,promedio_constE]; exact (hley _).symm
  have hfixed (S₀ : Finset (Fin m)) (ρ₀ : Equiv.Perm (Fin m)) (x : Fin m) (hsize : S₀.card ≤ 4)
      (hc₀ : marcasSimplesE g S₀ ρ₀) : promedioFinE (fun p : PermMarcadaE S₀ ρ₀ => bad p.val x) ≤ D := by
    have hdef := defecto_punto_fijoE g hg S₀ ρ₀ hc₀ x
    change promedioFinE (fun p : PermMarcadaE S₀ ρ₀ => bad p.val x) ≤ _ at hdef
    apply hdef.trans
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < m-4 by omega))
      (by exact_mod_cast (show m-4 ≤ m-S₀.card by omega))) (Nat.cast_nonneg _)
  let δ₁ (p : T×Z) := bad (e.symm p).val u
  let δ₂ (p : T×Z) := bad (e.symm p).val p.2.val
  let δ₃ (p : T×Z) := bad p.1.val u
  let δ₄ (p : T×Z) := bad p.1.val p.2.val
  have h1 : promedioFinE δ₁ ≤ D := by
    rw [←promedio_equivE e (fun p => bad p.val u)]
    exact hfixed S ρ u hS hs
  have h2 : promedioFinE δ₂ ≤ D := by
    have heq (p : T×Z) : p.2.val=(e.symm p).val.symm (ρ u) := by
      have hh' : (p.1.val) u=ρ u := (mem_filter.mp p.1.property).2 u (mem_insert_self ..)
      change p.2.val=((Equiv.swap u p.2.val).trans p.1.val).symm (ρ u)
      simp [←hh']
    have hfun : δ₂=fun p : T×Z => bad (e.symm p).val.symm (ρ u) := by
      funext p; dsimp only [δ₂,bad]; rw [heq,choque_inversoE]
    rw [hfun,←promedio_equivE e (fun p => bad p.val.symm (ρ u)),promedio_equivE (inversa_marcadaE S ρ)]
    change promedioFinE (fun p : PermMarcadaE (S.image ρ) ρ.symm => bad p.val (ρ u)) ≤ _
    apply hfixed _ _ _ _ (marcas_inversas_simplesE g S ρ hs)
    exact card_image_le.trans hS
  have h3 : promedioFinE δ₃ ≤ D := by
    rw [promedio_prodE]; simp only [δ₃,promedio_constE]
    exact hfixed (insert u S) ρ u hc hcomp
  have h4 : promedioFinE δ₄ ≤ D := by
    rw [promedio_equivE (Equiv.prodComm T Z),promedio_prodE]
    exact (promedio_monoE (fun z : Z => hfixed (insert u S) ρ z.val hc hcomp)).trans_eq (promedio_constE _)
  have hpoint (p : T×Z) : |f p-h p| ≤ δ₁ p+δ₂ p+δ₃ p+δ₄ p := cambio_simple_por_defectosE g p.1.val u p.2.val
  have htot := (promedio_absE (fun p => f p-h p)).trans (promedio_monoE hpoint)
  simp only [promedio_restaE,promedio_sumaE] at htot
  change mediaSimpleMarcadaE g S ρ=promedioFinE f at hf
  rw [hf,←hh]; change _ ≤ 4*D
  linarith only [htot,h1,h2,h3,h4]

end Erdos725.Articulo2
