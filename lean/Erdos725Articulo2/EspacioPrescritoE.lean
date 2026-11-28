import Erdos725Articulo2.Acoplamiento

open Finset

namespace Erdos725.Articulo2

/-- Media uniforme en un tipo finito. -/
noncomputable def promedioFinE {A : Type*} [Fintype A] (f : A→ℝ) := (∑ x, f x)/(Fintype.card A:ℝ)

theorem promedio_equivE {A B : Type*} [Fintype A] [Fintype B] (e : A≃B) (f : A→ℝ) :
    promedioFinE f=promedioFinE (fun x => f (e.symm x)) := by
  unfold promedioFinE
  rw [Fintype.card_congr e]
  congr 1
  exact e.symm.sum_comp f |>.symm

theorem promedio_prodE {A B : Type*} [Fintype A] [Fintype B] (f : A×B→ℝ) :
    promedioFinE f = promedioFinE (fun x => promedioFinE (fun y => f (x,y))) := by
  simp only [promedioFinE,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←sum_div,div_div]
  rw [mul_comm (Fintype.card A:ℝ)]

theorem promedio_constE {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) : promedioFinE (fun _ : A => c)=c := by
  have h : (Fintype.card A:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [promedioFinE,nsmul_eq_mul,h]

theorem promedio_monoE {A : Type*} [Fintype A] {f g : A→ℝ} (h : ∀ x, f x ≤ g x) :
    promedioFinE f ≤ promedioFinE g := div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem promedio_sumaE {A : Type*} [Fintype A] (f g : A→ℝ) : promedioFinE (fun x => f x+g x)=promedioFinE f+promedioFinE g := by
  simp [promedioFinE,sum_add_distrib,add_div]

theorem promedio_restaE {A : Type*} [Fintype A] (f g : A→ℝ) : promedioFinE (fun x => f x-g x)=promedioFinE f-promedioFinE g := by
  simp [promedioFinE,sum_sub_distrib,sub_div]

theorem promedio_sumatorioE {A I : Type*} [Fintype A] [Fintype I] (f : I→A→ℝ) :
    promedioFinE (fun x => ∑ i, f i x)=∑ i, promedioFinE (f i) := by
  unfold promedioFinE; rw [sum_comm,sum_div]

theorem promedio_absE {A : Type*} [Fintype A] (f : A→ℝ) : |promedioFinE f| ≤ promedioFinE (fun x => |f x|) := by
  rw [promedioFinE,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card A))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)

variable {n : ℕ}

abbrev PermMarcadaE (S : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)) := ↥(permutacionesPrescritas S ρ)
abbrev OrigenLibreE (S : Finset (Fin n)) := ↥Sᶜ

instance (S : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)) : Nonempty (PermMarcadaE S ρ) :=
  ⟨⟨ρ,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩⟩

/-- La permutación condicionada y el origen que se intercambió son coordenadas independientes. -/
def separarPasoE (S : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)) {u : Fin n} (hu : u∉S) :
    PermMarcadaE S ρ ≃ PermMarcadaE (insert u S) ρ × OrigenLibreE S where
  toFun π := (⟨imponerImagen u (ρ u) π.val,imponerImagen_mem_prescritas hu π.property⟩,
    ⟨π.val.symm (ρ u),mem_compl.mpr (by
      intro h
      have hρ : ρ u=ρ (π.val.symm (ρ u)) := (π.val.apply_symm_apply _).symm.trans ((mem_filter.mp π.property).2 _ h)
      exact hu (ρ.injective hρ ▸ h))⟩)
  invFun x := ⟨(Equiv.swap u x.2.val).trans x.1.val,mem_filter.mpr ⟨mem_univ _,fun i hi => by
    simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi hu)
      (ne_of_mem_of_not_mem hi (mem_compl.mp x.2.property))] using (mem_filter.mp x.1.property).2 i (mem_insert_of_mem hi)⟩⟩
  left_inv π := by apply Subtype.ext; ext i; simp [imponerImagen]
  right_inv x := by
    have he : x.1.val u=ρ u := (mem_filter.mp x.1.property).2 _ (mem_insert_self ..)
    apply Prod.ext
    · apply Subtype.ext; ext i; simp [imponerImagen,←he]
    · apply Subtype.ext; simp [←he]

theorem inversa_separarPasoE (S : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)) {u : Fin n} (hu : u∉S)
    (π : PermMarcadaE (insert u S) ρ) (z : OrigenLibreE S) :
    ((separarPasoE S ρ hu).symm (π,z)).val = (Equiv.swap u z.val).trans π.val := rfl

theorem card_origen_libreE (S : Finset (Fin n)) :
    Fintype.card (OrigenLibreE S)=n-S.card := by simp [OrigenLibreE]

theorem promedio_origen_imagenE (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (y : Fin n) :
    promedioFinE (fun z : OrigenLibreE S => if π z.val=y then (1:ℝ) else 0) ≤ 1/((n-S.card:ℕ):ℝ) := by
  rw [promedioFinE,card_origen_libreE]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  classical
  by_cases h : π.symm y∈Sᶜ
  · let z₀ : OrigenLibreE S := ⟨π.symm y,h⟩
    have he (z : OrigenLibreE S) : π z.val=y ↔ z=z₀ := by
      change π z.val=y ↔ z=⟨π.symm y,h⟩
      constructor
      · exact fun he => Subtype.ext (π.eq_symm_apply.mpr he)
      · intro he; rw [he]; exact π.apply_symm_apply y
    simp [he]
  · have he (z : OrigenLibreE S) : π z.val≠y := fun eq => h (π.eq_symm_apply.mpr eq ▸ z.property)
    simp [he]

/-- Una celda libre, incluso tras todas las prescripciones anteriores, tiene probabilidad
a lo sumo 1/(n-|S|), que en el paso k vale 1/(n-k+1). -/
theorem probabilidad_imagen_marcadaE (S : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)) {u : Fin n} (hu : u∉S) (y : Fin n) :
    promedioFinE (fun π : PermMarcadaE S ρ => if π.val u=y then (1:ℝ) else 0) ≤ 1/((n-S.card:ℕ):ℝ) := by
  rw [promedio_equivE (separarPasoE S ρ hu),promedio_prodE]
  have hp (π : PermMarcadaE (insert u S) ρ) :
      promedioFinE (fun z : OrigenLibreE S => if ((separarPasoE S ρ hu).symm (π,z)).val u=y then (1:ℝ) else 0) ≤ 1/((n-S.card:ℕ):ℝ) := by
    simp only [inversa_separarPasoE,Equiv.trans_apply,Equiv.swap_apply_left]
    exact promedio_origen_imagenE S π.val y
  exact (promedio_monoE hp).trans_eq (promedio_constE _)

end Erdos725.Articulo2
