import Erdos725Articulo2.EspacioPrescritoE
import Erdos725Articulo2.ConfiguracionPuntosE

open Finset

namespace Erdos725.Articulo2

variable {m n : ℕ}

def marcasSimplesE (g : Fin m→Fin n) (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) : Prop :=
  ∀ x∈S, ∀ y∈S, x≠y → g x=g y → g (ρ x)≠g (ρ y)

def simpleParticionE (g : Fin m→Fin n) (π : Equiv.Perm (Fin m)) : Prop :=
  ∀ x y, x≠y → g x=g y → g (π x)≠g (π y)

def banderaChoqueE (g : Fin m→Fin n) (π : Equiv.Perm (Fin m)) (x : Fin m) : Prop :=
  ∃ y, x≠y ∧ g x=g y ∧ g (π x)=g (π y)

noncomputable def mediaSimpleMarcadaE (g : Fin m→Fin n) (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) : ℝ := by
  classical
  exact promedioFinE (fun p : PermMarcadaE S ρ => if simpleParticionE g p.val then 1 else 0)

theorem promedio_clase_libreE (g : Fin m→Fin n) (S : Finset (Fin m)) (π : Equiv.Perm (Fin m)) (v : Fin n) :
    promedioFinE (fun z : OrigenLibreE S => if g (π z.val)=v then (1:ℝ) else 0) ≤
      (((univ.filter fun x => g x=v).card:ℕ):ℝ)/((m-S.card:ℕ):ℝ) := by
  simp only [promedioFinE,sum_boole,card_origen_libreE]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show (univ.filter (fun z : OrigenLibreE S => g (π z.val)=v)).card ≤ (univ.filter fun x => g x=v).card by
    apply card_le_card_of_injOn (fun z : OrigenLibreE S => π z.val)
    · intro x hx
      change x∈univ.filter (fun z : OrigenLibreE S => g (π z.val)=v) at hx
      change π x.val∈univ.filter (fun z => g z=v)
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ he => Subtype.ext (π.injective he))

private theorem dos_puntos_libres (g : Fin m→Fin n) {A : ℕ} (hg : ∀ v, (univ.filter fun x => g x=v).card ≤ A)
    (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) {x y : Fin m} (hxy : x≠y) (hx : x∉S) :
    promedioFinE (fun π : PermMarcadaE S ρ => if g (π.val x)=g (π.val y) then (1:ℝ) else 0) ≤
      ((A:ℝ)+1)/((m-S.card:ℕ):ℝ) := by
  rw [promedio_equivE (separarPasoE S ρ hx),promedio_prodE]
  apply (promedio_monoE (g:=fun _ => ((A:ℝ)+1)/((m-S.card:ℕ):ℝ)) _).trans_eq (promedio_constE _)
  intro π
  have hp (z : OrigenLibreE S) :
      (if g (((separarPasoE S ρ hx).symm (π,z)).val x)=g (((separarPasoE S ρ hx).symm (π,z)).val y) then (1:ℝ) else 0) ≤
      (if g (π.val z.val)=g (π.val y) then 1 else 0)+(if (Equiv.refl (Fin m)) z.val=y then 1 else 0) := by
    rw [inversa_separarPasoE]
    simp only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.refl_apply]
    by_cases he : z.val=y
    · simp only [if_pos he]; split_ifs <;> norm_num
    · simp only [if_neg he,add_zero,Equiv.swap_apply_of_ne_of_ne hxy.symm (Ne.symm he),le_refl]
  have hh := promedio_monoE hp
  rw [promedio_sumaE] at hh
  have h1 := (promedio_clase_libreE g S π.val (g (π.val y))).trans
    (div_le_div_of_nonneg_right (show (((univ.filter fun t => g t=g (π.val y)).card:ℕ):ℝ) ≤ (A:ℝ) by exact_mod_cast hg (g (π.val y))) (Nat.cast_nonneg (α:=ℝ) (m-S.card)))
  exact hh.trans ((add_le_add h1 (promedio_origen_imagenE S (Equiv.refl _) y)).trans_eq (by ring))

theorem dos_puntos_marcadosE (g : Fin m→Fin n) {A : ℕ} (hg : ∀ v, (univ.filter fun x => g x=v).card ≤ A)
    (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) (hs : marcasSimplesE g S ρ) {x y : Fin m} (hxy : x≠y) (hgrupo : g x=g y) :
    promedioFinE (fun π : PermMarcadaE S ρ => if g (π.val x)=g (π.val y) then (1:ℝ) else 0) ≤ ((A:ℝ)+1)/((m-S.card:ℕ):ℝ) := by
  by_cases hx : x∈S
  · by_cases hy : y∈S
    · have he (π : PermMarcadaE S ρ) : g (π.val x)≠g (π.val y) := by
        rw [(mem_filter.mp π.property).2 x hx,(mem_filter.mp π.property).2 y hy]; exact hs x hx y hy hxy hgrupo
      simp only [he,if_false,promedio_constE]; positivity
    · simpa only [eq_comm] using dos_puntos_libres g hg S ρ hxy.symm hy
  · exact dos_puntos_libres g hg S ρ hxy hx

theorem defecto_punto_fijoE (g : Fin m→Fin n) {A : ℕ} (hg : ∀ v, (univ.filter fun x => g x=v).card ≤ A)
    (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) (hs : marcasSimplesE g S ρ) (x : Fin m) :
    (by classical exact promedioFinE (fun π : PermMarcadaE S ρ => if banderaChoqueE g π.val x then (1:ℝ) else 0)) ≤
      (A:ℝ)*(((A:ℝ)+1)/((m-S.card:ℕ):ℝ)) := by
  classical
  let I := univ.filter (fun y => g y=g x)
  let f (y : Fin m) (π : PermMarcadaE S ρ) : ℝ := if x≠y ∧ g (π.val x)=g (π.val y) then 1 else 0
  let D := ((A:ℝ)+1)/((m-S.card:ℕ):ℝ)
  have hpos (y) (π : PermMarcadaE S ρ) : 0 ≤ f y π := by dsimp only [f]; split <;> norm_num
  have hp (π : PermMarcadaE S ρ) : (if banderaChoqueE g π.val x then (1:ℝ) else 0) ≤ ∑ y∈I, f y π := by
    by_cases h : banderaChoqueE g π.val x
    · rw [if_pos h]; obtain ⟨y,hxy,hg',hy⟩ := h
      have he : f y π=1 := if_pos ⟨hxy,hy⟩
      exact he.symm.le.trans (single_le_sum (fun i _ => hpos i π) (mem_filter.mpr ⟨mem_univ _,hg'.symm⟩))
    · exact (if_neg h).le.trans (sum_nonneg fun y _ => hpos y π)
  have hi (y) (hy : y∈I) : promedioFinE (f y) ≤ D := by
    by_cases h : x=y
    · subst y; simp [f,promedio_constE]; dsimp only [D]; positivity
    · change promedioFinE (fun π : PermMarcadaE S ρ => if x≠y ∧ g (π.val x)=g (π.val y) then (1:ℝ) else 0) ≤ _
      have hx (π : PermMarcadaE S ρ) : (if x≠y ∧ g (π.val x)=g (π.val y) then (1:ℝ) else 0) = (if g (π.val x)=g (π.val y) then 1 else 0) := if_congr ⟨And.right,fun he => ⟨h,he⟩⟩ rfl rfl
      simp only [hx]; exact dos_puntos_marcadosE g hg S ρ hs h (mem_filter.mp hy).2.symm
  have he : promedioFinE (fun π => ∑ y∈I, f y π)=∑ y∈I, promedioFinE (f y) := by unfold promedioFinE; rw [sum_comm,sum_div]
  have hh := promedio_monoE hp
  rw [he] at hh
  have hd : 0 ≤ D := by dsimp [D]; positivity
  exact hh.trans ((sum_le_sum hi).trans ((by simp [nsmul_eq_mul] : (∑ _y∈I, D)=(I.card:ℝ)*D).le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hg (g x)) hd)))

end Erdos725.Articulo2
