import Erdos725Articulo2.Cuadrado

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

abbrev ColoresCuatroE (a : ℕ) := (Fin a×Fin a)×(Fin a×Fin a)

/-- En el orden (i,s),(i,t),(j,s),(j,t), los colores incidentes deben diferir. -/
def propioCuatroE {a : ℕ} (p : ColoresCuatroE a) : Prop :=
  p.1.1≠p.1.2 ∧ p.1.1≠p.2.1 ∧ p.1.2≠p.2.2 ∧ p.2.1≠p.2.2

instance {a : ℕ} (p : ColoresCuatroE a) : Decidable (propioCuatroE p) := by unfold propioCuatroE; infer_instance

def coloresPropiosCuatroE (a : ℕ) : Finset (ColoresCuatroE a) := univ.filter propioCuatroE

private theorem suma_un_color (a : ℕ) (p q : Fin a) :
    (∑ s : Fin a, if p≠s ∧ q≠s then (1:ℝ) else 0) = (a:ℝ)-2+(if p=q then 1 else 0) := by
  have he (s : Fin a) : (if p≠s ∧ q≠s then (1:ℝ) else 0) =
      1-(if s=p then 1 else 0)-(if s=q then 1 else 0)+(if s=p then (if p=q then 1 else 0) else 0) := by
    by_cases h₁ : s=p <;> by_cases h₂ : s=q <;> by_cases h₃ : p=q <;> simp_all [eq_comm]
  simp only [he,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  simp; ring

/-- Polinomio cromático del ciclo en cuatro aristas, con cada posición distinguida. -/
theorem numero_colores_propiosE (a : ℕ) : ((coloresPropiosCuatroE a).card:ℝ)=((a:ℝ)-1)^4+((a:ℝ)-1) := by
  let A := (a:ℝ)
  let x := (A-1)*(A-2)+1
  have h1 (p q : Fin a) (hpq : p≠q) :
      (∑ r : Fin a, ∑ s : Fin a, if p≠q ∧ p≠r ∧ q≠s ∧ r≠s then (1:ℝ) else 0)=x := by
    have hrow (r : Fin a) : (∑ s : Fin a, if p≠q ∧ p≠r ∧ q≠s ∧ r≠s then (1:ℝ) else 0) =
        (if r=p then 0 else A-2)+(if r=q then 1 else 0) := by
      by_cases h : r=p
      · subst r; simp [hpq]
      · have hf (s : Fin a) : (if p≠q ∧ p≠r ∧ q≠s ∧ r≠s then (1:ℝ) else 0) = (if q≠s ∧ r≠s then 1 else 0) := by
          exact if_congr ⟨fun h' => h'.2.2, fun h' => ⟨hpq,Ne.symm h,h'⟩⟩ rfl rfl
        simp only [hf,suma_un_color,if_neg h]; congr 1; exact if_congr eq_comm rfl rfl
    simp only [hrow,sum_add_distrib]
    have hr : (∑ r : Fin a, if r=p then (0:ℝ) else A-2)=A*(A-2)-(A-2) := by
      have he (r : Fin a) : (if r=p then (0:ℝ) else A-2) = (A-2)-(if r=p then A-2 else 0) := by split_ifs <;> ring
      simp [he,sum_sub_distrib,A]; ring
    rw [hr]
    simp [x]; ring
  have h2 (p q : Fin a) : (∑ r : Fin a, ∑ s : Fin a, if p≠q ∧ p≠r ∧ q≠s ∧ r≠s then (1:ℝ) else 0) =
      x-(if q=p then x else 0) := by
    by_cases h : p=q
    · subst q; simp
    · simp only [if_neg (Ne.symm h),sub_zero]; exact h1 p q h
  have he : ((coloresPropiosCuatroE a).card:ℝ)=∑ p : ColoresCuatroE a, if propioCuatroE p then (1:ℝ) else 0 := by
    simp [coloresPropiosCuatroE]
  rw [he]
  simp only [Fintype.sum_prod_type,propioCuatroE,h2,sum_sub_distrib]
  simp [x,A,nsmul_eq_mul]
  ring

end Erdos725.Articulo2
