import Erdos725Articulo2.MayoranteSelectoresB

open Finset Set Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

/-- Entrada física de tres lazos. El error medio es uniforme sobre los selectores de la ventana. -/
def TresLazosVentanaB (p : ℝ→ℝ→ℝ) : Prop :=
  ∀ c : ℝ, 0<c → c<1 → ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n m : ℕ, N≤n → 1 ≤ m → (m:ℝ)≤c*n →
    ∀ s : Rect m n→ℝ, (∀ R, |s R-1|≤ventanaResidualDos) →
    mediaRect (fun R => if EsBueno c R.val then
      |segundoWickFisico (Normalizada R.val) (s R)-p (Razon m n) (s R)/(n:ℝ)^2| else 0) ≤ C/(n:ℝ)^((5:ℝ)/2)

/-- Valor y control de la variación en s del polinomio explícito de tres lazos. -/
def VariacionTresLazosB (p : ℝ→ℝ→ℝ) : Prop :=
  ∀ M : ℝ, 1≤M → ∃ A : ℝ, 0≤A ∧ ∀ g : ℝ, 0≤g → g≤M → ∀ s : ℝ, |s-1|≤ventanaResidualDos →
    |p g s-(3*g/2+13*g^2/2+3*g^3)|≤A*|s-1|

theorem ventana_modelo_B : 0<ventanaResidualDos ∧ ventanaResidualDos≤1/2 := by
  unfold ventanaResidualDos
  have h := brecha_codegrado_numerica
  have hp := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (-(4:ℝ)⁻¹)).le
  constructor <;> linarith

/-- Las cotas de tres lazos permiten congelar el polinomio en s=1. -/
theorem mayorante_tres_lazos_B {p : ℝ→ℝ→ℝ} (hp : TresLazosVentanaB p) (hv : VariacionTresLazosB p)
    {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ A C : ℝ, 0≤A ∧ 0≤C ∧ ∀ n m : ℕ, N≤n → 1 ≤ m → (m:ℝ)≤c*n →
      ∃ d : Rect m n→ℝ, (∀ R, 0≤d R) ∧ mediaRect d≤C/(n:ℝ)^((5:ℝ)/2) ∧
      ∀ R : Rect m n, EsBueno c R.val → ∀ s : ℝ, |s-1|≤ventanaResidualDos →
        |segundoWickFisico (Normalizada R.val) s-
          (3*Razon m n/2+13*(Razon m n)^2/2+3*(Razon m n)^3)/(n:ℝ)^2| ≤ d R+A/(n:ℝ)^2*|s-1| := by
  obtain ⟨N,C,hC,h⟩ := hp c hc0 hc
  let M := 1/(1-c)
  have hM : 1≤M := (one_le_div (sub_pos.mpr hc)).mpr (by linarith)
  obtain ⟨A,hA,hv⟩ := hv M hM
  refine ⟨max N 1,A,2*C,hA,by positivity,?_⟩
  intro n m hn hm hmc
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (show c*(n:ℝ)<n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have hN : 0<(n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hmn)
  let g := Razon m n
  have hg0 : 0≤g := div_nonneg (Nat.cast_nonneg _) hN.le
  have hgM : g≤M := (div_le_div_iff₀ hN (sub_pos.mpr hc)).mpr (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hc0.le])
  let I := {s : ℝ | |s-1|≤ventanaResidualDos}
  let f (R : Rect m n) (s : ℝ) := if EsBueno c R.val then
      |segundoWickFisico (Normalizada R.val) s-p g s/(n:ℝ)^2| else 0
  have hi : I.Nonempty := ⟨1,by simpa [I] using ventana_modelo_B.1.le⟩
  obtain ⟨d,hd,hh,hmR⟩ := mayorante_de_selectores_B hmn.le hi f (fun R s _ => by dsimp only [f]; split_ifs <;> positivity) (h n m (by omega) hm hmc)
  refine ⟨d,hd,hmR.trans_eq (by ring),?_⟩
  intro R hR s hs
  have hfirst := hh R s hs
  dsimp only [f] at hfirst
  rw [if_pos hR] at hfirst
  apply (abs_sub_le _ (p g s/(n:ℝ)^2) _).trans
  apply add_le_add hfirst
  rw [←sub_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact (div_le_div_of_nonneg_right (hv g hg0 hgM s hs) (sq_nonneg _)).trans_eq (by ring)

end Erdos725.Articulo2

