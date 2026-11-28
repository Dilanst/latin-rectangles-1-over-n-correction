import Erdos725Articulo2.ColaPotenciasSoporte

open Finset PowerSeries
namespace Erdos725.Articulo2

namespace Coeficientes

def Positivos (F : PowerSeries ℝ) : Prop := ∀ r, 0 ≤ coeff r F

def Menor (F G : PowerSeries ℝ) : Prop := ∀ r, coeff r F ≤ coeff r G

theorem noNeg_producto {F H : PowerSeries ℝ} (hf : Positivos F) (hh : Positivos H) : Positivos (F*H) := by
  intro r
  rw [coeff_mul]
  exact sum_nonneg (fun p _ => mul_nonneg (hf _) (hh _))

theorem menor_producto {F H A B : PowerSeries ℝ} (hf : Menor F H) (ha : Menor A B)
    (h1 : Positivos A) (h2 : Positivos H) : Menor (F*A) (H*B) := by
  intro r
  rw [coeff_mul,coeff_mul]
  exact sum_le_sum (fun p _ => mul_le_mul (hf _) (ha _) (h1 _) (h2 _))

theorem menor_suma {ι : Type*} (s : Finset ι) {F H : ι → PowerSeries ℝ}
    (h : ∀ i ∈ s, Menor (F i) (H i)) : Menor (∑ i ∈ s, F i) (∑ i ∈ s, H i) := by
  intro r
  simp only [map_sum]
  exact sum_le_sum fun i hi => h i hi r

theorem noNeg_X : Positivos (X : PowerSeries ℝ) := by
  intro j
  rw [coeff_X]
  split <;> norm_num

theorem menor_X {F H : PowerSeries ℝ} (h : Menor F H) : Menor (X*F) (X*H) := by
  intro r
  cases r with
  | zero => simp
  | succ r => simpa only [coeff_succ_X_mul] using h r

end Coeficientes

open Coeficientes

noncomputable def catalanSerieReal : PowerSeries ℝ := PowerSeries.mk fun r => (catalan r : ℝ)

theorem catalan_primera_excursion :
    catalanSerieReal=1+(X : PowerSeries ℝ)*catalanSerieReal^2 := by
  ext r
  cases r with
  | zero => simp [catalanSerieReal,catalan_zero]
  | succ r =>
    rw [map_add,coeff_one,if_neg (by omega),zero_add,coeff_succ_X_mul,pow_two,coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [catalanSerieReal,coeff_mk,catalan_succ,Nat.cast_sum,Nat.cast_mul]
    exact Fin.sum_univ_eq_sum_range (fun i => (catalan i : ℝ)*catalan (r-i)) _

private theorem coef_x_derivada (F : PowerSeries ℝ) (r : ℕ) :
    coeff r (X*PowerSeries.derivative ℝ F)=(r:ℝ)*coeff r F := by
  cases r with
  | zero => simp
  | succ r => rw [coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

/-- La serie de Catalan con un paso descendente distinguido domina la serie
de los paseos que llevan una marca a una profundidad h concreta. -/
theorem catalan_marca (h : ℕ) :
    Menor ((X*catalanSerieReal^2)^(h+1)*catalanSerieReal) (X*PowerSeries.derivative ℝ catalanSerieReal) := by
  let C := catalanSerieReal
  let Q := (X : PowerSeries ℝ)*C^2
  let D := PowerSeries.derivative ℝ C
  let A := (X : PowerSeries ℝ)*D
  have hc : C=1+X*C^2 := catalan_primera_excursion
  have hpos : Positivos C := by intro r; simp [C,catalanSerieReal]
  have hqpos : Positivos Q := noNeg_producto noNeg_X (by simpa only [pow_two] using noNeg_producto hpos hpos)
  have hapos : Positivos A := by intro r; rw [show coeff r A=(r:ℝ)*coeff r C from coef_x_derivada C r]; exact mul_nonneg (Nat.cast_nonneg r) (hpos r)
  have hd := congrArg (PowerSeries.derivative ℝ) hc
  simp only [map_add,show PowerSeries.derivative ℝ (1:PowerSeries ℝ)=0 by simp,zero_add,pow_two,Derivation.leibniz,smul_eq_mul,derivative_X,mul_one] at hd
  change D=X*(C*D+C*D)+C*C at hd
  have he : A=Q*C+Q*A := by
    dsimp only [A,Q]
    linear_combination X*C*hd-X*D*hc
  have hA : Menor (Q*C) A := by
    intro r
    conv_rhs => rw [he,map_add]
    exact le_add_of_nonneg_right (noNeg_producto hqpos hapos r)
  have hQA : Menor (Q*A) A := by
    intro r
    conv_rhs => rw [he,map_add]
    exact le_add_of_nonneg_left (noNeg_producto hqpos hpos r)
  change Menor (Q^(h+1)*C) A
  induction h with
  | zero => simpa only [Nat.zero_add,pow_one] using hA
  | succ h ih =>
    rw [pow_succ',mul_assoc]
    have hprev : Positivos (Q^(h+1)*C) := by
      have hp (j : ℕ) : Positivos (Q^j) := by
        induction j with
        | zero => intro r; rw [pow_zero,coeff_one]; split <;> norm_num
        | succ j hj => rw [pow_succ]; exact noNeg_producto hj hqpos
      exact noNeg_producto (hp _) hpos
    have hr := menor_producto (F:=Q) (H:=Q) (fun _ => le_rfl) ih hprev hqpos
    exact fun r => (hr r).trans (hQA r)

theorem catalan_marca_acotada (h r : ℕ) :
    coeff r ((X*catalanSerieReal^2)^(h+1)*catalanSerieReal) ≤ (4:ℝ)^r := by
  apply (catalan_marca h r).trans
  rw [coef_x_derivada,catalanSerieReal,coeff_mk]
  have hn : r*catalan r ≤ 4^r := calc
    _ ≤ (r+1)*catalan r := Nat.mul_le_mul_right _ (by omega)
    _ = r.centralBinom := succ_mul_catalan_eq_centralBinom r
    _ ≤ 2^(2*r) := Nat.choose_le_two_pow _ _
    _ = _ := by rw [pow_mul]; norm_num
  exact_mod_cast hn

end Erdos725.Articulo2
