import Erdos725Articulo2.EspectroRadio
import Erdos725Articulo1.DiscoFisico

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo2

private theorem potencia_absoluta {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    ∀ i j, |(Propagador.simetrico D^r) i j| ≤ (bloqueAbsoluto D^r) i j := by
  induction r with
  | zero => intro i j; simp only [pow_zero,Matrix.one_apply]; split <;> norm_num
  | succ r ih =>
    intro i j
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro a _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ih i a) (abs_nonneg _)

theorem nucleo_radio_complejo {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (hM : 1≤M) (he : ∀ i j, D i j ≤ M/n)
    (hr : radioLineas D ≤ 1/4) {z : ℂ} (hz : ‖z‖ ≤ 3/2)
    (a b : Fin n ⊕ Fin n) :
    let P := z • (Propagador.simetrico D).map Complex.ofRealHom
    ‖(P*(1+P)⁻¹) a b‖ ≤ mayoranteRadio D a b := by
  let J := (Propagador.simetrico D).map Complex.ofRealHom
  let P := z • J
  let A := -P
  have hc (i j : Fin n ⊕ Fin n) (r : ℕ) :
      ‖(A^r) i j‖ ≤ (3/2:ℝ)^r*(bloqueAbsoluto D^r) i j := by
    have heq : A=(-z) • J := (neg_smul z J).symm
    rw [heq,smul_pow,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_pow,norm_neg]
    simp only [J,← Matrix.map_pow,Matrix.map_apply,Complex.ofRealHom_eq_coe,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) (potencia_absoluta D r i j)
      (abs_nonneg _) (by positivity)
  have hnorm (i j : Fin n ⊕ Fin n) : Summable (fun r : ℕ => ‖(A^(r+1)) i j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => hc i j (r+1))
      (serie_entrada_radio hn hD hM he hr i j).1
  have hsum (i j : Fin n ⊕ Fin n) : Summable (fun r : ℕ => (A^r) i j) :=
    (summable_nat_add_iff 1).mp (hnorm i j).of_norm
  have hind := Propagador.inversa_serie A hsum a b
  have hd : 1-A=1+P := sub_neg_eq_add _ _
  have hx : (P*(1+P)⁻¹) a b = -(∑' r : ℕ, (A^(r+1)) a b) := by
    rw [← hind,hd]
    simp [A,neg_mul]
  change ‖(P*(1+P)⁻¹) a b‖ ≤ _
  rw [hx,norm_neg]
  exact (norm_tsum_le_tsum_norm (hnorm a b)).trans ((hnorm a b).tsum_le_tsum
    (fun r => hc a b (r+1)) (serie_entrada_radio hn hD hM he hr a b).1)

end Erdos725.Articulo2
