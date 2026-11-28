import Erdos725Articulo2.DiscoRadio

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator
namespace Erdos725.Articulo2

private theorem norma_coef_radio {n : ℕ} (hn : 0<n) (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    {M ρ : ℝ} (hM : 0≤M) (hρ : 0≤ρ) (hr : ρ≤1/4)
    (he : ∀ i j, ‖C i j‖ ≤ 3*(M/n)) (hd : ∀ i, ‖C i i‖ ≤ 4*(M/n)*ρ)
    (hf : ∀ i, ∑ j, ‖C i j‖ ≤ 3*ρ) :
    ‖Propagador.primerOrden C‖ ≤ 41*M^2*ρ := by
  let u := M/(n:ℝ)
  have hu : 0≤u := div_nonneg hM (Nat.cast_nonneg _)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have card (x : ℝ) : (∑ _i : Fin n ⊕ Fin n, x) = (2*(n:ℝ))*x := by
    simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]; ring
  have hd' (i) : ‖C i i‖ ≤ u := (hd i).trans (by nlinarith [mul_nonneg hu (sub_nonneg.mpr hr)])
  have diag (i) : ‖C i i^2‖ ≤ (4*u*ρ)^2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hd i) _
  have pair (i j) : ‖C i i*C i j*C j j/2+C i j^3/3‖ ≤ (7/2:ℝ)*u^2*‖C i j‖ := by
    apply (norm_add_le ..).trans
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
    have h2 : ‖C i j‖^2 ≤ (3*u)^2 := pow_le_pow_left₀ (norm_nonneg _) (he i j) _
    have ha1 : ‖C i i‖*‖C i j‖*‖C j j‖ ≤ u*‖C i j‖*u := by gcongr <;> apply hd'
    nlinarith only [ha1,mul_le_mul_of_nonneg_right h2 (norm_nonneg (C i j))]
  have d : ‖∑ i, C i i^2‖ ≤ (2*(n:ℝ))*(4*u*ρ)^2 :=
    (norm_sum_le ..).trans ((sum_le_sum (fun i _ => diag i)).trans_eq (card _))
  have f (i) : ‖∑ j, (C i i*C i j*C j j/2+C i j^3/3)‖ ≤ (7/2:ℝ)*u^2*(3*ρ) := by
    apply (norm_sum_le ..).trans ((sum_le_sum (fun j _ => pair i j)).trans _)
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hf i) (by positivity)
  have ff := (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => f i)).trans_eq (card _))
  unfold Propagador.primerOrden
  rw [norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) (Nat.cast_nonneg n)).trans
  rw [norm_mul,norm_neg,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  calc
    _ ≤ (n:ℝ)*((3/4)*((2*n)*(4*u*ρ)^2)+(2*n)*((7/2)*u^2*(3*ρ))) := by gcongr
    _ = M^2*ρ*(24*ρ+21) := by dsimp [u]; field_simp; ring
    _ ≤ 41*M^2*ρ := by
      have hh : 24*ρ+21 ≤ 41 := by linarith
      exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg _) hρ)).trans_eq (by ring)

theorem coeficiente_disco_radio {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (hM : 1≤M) (h : ∀ i j, D i j ≤ M/n)
    (hr : radioLineas D ≤ 1/4) {z : ℂ} (hz : ‖z‖ ≤ 3/2) :
    ‖coefFisico D z‖ ≤ 41*M^2*radioLineas D := by
  have hc := nucleo_radio_complejo hn hD hM h hr hz
  exact norma_coef_radio hn _ (by linarith)
    ((norm_nonneg _).trans (norma_radio hn D)) hr
    (fun i j => (hc i j).trans (serie_entrada_radio hn hD hM h hr i j).2)
    (fun i => (hc i i).trans (diagonal_radio hn hD hM h hr i))
    (fun i => (sum_le_sum fun j _ => hc i j).trans (suma_mayorante_radio hn hD hM h hr i))

end Erdos725.Articulo2
