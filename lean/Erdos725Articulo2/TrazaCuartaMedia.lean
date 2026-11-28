import Erdos725Articulo2.VarianzaEspectral
import Erdos725Articulo2.ApFinal

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

open private espectral_real conjugada_potencia conjugada_traza from Erdos725Articulo1.Coeficiente

theorem traza_cubica_global_F2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    let B := Aᵀ*A
    (B^3).trace  ≤  ‖A‖^2*(B^2).trace := by
  let B := Aᵀ*A
  let H := (gram_semidefinida A).isHermitian
  have ht (r : ℕ) : (B^r).trace = ∑ i, H.eigenvalues i^r := by
    calc
      _ = _ := congrArg (fun M => (M^r).trace) (espectral_real H)
      _ = _ := by dsimp only; rw [conjugada_potencia,conjugada_traza]
  change (B^3).trace  ≤  ‖A‖^2*(B^2).trace
  rw [ht,ht,mul_sum]
  apply sum_le_sum; intro i _
  rw [pow_succ, mul_comm ((H.eigenvalues i)^2)]
  exact mul_le_mul_of_nonneg_right (espectro_gram A i).2 (sq_nonneg _)

/-- La varianza de ε y el tercer momento espectral de primer orden controlan el resto del determinante. -/
theorem media_traza_cuarta_buena_F2 (hV : VarEpsilonFisica) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ) ≤ c*n →
      mediaLat m n (fun R => if EsBueno c R then (((Centrada R)ᵀ*Centrada R)^4).trace else 0)  ≤ 
        C/((n:ℝ)^2*Real.sqrt n) := by
  obtain ⟨NV,V,hV0,hv⟩ := hV c hc0 hc
  obtain ⟨NC,T,hT0,ht⟩ := traza_cubica_uniforme_F2 hc0 hc
  obtain ⟨NE,E,hE0,he⟩ := media_epsilon_orden_dos_de_R0 R0 c hc0 hc
  let U := 1/(1-c)
  let D := 2*(2*U^2+E)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨max NV (max NC (max NE (max 1 ⌈40/(1-c)^2⌉₊))),Real.sqrt D*T+4*V,by positivity,?_⟩
  intro n m hN hm hmc
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0] : c*n<(n:ℝ))
  have hsize : 40/(1-c)^2  ≤  (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈40/(1-c)^2⌉₊ ≤ n by omega))
  let s (r : ℕ) := fun R : Fin m → Equiv.Perm (Fin n) => (((Centrada R)ᵀ*Centrada R)^r).trace
  let q := mediaLat m n (s 2)
  have hq : 2*q  ≤  D/n := by
    have hg : Razon m n  ≤  U := by
      apply (div_le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hmn)) (sub_pos.mpr hc)).mpr
      have hh := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ n by exact_mod_cast hmn.le) (sub_nonneg.mpr hc.le)
      nlinarith
    have hg0 : 0 ≤ Razon m n := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hmn.le))
    have h1 := (abs_le.mp (he n m (by omega) hm hmc)).2
    change q-2*(Razon m n)^2/n  ≤  E/(n:ℝ)^2 at h1
    have h2 := div_le_div_of_nonneg_left hE0 hn0 (show (n:ℝ)  ≤  (n:ℝ)^2 by nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn)])
    dsimp only [D]; rw [mul_div_assoc,add_div]
    linarith only [h1,h2,div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg0 hg 2) (by norm_num : (0:ℝ) ≤ 2)) hn0.le]
  have hp (R) (hR : R∈Lat m n) : (if EsBueno c R then s 4 R else 0)  ≤  Real.sqrt (D/n)*s 3 R+4*(s 2 R-q)^2 := by
    by_cases hh : EsBueno c R
    · rw [if_pos hh]
      have hr := (clase_de_bueno hc hsize hmc (mem_filter.mp hR).2 hh).2.1
      exact cuarta_por_varianza_fisica (Centrada R) (hr.trans_lt (by linarith [brecha_codegrado_numerica])) hq
    · rw [if_neg hh]
      have hh : 0 ≤ s 3 R := ((gram_semidefinida (Centrada R)).pow 3).trace_nonneg
      positivity
  have hh := FilaLineal.media_mono hp
  simp only [FilaLineal.media_sumar,FilaLineal.media_multiplicar] at hh
  apply hh.trans
  have ht' : mediaLat m n (s 3)  ≤  T/(n:ℝ)^2 := (le_abs_self _).trans (ht n m (by omega) hm hmc)
  have hv' := hv n m (by omega) hm hmc
  calc
    _  ≤  Real.sqrt (D/n)*(T/(n:ℝ)^2)+4*(V/((n:ℝ)^2*Real.sqrt n)) := by gcongr
    _ = _ := by rw [Real.sqrt_div hD]; ring

end Erdos725.Articulo2
