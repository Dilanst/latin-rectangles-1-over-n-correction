import Erdos725Articulo2.SimetriaResolventeF2
import Erdos725Articulo2.CotaGreenKappaF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem cuadrado_mediaRect_F2 (f : Rect m n → ℝ) (hm : m≤n) :
    (mediaRect f)^2 ≤ mediaRect (fun R => (f R)^2) := by
  have hL : 0<(L m n:ℝ) := by exact_mod_cast L_pos m n hm
  have hh := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=f)
  simp only [card_univ,Fintype.card_coe] at hh
  change _ ≤ (L m n:ℝ)*_ at hh
  unfold mediaRect
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos hL)]
  exact hh.trans_eq (by field_simp)

theorem medias_bloques_greenF2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
      ∀ (r : Fin (m+1)) (i j : Fin n), i≠j →
      let b (R : Rect (m+1) n) := Centrada (borrar r R)
      let E (f : Rect (m+1) n → ℝ) := mediaRect fun R => indicadorBuenoF2 c R * f R
      E (fun R => |CoefResidual.Izq (b R) i j|) ≤ C/((n:ℝ)*Real.sqrt n) ∧
      E (fun R => normaFrobKappaF2 (CoefResidual.Der (b R))) ≤ C/Real.sqrt n ∧
      E (fun R => normaFrobKappaF2 (CoefResidual.Q (b R))) ≤ C/(n:ℝ) := by
  obtain ⟨N,B,hB,h⟩ := energias_bloques_greenF2 hc0 hc
  obtain ⟨N₂,A,hA,h₂⟩ := izq_fijo_segundoF2 hc0 hc
  refine ⟨N+N₂+1,Real.sqrt (A+B),Real.sqrt_nonneg _,?_⟩
  intro n m hn hm hmc r i j hij b E
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hs : m+1≤n := by exact_mod_cast hmc.trans hcn.le
  have hs0 : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn0
  obtain ⟨_,hder,hq⟩ := h n m (by omega) hm hmc r
  have hizq := h₂ n m (by omega) hm hmc r i j hij
  have hind (R : Rect (m+1) n) : (indicadorBuenoF2 c R)^2=indicadorBuenoF2 c R := by
    unfold indicadorBuenoF2; split <;> norm_num
  have hF (Y : Matrix (Fin n) (Fin n) ℝ) : (normaFrobKappaF2 Y)^2 = ∑ s, ∑ t,(Y s t)^2 :=
    Real.sq_sqrt (by positivity)
  have hCS (f : Rect (m+1) n → ℝ) : (E f)^2 ≤ E (fun R => (f R)^2) := by
    have hh := cuadrado_mediaRect_F2 (fun R => indicadorBuenoF2 c R*f R) hs
    simpa only [E,mul_pow,hind] using hh
  have hleft := hCS (fun R => |CoefResidual.Izq (b R) i j|)
  have hright := hCS (fun R => normaFrobKappaF2 (CoefResidual.Der (b R)))
  have hmix := hCS (fun R => normaFrobKappaF2 (CoefResidual.Q (b R)))
  simp only [sq_abs] at hleft
  simp only [hF] at hright hmix
  have hab : 0≤A+B := by positivity
  have aux (x y : ℝ) (hy : 0≤y) (hh : x^2≤y^2) : x≤y :=
    (le_abs_self x).trans ((sq_le_sq₀ (abs_nonneg _) hy).mp (by simpa only [sq_abs] using hh))
  constructor
  · apply aux _ _ (by positivity)
    rw [div_pow,mul_pow,Real.sq_sqrt hab,Real.sq_sqrt hn0.le,← pow_succ]
    exact (hleft.trans hizq).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  constructor
  · apply aux _ _ (by positivity)
    rw [div_pow,Real.sq_sqrt hab,Real.sq_sqrt hn0.le]
    exact (hright.trans hder).trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
  · apply aux _ _ (by positivity)
    rw [div_pow,Real.sq_sqrt hab]
    exact (hmix.trans hq).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

end Erdos725.Articulo2
