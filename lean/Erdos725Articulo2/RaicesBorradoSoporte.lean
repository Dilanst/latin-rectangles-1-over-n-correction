import Mathlib

open Finset
namespace Erdos725.Articulo2

/-- Identidad de borrado de un vértice para la función de emparejamientos
sobre un grafo inducido. Las variables son conjuntos de vértices del tablero. -/
structure SistemaBorrado (V K : Type*) [DecidableEq V] [CommRing K] where
  vecinos : V → Finset V
  simetria : ∀ {v w}, w ∈ vecinos v → v ∈ vecinos w
  P : Finset V → K → K
  vacio : ∀ z, P ∅ z = 1
  borrado : ∀ {S v}, v ∈ S → ∀ z, P S z =
    z * P (S.erase v) z - ∑ w ∈ vecinos v ∩ S.erase v, P ((S.erase v).erase w) z

namespace SistemaBorrado

variable {V : Type*} [DecidableEq V]

private theorem cociente {K : Type*} [Field K] (A : SistemaBorrado V K)
    {S : Finset V} {v : V} (hv : v ∈ S) {z : K} (he : A.P (S.erase v) z ≠ 0) :
    A.P S z / A.P (S.erase v) z =
      z - ∑ w ∈ A.vecinos v ∩ S.erase v, (A.P (S.erase v) z / A.P ((S.erase v).erase w) z)⁻¹ := by
  rw [A.borrado hv,sub_div,mul_div_cancel_right₀ _ he,sum_div]
  simp only [inv_div]

/-- La parte imaginaria positiva se conserva en el cociente de borrado. -/
theorem cociente_semiplano (A : SistemaBorrado V ℂ) {z : ℂ} (hz : 0 < z.im) (S : Finset V) :
    A.P S z ≠ 0 ∧ ∀ v ∈ S, 0 < (A.P S z / A.P (S.erase v) z).im := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h (v : V) (hv : v ∈ S) : 0 < (A.P S z / A.P (S.erase v) z).im := by
      have hrec := ih (S.erase v) (erase_ssubset hv)
      rw [A.cociente hv hrec.1,Complex.sub_im,Complex.im_sum]
      apply sub_pos.mpr
      apply lt_of_le_of_lt _ hz
      apply sum_nonpos
      intro w hw
      have hw' := (hrec.2 w (mem_inter.mp hw).2)
      rw [Complex.inv_im]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
    refine ⟨?_,h⟩
    obtain rfl | hS := S.eq_empty_or_nonempty
    · simp [A.vacio]
    · obtain ⟨v,hv⟩ := hS
      intro he
      simpa [he] using h v hv

private theorem card_vecinos_tras_borrado {K : Type*} [CommRing K] (A : SistemaBorrado V K)
    {a : ℕ} (hdeg : ∀ v, (A.vecinos v).card ≤ a) (S : Finset V) (v w : V)
    (hw : w ∈ A.vecinos v ∩ S.erase v) :
    (A.vecinos w ∩ (S.erase v).erase w).card < a := by
  apply lt_of_lt_of_le _ (hdeg w)
  apply card_lt_card
  refine (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩)
  intro he
  have hv := A.simetria (mem_inter.mp hw).1
  rw [← he] at hv
  exact notMem_erase v S (mem_of_mem_erase (mem_inter.mp hv).2)

/-- Cota estricta de Heilmann–Lieb sobre el rayo real positivo. Un vértice
con menos de a vecinos disponibles deja un cociente mayor que √(a−1). -/
theorem cociente_rayo (A : SistemaBorrado V ℝ) {a : ℕ} (ha : 2 ≤ a)
    (hdeg : ∀ v, (A.vecinos v).card ≤ a) {x : ℝ} (hx : 2*Real.sqrt ((a:ℝ)-1) ≤ x) (S : Finset V) :
    A.P S x ≠ 0 ∧ ∀ v ∈ S, 0 < A.P S x / A.P (S.erase v) x ∧
      ((A.vecinos v ∩ S.erase v).card < a → Real.sqrt ((a:ℝ)-1) < A.P S x / A.P (S.erase v) x) := by
  classical
  let b := Real.sqrt ((a:ℝ)-1)
  have ha' : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb2 : b^2=(a:ℝ)-1 := Real.sq_sqrt (by linarith)
  change 2*b ≤ x at hx
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h (v : V) (hv : v ∈ S) : 0 < A.P S x / A.P (S.erase v) x ∧
        ((A.vecinos v ∩ S.erase v).card < a → b < A.P S x / A.P (S.erase v) x) := by
      let T := A.vecinos v ∩ S.erase v
      let R (w : V) := A.P (S.erase v) x / A.P ((S.erase v).erase w) x
      have hrec := ih (S.erase v) (erase_ssubset hv)
      have hsmall (w : V) (hw : w ∈ T) : (R w)⁻¹ < b⁻¹ :=
        inv_lt_inv₀ ((hrec.2 w (mem_inter.mp hw).2).1) hb |>.mpr
          ((hrec.2 w (mem_inter.mp hw).2).2 (A.card_vecinos_tras_borrado hdeg S v w hw))
      have hcard : T.card ≤ a := (card_le_card inter_subset_left).trans (hdeg v)
      rw [A.cociente hv hrec.1]
      change 0 < x-(∑ w ∈ T, (R w)⁻¹) ∧ (T.card < a → b < x-(∑ w ∈ T, (R w)⁻¹))
      obtain hT | hT := T.eq_empty_or_nonempty
      · rw [hT]
        simp only [sum_empty,sub_zero]
        exact ⟨by linarith,fun _ => by linarith⟩
      have hsum : (∑ w ∈ T, (R w)⁻¹) < T.card / b := by
        simpa only [sum_const,nsmul_eq_mul,div_eq_mul_inv] using sum_lt_sum_of_nonempty hT hsmall
      have ha2 : (a:ℝ)/b ≤ 2*b := (div_le_iff₀ hb).mpr (by nlinarith only [hb2,ha'])
      have hsum' := hsum.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hcard : (T.card:ℝ) ≤ a) hb.le)
      refine ⟨by linarith,?_⟩
      intro hTa
      have hc' : (T.card:ℝ)+1 ≤ a := by exact_mod_cast hTa
      have hc'' : (T.card:ℝ)/b ≤ b := (div_le_iff₀ hb).mpr (by nlinarith only [hb2,hc'])
      linarith
    refine ⟨?_,h⟩
    obtain rfl | hS := S.eq_empty_or_nonempty
    · simp [A.vacio]
    · obtain ⟨v,hv⟩ := hS
      intro he
      simpa [he] using (h v hv).1

end SistemaBorrado
end Erdos725.Articulo2
