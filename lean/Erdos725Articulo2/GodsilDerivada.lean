import Erdos725Articulo2.GodsilCociente

open Finset PowerSeries
namespace Erdos725.Articulo2.GrafoAristas

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem card_libres (G : GrafoAristas V) {S M} (hM : M ∈ G.emparejamientos S) :
    (S.filter (fun v => ∀ e ∈ M, v ∉ e)).card=S.card-2*M.card := by
  classical
  obtain ⟨hA,hS,hD⟩ := (G.emparejamientos_iff _ _).mp hM
  have hset : S.filter (fun v => ∀ e ∈ M, v ∉ e) = S \ M.biUnion id := by
    ext v
    simp [not_exists]
  have hm := card_biUnion (s:=M) (t:=id) (fun p hp q hq h => hD p hp q hq h)
  change (M.biUnion id).card = ∑ p ∈ M,p.card at hm
  have he := sum_congr (s₁:=M) rfl (fun p hp => G.dos p (hA hp))
  simp only [sum_const,nsmul_eq_mul] at he
  change (∑ p ∈ M,p.card)=M.card*2 at he
  rw [hset,card_sdiff_of_subset,hm,he,mul_comm]
  intro v hv
  obtain ⟨p,hp,hv⟩ := mem_biUnion.mp hv
  exact hS p hp hv

private theorem derivada_monomio (k : ℕ) :
    (X : PowerSeries ℝ)*PowerSeries.derivative ℝ ((-X)^k) = (k : PowerSeries ℝ)*((-X)^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Derivation.leibniz,Nat.cast_succ]
    simp only [map_neg,derivative_X,smul_eq_mul,mul_neg,mul_one]
    linear_combination -X*ih

theorem suma_borrados_derivada (G : GrafoAristas V) (S : Finset V) :
    (∑ v ∈ S, G.reverso (S.erase v) (X : PowerSeries ℝ)) =
      (S.card : PowerSeries ℝ)*G.reverso S X - 2*X*PowerSeries.derivative ℝ (G.reverso S X) := by
  classical
  let y := (X : PowerSeries ℝ)
  have hv (v : V) : G.reverso (S.erase v) y = ∑ M ∈ G.emparejamientos S,
      (if ∀ e ∈ M, v ∉ e then (-y)^M.card else 0) := by
    rw [← sum_filter,G.emp_libres]
    rfl
  change (∑ v ∈ S, G.reverso (S.erase v) y) = _
  simp_rw [hv]
  rw [sum_comm]
  simp only [reverso,map_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro M hM
  rw [← sum_filter,sum_const,nsmul_eq_mul,G.card_libres hM,Nat.cast_sub (G.dos_card_le hM),Nat.cast_mul,Nat.cast_ofNat]
  dsimp [y]
  linear_combination 2*derivada_monomio M.card

end Erdos725.Articulo2.GrafoAristas
