import Erdos725Articulo2.EmparejamientosBorrado

open Finset PowerSeries
namespace Erdos725.Articulo2.GrafoAristas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Caminatas cerradas de longitud 2r en el árbol de caminos simples.
Se descomponen en la primera excursión hacia un hijo y el paseo restante;
en ese hijo el vértice actual ya está ocupado y se borra de S. -/
def vueltasRaiz (G : GrafoAristas V) : (r : ℕ) → Finset V → V → ℕ
  | 0, _, _ => 1
  | r+1, S, v => ∑ j : Fin (r+1), G.vueltasRaiz j.val S v *
      ∑ w ∈ G.vecinos v ∩ S.erase v, G.vueltasRaiz (r-j.val) (S.erase v) w
termination_by r _ _ => r
decreasing_by all_goals omega

noncomputable def serieVueltas (G : GrafoAristas V) (S : Finset V) (v : V) : PowerSeries ℝ :=
  PowerSeries.mk fun r => (G.vueltasRaiz r S v : ℝ)

theorem serieVueltas_excursion (G : GrafoAristas V) (S : Finset V) (v : V) :
    G.serieVueltas S v = 1+X*(G.serieVueltas S v *
      ∑ w ∈ G.vecinos v ∩ S.erase v, G.serieVueltas (S.erase v) w) := by
  ext r
  cases r with
  | zero => simp [serieVueltas,vueltasRaiz]
  | succ r =>
    rw [map_add,coeff_one,if_neg (by omega),zero_add,coeff_succ_X_mul,coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [serieVueltas,coeff_mk,map_sum,vueltasRaiz,Nat.cast_sum,Nat.cast_mul]
    exact Fin.sum_univ_eq_sum_range (fun j => (G.vueltasRaiz j S v : ℝ) *
      ∑ w ∈ G.vecinos v ∩ S.erase v, (G.vueltasRaiz (r-j) (S.erase v) w : ℝ)) _

/-- Cociente de Godsil como identidad de series sin división formal. -/
theorem godsil_cociente (G : GrafoAristas V) (S : Finset V) (v : V) (hv : v ∈ S) :
    G.serieVueltas S v * G.reverso S (X : PowerSeries ℝ) = G.reverso (S.erase v) X := by
  induction S using Finset.strongInductionOn generalizing v with
  | _ S ih =>
    let T := G.vecinos v ∩ S.erase v
    let R := G.serieVueltas S v
    let U := ∑ w ∈ T, G.serieVueltas (S.erase v) w
    let D := G.reverso (S.erase v) (X : PowerSeries ℝ)
    have he : (∑ w ∈ T, G.reverso ((S.erase v).erase w) (X : PowerSeries ℝ)) = U*D := by
      unfold U; rw [sum_mul]; apply sum_congr rfl
      intro w hw
      exact (ih (S.erase v) (erase_ssubset hv) w (mem_inter.mp hw).2).symm
    have hR : R=1+X*(R*U) := G.serieVueltas_excursion S v
    have hd := G.reverso_borrado hv (X : PowerSeries ℝ)
    change G.reverso S X=D-X*(∑ w ∈ T, G.reverso ((S.erase v).erase w) X) at hd
    rw [he] at hd
    change R*G.reverso S X=D
    rw [hd]
    calc
      _ = (R-X*(R*U))*D := by ring
      _ = D := by rw [sub_eq_iff_eq_add.mpr hR,one_mul]

end Erdos725.Articulo2.GrafoAristas
