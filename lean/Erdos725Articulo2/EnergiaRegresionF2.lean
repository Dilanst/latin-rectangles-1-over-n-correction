import Erdos725Articulo2.EnergiaCasillasF2
import Erdos725Articulo2.ErrorCubicoF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

noncomputable def defectoCasillaF2 (S : Fin m → Equiv.Perm (Fin n)) (i j : Fin n) : ℝ :=
  if Residual S i j then ((n:ℝ)-m) *
    (((Emparejamientos (Residual S)).filter fun π => π i=j).card / ((Emparejamientos (Residual S)).card : ℝ))-1
  else 0

noncomputable def energiaCasillasF2 (S : Fin m → Equiv.Perm (Fin n)) : ℝ :=
  ∑ e : Fin n × Fin n, (defectoCasillaF2 S e.1 e.2)^2

theorem energiaCasillas_eq_fisicaF2 {k : ℕ} (S : Fin m → Equiv.Perm (Fin (k+2))) (hm : m≤k+2) :
    energiaCasillasF2 S = ∑ e : Fin (k+2) × Fin (k+2),
      if Residual S e.1 e.2 then (thetaFisicaF2 (Residual S) (k+2-m) e)^2 else 0 := by
  unfold energiaCasillasF2
  apply sum_congr rfl
  intro e _
  by_cases he : Residual S e.1 e.2
  · simp only [defectoCasillaF2,he,if_true,thetaFisicaF2,prob_casilla_eq_cociente he,Nat.cast_sub hm]
  · simp [defectoCasillaF2,he]

theorem energiaCasillas_crudaF2 (S : Fin m → Equiv.Perm (Fin n)) (hm : m≤n) (hn : 1≤n) :
    energiaCasillasF2 S ≤ (n:ℝ)^4 := by
  have hd : 0≤(n:ℝ)-m := sub_nonneg.mpr (by exact_mod_cast hm)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he (i j : Fin n) : |defectoCasillaF2 S i j| ≤ n := by
    unfold defectoCasillaF2
    split
    · let P := Emparejamientos (Residual S)
      let F := P.filter (fun π => π i=j)
      have hq : (F.card:ℝ)/P.card ≤ 1 := by
        by_cases hp : P.card=0
        · simp [hp]
        · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hp)).mpr (by exact_mod_cast card_filter_le P _)
      have hz : 0≤(F.card:ℝ)/P.card := by positivity
      change |((n:ℝ)-m)*((F.card:ℝ)/P.card)-1| ≤ n
      exact abs_le.mpr ⟨by linarith [mul_nonneg hd hz],by
        linarith [mul_le_of_le_one_right hd hq,Nat.cast_nonneg (α:=ℝ) m]⟩
    · simp
  calc
    _ ≤ ∑ _e : Fin n × Fin n, (n:ℝ)^2 := sum_le_sum fun e _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he e.1 e.2) 2
    _ = _ := by simp; ring

theorem theta_por_casillasF2 (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i≠j) :
    theta R r i j =
      (∑ s ∈ libres (borrar r R) i j, defectoCasillaF2 (borrar r R) i s) +
      (∑ s ∈ libres (borrar r R) j i, defectoCasillaF2 (borrar r R) j s) := by
  let S := borrar r R
  have hf (a b s : Fin n) (h : s ∈ libres S a b) : Residual S a s :=
    (residual_iff_no_usado a s).mpr (mem_sdiff.mp h).2
  have hsum (a b : Fin n) (hab : a≠b) :
      (∑ s ∈ libres S a b, defectoCasillaF2 S a s) =
        ((n:ℝ)-m)*alfa R r a b-ancho R r a b := by
    rw [alfa_mascara R r hab,masa_un_sitio,← ancho_card]
    change _ = ((n:ℝ)-m)* (∑ s ∈ libres S a b, _) - ((libres S a b).card:ℝ)
    rw [mul_sum,show ((libres S a b).card:ℝ) = ∑ _s ∈ libres S a b, (1:ℝ) by simp]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s hs => if_pos (hf a b s hs)
  rw [hsum i j hij,hsum j i hij.symm]
  have hsym : ancho R r j i = ancho R r i j := by simp [ancho,Codigo,inter_comm]
  rw [hsym]; unfold theta; ring

theorem theta_cuadrado_energiaF2 (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i≠j) :
    (theta R r i j)^2 ≤ 4*n*energiaCasillasF2 (borrar r R) := by
  let S := borrar r R
  let f (a b : Fin n) := ∑ s ∈ libres S a b, defectoCasillaF2 S a s
  have hrow (a b : Fin n) : (f a b)^2 ≤ (n:ℝ)*energiaCasillasF2 S := by
    let F := libres S a b
    have hcard : (F.card:ℝ) ≤ n := by exact_mod_cast ((card_le_univ F).trans_eq (Fintype.card_fin n))
    have hsum : (∑ s ∈ F, (defectoCasillaF2 S a s)^2) ≤ energiaCasillasF2 S := by
      unfold energiaCasillasF2
      rw [Fintype.sum_prod_type]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ F) (by intros; positivity)).trans
        (single_le_sum (f:=fun k => ∑ s, (defectoCasillaF2 S k s)^2) (fun _ _ => by positivity) (mem_univ a))
    exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul hcard hsum (by positivity) (Nat.cast_nonneg _))
  rw [theta_por_casillasF2 R r hij]
  change (f i j+f j i)^2 ≤ _
  nlinarith [sq_nonneg (f i j-f j i),hrow i j,hrow j i]

end Erdos725.Articulo2
