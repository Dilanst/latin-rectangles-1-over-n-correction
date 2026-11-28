import Erdos725Articulo2.CovarianzaXiF2
import Erdos725Articulo2.SimetriaCasillasF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

noncomputable def sumaErrorFilaF2 (S : Fin m → Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  ∑ s, |defectoCasillaF2 S i s|

/-- Primera cota de xi2 bajo la ley inducida, con toda la cola excepcional incluida. -/
theorem error_fila_agudoF2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
      ∀ r : Fin (m+1), ∀ i : Fin n, mediaRect (fun R : Rect (m+1) n =>
        (sumaErrorFilaF2 (borrar r R) i)^2) ≤ C/(n:ℝ)^2 := by
  obtain ⟨N,C,hC,h⟩ := energia_media_casillasF2 hR0 hc0 hc
  refine ⟨N,C,hC,?_⟩
  intro n m hn hm hmc r i
  have hh (R : Rect (m+1) n) : (sumaErrorFilaF2 (borrar r R) i)^2 ≤
      (n:ℝ) * ∑ s, (defectoCasillaF2 (borrar r R) i s)^2 := by
    simpa only [sumaErrorFilaF2,sq_abs,card_univ,Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun s => |defectoCasillaF2 (borrar r R) i s|))
  have hμ := mediaRect_monoF2 hh
  rw [mediaRect_escalarF2,media_energia_fila_simetricaF2] at hμ
  exact hμ.trans (h n m hn hm hmc r)

private theorem desv_ancho_fila (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n}
    (hij : i≠j) (hmn : m<n) :
    |alfa R r i j-ancho R r i j/((n:ℝ)-m)| ≤ sumaErrorFilaF2 (borrar r R) i / ((n:ℝ)-m) := by
  let S := borrar r R
  let d := (n:ℝ)-m
  let F := libres S i j
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hmn)
  have hs : d*alfa R r i j-ancho R r i j = ∑ s ∈ F, defectoCasillaF2 S i s := by
    rw [alfa_mascara R r hij,masa_un_sitio,← ancho_card]
    change d * (∑ s ∈ F, _) - (F.card:ℝ) = _
    rw [mul_sum,show (F.card:ℝ) = ∑ _s ∈ F,(1:ℝ) by simp,← sum_sub_distrib]
    exact sum_congr rfl fun s hs => (if_pos ((residual_iff_no_usado i s).mpr (mem_sdiff.mp hs).2)).symm
  rw [show alfa R r i j-ancho R r i j/((n:ℝ)-m)=(d*alfa R r i j-ancho R r i j)/d by
    change _ - _/d = _; field_simp,abs_div,abs_of_pos hd,hs]
  apply div_le_div_of_nonneg_right _ hd.le
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun _ _ _ => abs_nonneg _)

/-- Las probabilidades α de la fila repuesta concuerdan con el ancho normalizado a orden n⁻² en L². -/
theorem segundo_alfa_menos_anchoF2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
      ∀ r : Fin (m+1), ∀ i j : Fin n, i≠j → mediaRect (fun R : Rect (m+1) n =>
        (alfa R r i j-ancho R r i j/((n:ℝ)-m))^2) ≤ C/(n:ℝ)^4 := by
  obtain ⟨N,C,hC,h⟩ := error_fila_agudoF2 hR0 hc0 hc
  let M := 1/(1-c)
  have hM : 0 ≤ M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  refine ⟨max N 1,C*M^2,by positivity,?_⟩
  intro n m hn hm hmc r i j hij
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hmn : m<n := by exact_mod_cast (show (m:ℝ)<n by linarith)
  let d := (n:ℝ)-m
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hmn)
  have hi : 1/d ≤ M/n := by
    apply (div_le_div_iff₀ hd hn0).mpr
    dsimp [M,d]; rw [one_div,← div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hc)]; linarith
  have hpt (R : Rect (m+1) n) : (alfa R r i j-ancho R r i j/d)^2 ≤
      (1/d)^2 * (sumaErrorFilaF2 (borrar r R) i)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (desv_ancho_fila R r hij hmn) 2
    rw [sq_abs] at hh
    refine hh.trans_eq ?_
    change (_/d)^2=_
    ring
  have hμ := mediaRect_monoF2 hpt
  rw [mediaRect_escalarF2] at hμ
  refine hμ.trans ?_
  calc
    _ ≤ (M/n)^2 * (C/(n:ℝ)^2) := mul_le_mul (pow_le_pow_left₀ (by positivity) hi 2)
      (h n m (by omega) hm hmc r i) (by unfold mediaRect; positivity) (sq_nonneg _)
    _ = _ := by ring

end Erdos725.Articulo2
