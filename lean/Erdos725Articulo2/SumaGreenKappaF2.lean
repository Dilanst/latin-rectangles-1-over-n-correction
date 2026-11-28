import Erdos725Articulo2.ParGreenAgudoF2
import Erdos725Articulo2.ErrorCubicoF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

noncomputable def sumaGreenFilaF2 (S : Fin m → Equiv.Perm (Fin n)) (i j : Fin n) : ℝ :=
  let p := (1/((n:ℝ)-m)) • matriz (Residual S)
  ∑ s ∈ libres S i j, ∑ t ∈ libres S j i, greenCasillas p (i,s) (j,t)

theorem kappa_suma_greenF2 (hR0 : HipR0) {M₀ γ : ℝ} (hM : 1≤M₀) (hγ : 0<γ) (hg : γ≤1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → m<n →
      ∀ (R : Rect (m+1) n) (r : Fin (m+1)),
      MascaraRegularClase (Residual (borrar r R)) (n-m) M₀ γ →
      ∀ i j : Fin n, i≠j → |kappa R r i j+sumaGreenFilaF2 (borrar r R) i j/((n:ℝ)-m)^2| ≤
        C/(n:ℝ)^2 := by
  obtain ⟨N,C,hC,h⟩ := covarianza_par_greenF2 hR0 hM hγ hg
  refine ⟨N,C,hC,?_⟩
  intro n m hn hm R r hcl i j hij
  let S := borrar r R
  let d := (n:ℝ)-m
  let F := libres S i j
  let H := libres S j i
  let M := Residual S
  let G (s t : Fin n) := greenCasillas ((1/d) • matriz M) (i,s) (j,t)
  let K (s t : Fin n) := probParF2 M i s j t-probUnoF2 M i s*probUnoF2 M j t
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hm)
  have hk : kappa R r i j = ∑ s ∈ F, ∑ t ∈ H, K s t := by
    rw [kappa,conjunta_mascara R r hij,masa_dos_sitios,alfa_mascara R r hij,alfa_mascara R r hij.symm,
      masa_un_sitio,masa_un_sitio]
    change (∑ s ∈ F,∑ t ∈ H, probParF2 M i s j t) -
      (∑ s ∈ F, probUnoF2 M i s)*(∑ t ∈ H, probUnoF2 M j t) = _
    simp only [sum_mul,mul_sum,K,sum_sub_distrib]
    rw [sum_comm (s:=H) (t:=F)]
  let W (s t : Fin n) := d^2*K s t+G s t
  have he (s : Fin n) (hs : s∈F) (t : Fin n) (ht : t∈H) : |W s t| ≤ C/(n:ℝ)^2 := by
    have hms : M i s := (residual_iff_no_usado _ _).mpr (mem_sdiff.mp hs).2
    have hmt : M j t := (residual_iff_no_usado _ _).mpr (mem_sdiff.mp ht).2
    have hst : s≠t := fun eq => (mem_sdiff.mp ht).2 (eq ▸ (mem_sdiff.mp hs).1)
    have hz := h n (n-m) hn (by omega) M hcl i s j t hms hmt hij hst
    simpa only [Nat.cast_sub hm.le] using hz
  have hf : (F.card:ℝ) ≤ d := (ancho_card R r i j).trans_le (ancho_rango R r i j hm.le).2
  have ht : (H.card:ℝ) ≤ d := (ancho_card R r j i).trans_le (ancho_rango R r j i hm.le).2
  have htot : |∑ s ∈ F, ∑ t ∈ H, W s t| ≤ d^2*(C/(n:ℝ)^2) := by
    calc
      _ ≤ ∑ s ∈ F, ∑ t ∈ H, |W s t| := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)
      _ ≤ ∑ _s ∈ F, ∑ _t ∈ H, C/(n:ℝ)^2 := sum_le_sum fun s hs => sum_le_sum fun t ht => he s hs t ht
      _ = (F.card:ℝ)*((H.card:ℝ)*(C/(n:ℝ)^2)) := by simp
      _ ≤ d*(d*(C/(n:ℝ)^2)) := by gcongr
      _ = _ := by ring
  have heq : kappa R r i j+sumaGreenFilaF2 S i j/d^2 = (∑ s ∈ F, ∑ t ∈ H, W s t)/d^2 := by
    rw [hk]
    change _ + (∑ s ∈ F,∑ t ∈ H,G s t)/d^2 = _
    simp only [W,sum_add_distrib,← mul_sum]
    field_simp
  rw [heq,abs_div,abs_of_nonneg (sq_nonneg d),div_le_iff₀ (sq_pos_of_pos hd)]
  linarith

end Erdos725.Articulo2
