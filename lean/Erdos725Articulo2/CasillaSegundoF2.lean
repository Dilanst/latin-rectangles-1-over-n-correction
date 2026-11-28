import Erdos725Articulo2.Lineal
import Erdos725Articulo1.CasillasPorInsercion

open Finset Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2

private theorem segunda_casilla_regular {k d : ℕ} {M : Fin (k+2) → Fin (k+2) → Prop} [DecidableRel M]
    (hrow : ∀ a, (univ.filter (M a)).card = d) (hd : 2 ≤ d) (i j : Fin (k+2)) :
    ∃ u v : Fin (k+1), M (i.succAbove u) (j.succAbove v) := by
  let a := i.succAbove 0
  have hex : ∃ b, M a b ∧ b ≠ j := by
    by_contra! h
    have hs : univ.filter (M a) ⊆ {j} := fun b hb => by simpa only [mem_singleton] using h b (mem_filter.mp hb).2
    have hc := card_le_card hs
    rw [hrow a, card_singleton] at hc
    omega
  obtain ⟨b,hb,hbj⟩ := hex
  rcases j.eq_self_or_eq_succAbove b with h | ⟨v,hv⟩
  · exact (hbj h).elim
  · exact ⟨0,v,hv ▸ hb⟩

/-- Una celda regular a segundo orden [momentos_c.tex, 9–15].
La segunda cláusula de R0 y la unicidad del punto del primer menor
controlan la diferencia entre la probabilidad física y el predictor de Ward. -/
theorem casilla_segundo_de_R0 (hR0 : HipR0) {M₀ γ : ℝ}
    (hM : 1 ≤ M₀) (hγ : 0<γ) (hg : γ≤1) :
    ∃ N C, 0 ≤ C ∧ ∀ k d : ℕ, N ≤ k+2 →
      ∀ (M : Fin (k+2) → Fin (k+2) → Prop) [DecidableRel M],
      MascaraRegularClase M d M₀ γ → ∀ i j, M i j →
      let p := (1/(d:ℝ)) • matriz M
      |(d:ℝ)*((matriz (MenorCasilla M i j)).permanent / (matriz M).permanent) -
          (1+correccionWard p (i,j))| ≤ C/((k:ℝ)+2)^2 := by
  obtain ⟨N₀,B,hB,hR⟩ := hR0 M₀ γ hM hγ hg
  obtain ⟨N₁,A,D,hA,hD,hH⟩ := insercion_derivada_H7 (zero_le_one.trans hM) hγ
  let E := A+B
  have hE : 0≤E := add_nonneg hA hB
  refine ⟨N₀+N₁+⌈8*M₀⌉₊+⌈E⌉₊+4, (1+D)*(2*E), by positivity, ?_⟩
  intro k d hk M inst hcl i j hij
  let n : ℝ := ((k+2:ℕ):ℝ)
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast (show 1≤k+2 by omega)
  have hn0 : 0<n := zero_lt_one.trans_le hn
  have hn' : n=(k:ℝ)+2 := by simp [n]
  have hsize : 8*M₀ ≤ n := (Nat.le_ceil _).trans (by dsimp [n]; exact_mod_cast (show ⌈8*M₀⌉₊ ≤ k+2 by omega))
  have hesize : E ≤ n := (Nat.le_ceil _).trans (by dsimp [n]; exact_mod_cast (show ⌈E⌉₊ ≤ k+2 by omega))
  have hdn : 0<d := by rw [← hcl.1 i]; exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hij⟩⟩
  have hd : (0:ℝ)<d := by exact_mod_cast hdn
  have hdeg : 3 ≤ d := by
    have hh := (div_le_iff₀ hd).mp hcl.2.2.1
    change n≤M₀*d at hh
    by_contra! hd'
    have h' : (d:ℝ)≤2 := by exact_mod_cast (show d≤2 by omega)
    nlinarith [mul_le_mul_of_nonneg_left h' (zero_le_one.trans hM)]
  let w := matriz M
  let p := (1/(d:ℝ)) • w
  let v := w.submatrix i.succAbove j.succAbove
  obtain ⟨hp,_,hu,hgap⟩ := punto_torre_regular M hdeg hcl
  change PuntoTorre w p at hp
  obtain ⟨x,y,hxy⟩ := segunda_casilla_regular hcl.1 (by omega) i j
  obtain ⟨_,q,z,hq,_,herr⟩ := hR k d (by omega) M hcl i j hij x y hxy
  change PuntoTorre v q at hq
  let Δ := errorTorre v q-errorTorre w p
  have hΔ : |Δ| ≤ B/n^2 := by
    rw [hn']
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans herr
  obtain ⟨q',hq',_,_,_,_,r,hdF,hf,hr,hw⟩ := hH (k+1) (by omega) w p hp hu hgap (i,j)
  change PuntoTorre v q' at hq'
  obtain rfl := punto_torre_unico hq' hq
  have hw1 : w i j=1 := by simp [w,matriz,hij]
  have hp1 : p i j=1/(d:ℝ) := by simp [p,hw1]
  have hphys := cociente_por_error_torre (w i j) w p v q' hp hq'
  rw [hdF.deriv] at hf
  rw [hf,hw1,one_mul,hp1, mul_assoc, mul_assoc, ← Real.exp_add] at hphys
  have heq : (d:ℝ)*(v.permanent/w.permanent) = (1+correccionWard p (i,j))*Real.exp (r+Δ) := by
    rw [hphys]; dsimp only [Δ]; field_simp
  have htotal : |r+Δ| ≤ E/n^2 :=
    (abs_add_le ..).trans ((add_le_add hr hΔ).trans_eq (add_div ..).symm)
  have hsmall : |r+Δ| ≤ 1 := htotal.trans ((div_le_one (sq_pos_of_pos hn0)).mpr
    (hesize.trans (by nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn)])))
  have hExp := (Real.abs_exp_sub_one_le hsmall).trans (mul_le_mul_of_nonneg_left htotal (by norm_num))
  have hW : |1+correccionWard p (i,j)| ≤ 1+D :=
    (abs_add_le ..).trans (by rw [abs_one]; linarith [hw.trans (div_le_self hD hn)])
  change |(d:ℝ)*(v.permanent/w.permanent) - (1+correccionWard p (i,j))| ≤ _
  rw [heq, ← mul_sub_one, abs_mul, ← hn']
  exact (mul_le_mul hW hExp (abs_nonneg _) (by positivity)).trans_eq (by ring)

end Erdos725.Articulo2
