import Erdos725Articulo2.ExcesoDosFisico

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

private theorem taylor_log {u : ℝ} (hu : |u|≤1/2) :
    |Real.log (1+u)-u+u^2/2| ≤ 2*|u|^3 := by
  have ht := Real.abs_log_sub_add_sum_range_le (x:= -u) (by rw [abs_neg]; linarith) 2
  norm_num [sum_range_succ,abs_neg] at ht
  apply le_trans _ ((div_le_iff₀ (by linarith : 0<1-|u|)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg (abs_nonneg u) 3)]) :
    |u|^3/(1-|u|)≤2*|u|^3)
  convert ht using 2
  ring

private theorem tomar_log {u p q N H B A : ℝ} (hN : 1≤N) (hB : 0≤B)
    (hbig : 2*(H+B)≤N) (hp : |p|≤H/N) (hu : |u-p|≤B/N^2)
    (hq : |u-p-q-p^2/2|≤A/N^3) :
    0<1+u ∧ |q|≤(B+A+H^2/2)/N^2 ∧
    |Real.log (1+u)-p-q| ≤ (2*(H+B)^3+A+B*(2*H+B)/2)/N^3 := by
  have hn : 0<N := by linarith
  have hB' : B/N^2 ≤ B/N := div_le_div_of_nonneg_left hB hn (by nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hN)])
  have hU : |u| ≤ (H+B)/N := by
    calc |u| = |(u-p)+p| := by rw [sub_add_cancel]
         _ ≤ |u-p|+|p| := abs_add_le ..
         _ ≤ _ := (add_le_add (hu.trans hB') hp).trans_eq (by ring)
  have hS : |u+p|≤(2*H+B)/N := (abs_add_le ..).trans ((add_le_add hU hp).trans_eq (by ring))
  have hhalf : |u|≤1/2 := hU.trans ((div_le_iff₀ hn).mpr (by linarith))
  have ha : 0≤A := by
    have hh := (le_div_iff₀ (pow_pos hn 3)).mp ((abs_nonneg _).trans hq)
    simpa only [zero_mul] using hh
  have hA' : A/N^3≤A/N^2 := div_le_div_of_nonneg_left ha (sq_pos_of_pos hn)
    (by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hN)
  refine ⟨by have hh := abs_le.mp hhalf; linarith,?_,?_⟩
  · have he : q=(u-p)-(u-p-q-p^2/2)-p^2/2 := by ring
    calc
      |q| = |(u-p)-(u-p-q-p^2/2)-p^2/2| := congrArg abs he
      _ ≤ (|u-p|+|u-p-q-p^2/2|)+|p^2/2| :=
        (abs_sub ..).trans (add_le_add (abs_sub ..) le_rfl)
      _ ≤ _ := by
        rw [abs_of_nonneg (by positivity : 0≤p^2/2)]
        have hsq := pow_le_pow_left₀ (abs_nonneg p) hp 2
        rw [sq_abs] at hsq
        exact (add_le_add (add_le_add hu (hq.trans hA')) (by gcongr : p^2/2≤(H/N)^2/2)).trans_eq (by ring)
  · have he : Real.log (1+u)-p-q =
        (Real.log (1+u)-u+u^2/2)+(u-p-q-p^2/2)-(u-p)*(u+p)/2 := by ring
    calc
      _ = _ := congrArg abs he
      _ ≤ (|Real.log (1+u)-u+u^2/2|+|u-p-q-p^2/2|)+|(u-p)*(u+p)/2| :=
        (abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)
      _ ≤ _ := by
        rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        have hu3 := pow_le_pow_left₀ (abs_nonneg u) hU 3
        have hss := mul_le_mul hu hS (abs_nonneg _) (by positivity)
        exact (add_le_add (add_le_add ((taylor_log hhalf).trans
          (mul_le_mul_of_nonneg_left hu3 (by norm_num))) hq)
          (div_le_div_of_nonneg_right hss (by norm_num))).trans_eq (by ring)

/-- Logaritmo de un desarrollo escalar de segundo orden con presupuesto uniforme. -/
theorem log_media_orden_dos {Y N a b H B E : ℝ} (hN : 1≤N) (hB : 0≤B) (hE : 0≤E)
    (hbig : 2*(H+(B+E))≤N) (ha : |a|≤H) (hb : |b|≤B)
    (hR : |Y-1-a/N-b/N^2|≤E/N^3) :
    0<Y ∧ |Real.log Y-a/N-(b-a^2/2)/N^2| ≤
      (2*(H+(B+E))^3+E+(B+E)*(2*H+(B+E))/2)/N^3 := by
  have hn : 0<N := by linarith
  have hp : |a/N|≤H/N := by rw [abs_div,abs_of_pos hn]; gcongr
  have he : E/N^3≤E/N^2 := div_le_div_of_nonneg_left hE (sq_pos_of_pos hn)
    (by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hN)
  have hu : |Y-1-a/N|≤(B+E)/N^2 := by
    have hh := abs_sub_le (Y-1-a/N) (b/N^2) 0
    rw [sub_zero,sub_zero,abs_div,abs_of_pos (sq_pos_of_pos hn)] at hh
    exact hh.trans ((add_le_add (hR.trans he) (div_le_div_of_nonneg_right hb (sq_nonneg _))).trans_eq (by ring))
  have hq : |Y-1-a/N-(b-a^2/2)/N^2-(a/N)^2/2|≤E/N^3 := by convert hR using 2; ring
  have h := tomar_log hN (add_nonneg hB hE) hbig hp hu hq
  rw [add_sub_cancel] at h
  exact ⟨h.1,h.2.2⟩

/-- En toda la ventana física el segundo término está acotado por C/K² y el
logaritmo difiere de la suma de los dos términos en C/K³. -/
theorem log_wick_exceso_dos {M γ : ℝ} (hM : 1≤M) (hγ : 0<γ) (hg : γ≤1) :
    ∃ K0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ K : ℕ, K0≤K → ∀ D : Matrix (Fin K) (Fin K) ℝ,
      D ∈ doublyStochastic ℝ (Fin K) → (∀ i j, D i j ≤ M/K) → ‖D-U K‖≤1-γ →
      ∀ σ : Fin K→ℝ, (∀ z : ℂ, raizEspectral σ z^2 =
        (1-z^2 • ((D-U K)ᵀ*(D-U K)).map Complex.ofRealHom).det) →
      (∀ i, 0≤σ i ∧ σ i≤1-γ) →
      ∀ s : ℝ, |s-1|≤γ/4 →
        let W := (interpolantePolar (D-U K) σ s).re
        0<W ∧ |segundoWickFisico D s|≤C/(K:ℝ)^2 ∧
        |Real.log W-(coefFisico D s).re/K-segundoWickFisico D s|≤C/(K:ℝ)^3 := by
  let H := cotaCoefFisico M γ
  let B := constanteF3 M γ
  let A := 29*(lambdaF3 M γ)^3
  have hM0 : 0<M := by linarith
  have hH : 0≤H := by dsimp [H,cotaCoefFisico]; positivity
  have hB : 0≤B := by dsimp [B,constanteF3,lambdaF3]; positivity
  have hA : 0≤A := by dsimp [A,lambdaF3]; positivity
  let C₁ := B+A+H^2/2
  let C₂ := 2*(H+B)^3+A+B*(2*H+B)/2
  obtain ⟨k₁,h₁⟩ := exceso_dos_fisico hM hγ hg
  obtain ⟨k₂,h₂⟩ := F3_clase hM hγ hg
  obtain ⟨k₃,h₃⟩ := exists_nat_ge (2*(H+B))
  refine ⟨max 1 (max k₁ (max k₂ k₃)),max C₁ C₂,
    (show 0≤C₁ by dsimp [C₁]; positivity).trans (le_max_left _ _),?_⟩
  intro K hK D hD he hgap σ hdet hσ s hs
  have hk : 0<K := by omega
  have hn : (0:ℝ)<K := by exact_mod_cast hk
  have hL := (h₁ K (by omega) D hD he hgap σ hdet hσ s hs).1
  have hF := (h₂ K (by omega) D hD he hgap σ hdet hσ s hs).2
  let W := (interpolantePolar (D-U K) σ s).re
  let p := (coefFisico D s).re/K
  have hs' := abs_le.mp hs
  have hs0 : 0<s := by linarith
  have hr : ‖(s:ℂ)‖ ≤ Propagador.radio γ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs0]
    exact (show s≤1+γ/2 by linarith).trans (radio_ventana hγ).1
  have hp : |p|≤H/K := by
    rw [abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
      (Propagador.primer_orden_disco hk hD hM hγ he hg hgap hr)) hn.le
  have ht : |W-1-p|≤B/(K:ℝ)^2 := by
    convert hF using 2
    dsimp only [W,p]
    ring
  have hq : |W-1-p-segundoWickFisico D s-p^2/2|≤A/(K:ℝ)^3 := by
    dsimp only [segundoWickFisico]
    rw [base_exceso_fisico hk] at hL ⊢
    convert hL using 2
    dsimp [W,p]
    ring
  have hh := tomar_log (by exact_mod_cast (show 1≤K by omega)) hB
    (h₃.trans (by exact_mod_cast (show k₃≤K by omega))) hp ht hq
  rw [add_sub_cancel] at hh
  exact ⟨hh.1,hh.2.1.trans (div_le_div_of_nonneg_right (le_max_left C₁ C₂) (by positivity)),
    hh.2.2.trans (div_le_div_of_nonneg_right (le_max_right C₁ C₂) (by positivity))⟩

end Erdos725.Articulo2
