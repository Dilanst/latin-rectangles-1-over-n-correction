import Erdos725Articulo2.OrdenMonomios
import Erdos725Articulo1.EstabilidadMenor
import Erdos725Articulo1.CoefClaseGeneral

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

abbrev LineasMenor (n : ℕ) := Fin n ⊕ Fin n

noncomputable def diagGramMenor {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) : LineasMenor n → ℝ :=
  Sum.elim (Matrix.diag (b*bᵀ)) (Matrix.diag (bᵀ*b))

/-- Los tres datos matriciales de A.16 expresados en los factores físicos de φ_T. -/
structure EntradasA17 {k K : ℕ} (f g : Fin k ↪ Fin K)
    (b : Matrix (Fin K) (Fin K) ℝ) (c : Matrix (Fin k) (Fin k) ℝ) (H : ℝ) : Prop where
  celda : CotaRetenida (f.prodMap g) (Function.uncurry b) (Function.uncurry c) K H 1
  nucleo : CotaRetenida ((f.sumMap g).prodMap (f.sumMap g))
    (Function.uncurry (CoefResidual.K b)) (Function.uncurry (CoefResidual.K c)) K H 1
  diagonal : CotaRetenida (f.sumMap g) (diagGramMenor b) (diagGramMenor c) K H 1

private theorem orden_uno_de_restriccion {ι κ : Type*} (f : κ ↪ ι) (X : ι → ℝ) (Y : κ → ℝ)
    {K A E : ℝ} (hK : 1 ≤ K) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hp : ∀ i, |X i| ≤ A/K) (hd : ∀ j, |Y j-X (f j)| ≤ E/K^2) :
    CotaRetenida f X Y K (A+E) 1 := by
  have h0 : 0 < K := zero_lt_one.trans_le hK
  have he : E/K^2 ≤ E/K := div_le_div_of_nonneg_left hE h0 (by nlinarith [mul_nonneg h0.le (sub_nonneg.mpr hK)])
  refine ⟨fun i => by simpa using (hp i).trans (div_le_div_of_nonneg_right (by linarith : A ≤ A+E) h0.le),?_,?_⟩
  · intro j
    rw [pow_one,add_div,← sub_add_cancel (Y j) (X (f j))]
    exact (abs_add_le _ _).trans ((add_le_add ((hd j).trans he) (hp _)).trans_eq (add_comm ..))
  · intro j
    rw [abs_sub_comm]
    exact (hd j).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

theorem entradas_A17 {M γ : ℝ} (hM : 1 ≤ M) (hγ : 0 < γ) (hg : γ ≤ 1) :
    ∃ N : ℕ, ∃ H : ℝ, 0 ≤ H ∧ ∀ {k K r : ℕ}, N ≤ K → K=k+r → r ≤ 2 →
    ∀ (D : Matrix (Fin K) (Fin K) ℝ) (f g : Fin k ↪ Fin K),
    D ∈ doublyStochastic ℝ (Fin K) → (∀ i j, D i j ≤ M/K) → ‖D-U K‖ ≤ 1-γ →
    ∀ x y : Fin k → ℝ, let Q := escalarMenor D f g x y
    Q ∈ doublyStochastic ℝ (Fin k) →
    ‖Q-U k‖<1 ∧ EntradasA17 f g (D-U K) (Q-U k) H := by
  obtain ⟨N,E,hE,hminor⟩ := estabilidad_uniforme_menor hM hγ hg
  let A := M + 12*M/γ
  have hM0 := zero_le_one.trans hM
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hMA : M ≤ A := le_add_of_nonneg_right (by positivity)
  have hCA : 12*M/γ ≤ A := by dsimp [A]; linarith
  refine ⟨max N 4,A+E,add_nonneg hA hE,?_⟩
  intro k K r hn hkr hr D f g hD hu hs x y Q hQ
  have hK : 0 < K := by omega
  have hk : 0 < k := by omega
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0:ℝ)<K := zero_lt_one.trans_le hK1
  obtain ⟨z,v,hZ,_,hgap,hb,hker,hgram⟩ := hminor (by omega) hkr hr f g hD hu hs
  have hz := escala_menor_unica f g z v x y hZ hQ
  change escalarMenor D f g z v=Q at hz
  rw [hz] at hgap hb hker hgram
  have hrho : ‖Q-U k‖<1 := hgap.trans_lt (by linarith)
  have hfull : ‖D-U K‖<1 := hs.trans_lt (by linarith)
  let b := D-U K
  let c := Q-U k
  have hblock : Propagador.simetrico D*(1+Propagador.simetrico D)⁻¹=CoefResidual.K b :=
    CoefResidual.forma_bloques b hfull
  have hblock' : Propagador.simetrico Q*(1+Propagador.simetrico Q)⁻¹=CoefResidual.K c :=
    CoefResidual.forma_bloques c hrho
  refine ⟨hrho,?_,?_,?_⟩
  · apply orden_uno_de_restriccion _ _ _ hK1 hA hE
    · rintro ⟨i,j⟩
      change |D i j-1/(K:ℝ)| ≤ A/K
      have hu' := (hu i j).trans (div_le_div_of_nonneg_right hMA hK0.le)
      have hv : 0≤D i j := nonneg_of_mem_doublyStochastic hD
      have ht := div_le_div_of_nonneg_right (hM.trans hMA) hK0.le
      exact abs_le.mpr ⟨by linarith,by linarith [show (0:ℝ)≤1/K by positivity]⟩
    · rintro ⟨i,j⟩
      exact hb i j
  · apply orden_uno_de_restriccion _ _ _ hK1 hA hE
    · rintro ⟨i,j⟩
      have h := entrada_nucleo_real hK hD hM hγ hu hg hs i j
      change |(Propagador.simetrico D*(1+Propagador.simetrico D)⁻¹) i j| ≤ _ at h
      rw [hblock] at h
      exact h.trans (div_le_div_of_nonneg_right hCA hK0.le)
    · rintro ⟨i,j⟩
      have h := hker i j
      rw [hblock,hblock'] at h
      exact h
  · apply orden_uno_de_restriccion _ _ _ hK1 hA hE
    · intro i
      have he : diagGramMenor b i=∑ l, (Propagador.simetrico D i l)^2 := by
        cases i <;> simp [diagGramMenor,b,Propagador.simetrico,Fintype.sum_sum_type,Matrix.mul_apply,sq]
      change |diagGramMenor b i| ≤ _
      rw [he,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
      exact (Propagador.filas_bloque hK hD hu _).trans (div_le_div_of_nonneg_right hMA hK0.le)
    · intro i
      let z₀ : Fin k := ⟨0,hk⟩
      cases i with
      | inl i =>
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hgram i z₀)
      | inr j =>
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hgram z₀ j)

end Erdos725.Articulo2
