import Erdos725Articulo2.MomentosCiclos

open Finset Equiv.Perm

namespace Erdos725.Articulo2

theorem masaCiclos_pos {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : 0 < w) :
    0 < masaCiclosNormalizada n w :=
  div_pos (masa_desarreglos_pos hn hw) (by exact_mod_cast Nat.factorial_pos n)

private theorem suma_longitudes {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ desarreglos n) :
    (∑ l ∈ Ico 2 (n+1), (l : ℝ)*(σ.cycleType.count l : ℝ)) = n := by
  have hsup : σ.support = univ := eq_univ_iff_forall.mpr (fun i => mem_support.mpr ((mem_filter.mp hσ).2 i))
  have hsum : σ.cycleType.sum = n := by simp [sum_cycleType,hsup]
  have hsubset : σ.cycleType.toFinset ⊆ Ico 2 (n+1) := by
    intro k hk
    have h := Multiset.mem_toFinset.mp hk
    exact mem_Ico.mpr ⟨two_le_of_mem_cycleType h, by have := Multiset.le_sum_of_mem h; omega⟩
  have hnat : (∑ l ∈ Ico 2 (n+1), l * (σ.cycleType.count l)) = n := by
    rw [← sum_subset hsubset (fun k _ hk => by
      have hh : k ∉ σ.cycleType := by simpa using hk
      simp [hh])]
    simpa [hsum, mul_comm] using (sum_multiset_map_count σ.cycleType id).symm
  exact_mod_cast hnat

private theorem masa_por_longitudes {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : 0 < w) :
    (n:ℝ)*masaCiclosNormalizada n w = w * ∑ k ∈ range (n-1), masaCiclosNormalizada k w := by
  let g (k : ℕ) := masaCiclosNormalizada k w
  let Z := ∑ σ ∈ desarreglos n, w^σ.cycleType.card
  have hZ : 0 < Z := masa_desarreglos_pos hn hw
  have hg : 0 < g n := masaCiclos_pos hn hw
  have htotal : (∑ l ∈ Ico 2 (n+1), (l:ℝ)*mediaCiclos n l w) = n := by
    unfold mediaCiclos mediaDesarreglos
    simp only [← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
    have he (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ desarreglos n) :
        (∑ l ∈ Ico 2 (n+1), (l:ℝ)*(w^σ.cycleType.card*(σ.cycleType.count l : ℝ))) =
        w^σ.cycleType.card*n := by
      rw [← suma_longitudes σ hσ, mul_sum]
      apply sum_congr rfl
      intro l _
      ring
    rw [sum_congr rfl he, ← sum_mul]
    change Z * n / Z = n
    field_simp
  change (n:ℝ)*g n = w * ∑ k ∈ range (n-1), g k
  calc
    _ = (∑ l ∈ Ico 2 (n+1), (l:ℝ)*mediaCiclos n l w)*g n := by rw [htotal]
    _ = ∑ l ∈ Ico 2 (n+1), w*g (n-l) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro l hl
      obtain ⟨hl2,hlN⟩ := mem_Ico.mp hl
      rw [media_ciclos_marcados hl2 (by omega) w]
      change _ * (_ / g n) * g n = _
      have hL : (l:ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
      field_simp
      rfl
    _ = _ := by
      rw [← mul_sum, sum_Ico_reflect g 2 le_rfl]
      simp [show n+1-2 = n-1 by omega]

/-- Ecuación exacta de las masas ponderadas, obtenida marcando un ciclo de
cualquier longitud. -/
theorem recurrencia_masa_ciclos {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : 0 < w) :
    ((n:ℝ)+1)*masaCiclosNormalizada (n+1) w =
      (n:ℝ)*masaCiclosNormalizada n w + w*masaCiclosNormalizada (n-1) w := by
  rw [← Nat.cast_add_one, masa_por_longitudes (by omega : 2 ≤ n+1) hw, masa_por_longitudes hn hw]
  rw [Nat.add_sub_cancel, show n = (n-1)+1 by omega] at *
  simp [sum_range_succ,mul_add]

end Erdos725.Articulo2
