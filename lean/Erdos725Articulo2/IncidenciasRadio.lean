import Erdos725Articulo2.CoeficienteRadio

open Finset
namespace Erdos725.Articulo2

private theorem incidencia_fija {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (v : ℕ) :
    (((univ : Finset ι).powersetCard v).filter (T ⊆ ·)).card ≤ (Fintype.card ι)^(v-T.card) := by
  classical
  let s := ((univ : Finset ι).powersetCard v).filter (T ⊆ ·)
  let u := (univ : Finset ι).powersetCard (v-T.card)
  have hcard : s.card ≤ u.card := by
    apply card_le_card_of_injOn (fun A : Finset ι => A \ T)
    · intro A hA
      obtain ⟨hv,hT⟩ := mem_filter.mp (show A∈s from hA)
      exact mem_powersetCard.mpr ⟨subset_univ _,(card_sdiff_of_subset hT).trans
        (by rw [(mem_powersetCard.mp hv).2])⟩
    · intro A ha B hb h
      have hut := sdiff_union_of_subset (mem_filter.mp (show A∈s from ha)).2
      have hvt := sdiff_union_of_subset (mem_filter.mp (show B∈s from hb)).2
      exact hut.symm.trans ((congrArg (· ∪ T) h).trans hvt)
  exact hcard.trans (by simpa [u] using Nat.choose_le_pow (Fintype.card ι) (v-T.card))

theorem suma_incidencias_dos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (hA : ∀ i j, 0≤A i j) (v : ℕ) :
    (∑ s ∈ (univ : Finset ι).powersetCard v, ∑ i ∈ s, ∑ j ∈ s, A i j) ≤
      (Fintype.card ι:ℝ)^(v-1)*(∑ i, A i i)+
      (if 2≤v then (Fintype.card ι:ℝ)^(v-2)*(∑ i, ∑ j, A i j) else 0) := by
  classical
  let S := (univ : Finset ι).powersetCard v
  let N := (Fintype.card ι:ℝ)
  let f (s : Finset ι) (i j : ι) := if ({i,j} : Finset ι) ⊆ s then A i j else 0
  have heq (s : Finset ι) : (∑ i∈s, ∑ j∈s, A i j) = ∑ i, ∑ j, f s i j := by
    symm
    apply (sum_subset (subset_univ s) (fun i _ hi => by simp [f,Finset.insert_subset_iff,hi])).symm.trans
    apply sum_congr rfl
    intro i hi
    simp [f,Finset.insert_subset_iff,hi]
  have hm (i j : ι) : (∑ s∈S, f s i j) = ((S.filter (({i,j}:Finset ι) ⊆ ·)).card:ℝ)*A i j := by
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
  have hs (i j : ι) : (∑ s∈S, f s i j) ≤
      (if j=i then N^(v-1)*A i i else 0) +
      (if 2≤v then N^(v-2)*A i j else 0) := by
    rw [hm]
    have hI := incidencia_fija ({i,j} : Finset ι) v
    by_cases hj : j=i
    · subst j
      simp only [pair_eq_singleton,card_singleton] at hI
      simp only [pair_eq_singleton]
      have ht : ((S.filter (({i}:Finset ι) ⊆ ·)).card:ℝ) ≤ N^(v-1) := by
        dsimp [N,S]; exact_mod_cast hI
      apply (mul_le_mul_of_nonneg_right ht (hA i i)).trans
      exact le_add_of_nonneg_right (by split; exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hA i i); exact le_rfl)
    · simp only [if_neg hj,zero_add]
      have hh : ({i,j} : Finset ι).card=2 := card_pair (Ne.symm hj)
      rw [hh] at hI
      split
      · exact mul_le_mul_of_nonneg_right (by dsimp [S,N]; exact_mod_cast hI) (hA i j)
      · rename_i hv
        have hz : S.filter (({i,j}:Finset ι) ⊆ ·)=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro s hs
          obtain ⟨hs,hsub⟩ := mem_filter.mp hs
          have := card_le_card hsub
          rw [hh,(mem_powersetCard.mp hs).2] at this
          omega
        rw [hz]; simp
  calc
    _ = ∑ i, ∑ j, ∑ s∈S, f s i j := by
      simp_rw [heq]
      rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
    _ ≤ _ := (sum_le_sum fun i _ => sum_le_sum fun j _ => hs i j).trans_eq (by
      by_cases hv : 2≤v <;> simp [hv,sum_add_distrib,mul_sum,N])

end Erdos725.Articulo2
