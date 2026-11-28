import Erdos725Articulo2.FamiliasMarcadasE

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

variable {a n : ℕ}

/-- Coincidencias posibles en las dos columnas afectadas, antes y después del intercambio. -/
def choquesIntercambioE (σ : Fin a → Equiv.Perm (Fin n)) (r b : Fin a) (u z : Fin n) : ℝ :=
  if b=r then 0 else
    (if σ r u=σ b u then 1 else 0)+(if σ r z=σ b z then 1 else 0)+
    (if σ r z=σ b u then 1 else 0)+(if σ b z=σ r u then 1 else 0)

private theorem latino_sin_choques {σ : Fin a → Equiv.Perm (Fin n)} {r : Fin a} {u z : Fin n}
    (hs : ∀ b, b≠r → ∀ i∈({u,z} : Finset (Fin n)), ∀ j∈({u,z} : Finset (Fin n)), σ r i≠σ b j) :
    EsLatino (Function.update σ r ((Equiv.swap u z).trans (σ r))) ↔ EsLatino σ := by
  let τ := Function.update σ r ((Equiv.swap u z).trans (σ r))
  have hs' (i : Fin n) (hi : i∈({u,z} : Finset (Fin n))) : Equiv.swap u z i ∈ ({u,z} : Finset (Fin n)) := by
    rcases mem_insert.mp hi with rfl | h
    · simp
    · obtain rfl := mem_singleton.mp h; simp
  have hp (b : Fin a) (hb : b≠r) (x : Fin n) : (τ r x=τ b x) ↔ (σ r x=σ b x) := by
    simp only [τ,Function.update_self,Function.update_of_ne hb,Equiv.trans_apply]
    by_cases hx : x∈({u,z} : Finset (Fin n))
    · simp only [hs b hb _ (hs' x hx) _ hx,hs b hb _ hx _ hx]
    · have hxu : x≠u := fun he => hx (he ▸ mem_insert_self ..)
      have hxz : x≠z := fun he => hx (he ▸ mem_insert_of_mem (mem_singleton_self _))
      rw [Equiv.swap_apply_of_ne_of_ne hxu hxz]
  have hall (i j : Fin a) (hij : i≠j) (x : Fin n) : (τ i x=τ j x) ↔ (σ i x=σ j x) := by
    by_cases hi : i=r
    · subst i; exact hp j hij.symm x
    by_cases hj : j=r
    · subst j; simpa only [eq_comm] using hp i hi x
    simp only [τ,Function.update_of_ne hi,Function.update_of_ne hj]
  exact ⟨fun h i j hij x he => h i j hij x ((hall i j hij x).mpr he),
    fun h i j hij x he => h i j hij x ((hall i j hij x).mp he)⟩

theorem diferencia_latina_por_choquesE (σ : Fin a → Equiv.Perm (Fin n)) (r : Fin a) (u z : Fin n) :
    |(if EsLatino (Function.update σ r ((Equiv.swap u z).trans (σ r))) then (1:ℝ) else 0) -
      (if EsLatino σ then 1 else 0)| ≤ ∑ b, choquesIntercambioE σ r b u z := by
  classical
  have hpos (b : Fin a) : 0 ≤ choquesIntercambioE σ r b u z := by
    unfold choquesIntercambioE; split_ifs <;> norm_num
  by_cases hs : ∀ b, b≠r → ∀ i∈({u,z} : Finset (Fin n)), ∀ j∈({u,z} : Finset (Fin n)), σ r i≠σ b j
  · rw [if_congr (latino_sin_choques hs) rfl rfl,sub_self,abs_zero]
    exact sum_nonneg (fun b _ => hpos b)
  · push_neg at hs
    obtain ⟨b,hb,i,hi,j,hj,he⟩ := hs
    have hm : 1 ≤ choquesIntercambioE σ r b u z := by
      simp only [choquesIntercambioE,if_neg hb]
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> split_ifs <;> simp_all <;> norm_num
    have hle : (1:ℝ) ≤ ∑ j, choquesIntercambioE σ r j u z :=
      hm.trans (single_le_sum (f:=fun j => choquesIntercambioE σ r j u z) (fun j _ => hpos j) (mem_univ b))
    apply le_trans _ hle
    split_ifs <;> norm_num

theorem probabilidad_choque_compatibleE (S : Fin a→Finset (Fin n)) (ρ : Fin a→Equiv.Perm (Fin n))
    (hs : compatiblesFilasE S ρ) (hc : ∀ r, (S r).card ≤ 4) (hn : 4<n)
    {r b : Fin a} (hrb : r≠b) (x : Fin n) :
    promedioFinE (fun T : FamiliaMarcadaE S ρ => if (T r).val x=(T b).val x then (1:ℝ) else 0) ≤ 1/((n-4:ℕ):ℝ) := by
  have hd (i : Fin a) : 1/((n-(S i).card:ℕ):ℝ) ≤ 1/((n-4:ℕ):ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast (show 0<n-4 by omega))
      (by exact_mod_cast (show n-4 ≤ n-(S i).card by have := hc i; omega))
  by_cases hr : x∈S r
  · by_cases hb : x∈S b
    · have hpoint (T : FamiliaMarcadaE S ρ) : (T r).val x≠(T b).val x := by
        rw [(mem_filter.mp (T r).property).2 x hr,(mem_filter.mp (T b).property).2 x hb]
        exact hs r b hrb x hr hb
      simp only [hpoint,if_false,promedio_constE]
      positivity
    · simpa only [eq_comm] using (probabilidad_coincidenciaE S ρ hrb.symm x hb).trans (hd b)
  · exact (probabilidad_coincidenciaE S ρ hrb x hr).trans (hd r)

end Erdos725.Articulo2
