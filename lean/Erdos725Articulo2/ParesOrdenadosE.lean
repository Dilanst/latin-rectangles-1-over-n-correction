import Erdos725Articulo2.Cuadrado

open Finset

namespace Erdos725.Articulo2

variable {n : ℕ}

def paresAscendentesE (S : Finset (Fin n)) := (S×ˢS).filter (fun p => p.1<p.2)

theorem pertenece_par_ascendenteE {S : Finset (Fin n)} {w : Fin n×Fin n} :
    w∈paresAscendentesE S ↔ (w.1∈S ∧ w.2∈S) ∧ w.1<w.2 := by simp [paresAscendentesE]

theorem card_pares_ascendentesE (S : Finset (Fin n)) : (paresAscendentesE S).card=S.card.choose 2 := by
  rw [←card_powersetCard 2 S]
  apply card_bij (fun w _ => {w.1,w.2})
  · intro w hw
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := pertenece_par_ascendenteE.mp hw
    exact mem_powersetCard.mpr ⟨by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact h₁
      · obtain rfl := mem_singleton.mp hx; exact h₂,by simp [h₃.ne]⟩
  · intro w hw z hz he
    have h := (pertenece_par_ascendenteE.mp hw).2
    have g := (pertenece_par_ascendenteE.mp hz).2
    have h1 : w.1=z.1 ∨ w.1=z.2 := by
      have hh : w.1∈({w.1,w.2}:Finset (Fin n)) := mem_insert_self ..
      rw [he] at hh; simpa only [mem_insert,mem_singleton] using hh
    have h2 : w.2=z.1 ∨ w.2=z.2 := by
      have hh : w.2∈({w.1,w.2}:Finset (Fin n)) := mem_insert_of_mem (mem_singleton_self _)
      rw [he] at hh; simpa only [mem_insert,mem_singleton] using hh
    apply Prod.ext <;> omega
  · intro T hT
    obtain ⟨hTS,hT2⟩ := mem_powersetCard.mp hT
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hT2
    have h1 : x∈S := hTS (mem_insert_self ..)
    have h2 : y∈S := hTS (mem_insert_of_mem (mem_singleton_self _))
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨(x,y),pertenece_par_ascendenteE.mpr ⟨⟨h1,h2⟩,h⟩,rfl⟩
    · exact ⟨(y,x),pertenece_par_ascendenteE.mpr ⟨⟨h2,h1⟩,h⟩,pair_comm ..⟩

theorem cuenta_cuadrados_ordenadaE (G : Soporte n) :
    (ciclosCuatro G:ℝ)=∑ p∈paresAscendentesE univ, ∑ q∈paresAscendentesE univ,
      (if q.1∈G p.1 ∩ G p.2 ∧ q.2∈G p.1 ∩ G p.2 then (1:ℝ) else 0) := by
  have hf (S : Finset (Fin n)) : ((paresAscendentesE univ).filter (fun q => q.1∈S ∧ q.2∈S))=paresAscendentesE S := by
    ext p; simp [paresAscendentesE,and_comm]
  have he (S : Finset (Fin n)) : (∑ q∈paresAscendentesE univ, (if q.1∈S ∧ q.2∈S then (1:ℝ) else 0))=S.card.choose 2 := by
    simp only [sum_boole,hf,card_pares_ascendentesE]
  simp only [he,ciclosCuatro,Nat.cast_sum]
  simp only [paresAscendentesE,sum_filter,sum_product]

end Erdos725.Articulo2
