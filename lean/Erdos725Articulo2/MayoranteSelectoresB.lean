import Erdos725Articulo2.ModeloGammaB

open Finset Set Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

/-- Una cota en media válida para todas las elecciones s(R) da un único mayorante en la ventana. -/
theorem mayorante_de_selectores_B {m n : ℕ} (hmn : m≤n) {I : Set ℝ} (hi : I.Nonempty)
    (f : Rect m n→ℝ→ℝ) (hf : ∀ R s, s∈I → 0≤f R s) {C : ℝ}
    (h : ∀ s : Rect m n→ℝ, (∀ R, s R∈I) → mediaRect (fun R => f R (s R))≤C) :
    ∃ d : Rect m n→ℝ, (∀ R, 0≤d R) ∧ (∀ R s, s∈I → f R s≤d R) ∧ mediaRect d≤2*C := by
  classical
  let A (R : Rect m n) := f R '' I
  have hA (R : Rect m n) : (A R).Nonempty := hi.image _
  have hL : (0:ℝ)<L m n := by exact_mod_cast L_pos m n hmn
  have hb (R : Rect m n) : BddAbove (A R) := by
    refine ⟨C*L m n,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    have hh := h (fun _ => s) (fun _ => hs)
    exact (single_le_sum (fun x _ => hf x s hs) (mem_univ R)).trans ((div_le_iff₀ hL).mp hh)
  let d (R : Rect m n) := sSup (A R)
  have hfd (R : Rect m n) (s : ℝ) (hs : s∈I) : f R s≤d R := le_csSup (hb R) ⟨s,hs,rfl⟩
  obtain ⟨v,hv⟩ := hi
  have hd (R : Rect m n) : 0≤d R := (hf R v hv).trans (hfd R v hv)
  have hs (R : Rect m n) : ∃ s ∈ I, d R≤2*f R s := by
    by_cases hp : 0<d R
    · obtain ⟨_,⟨s,hs,rfl⟩,h'⟩ := exists_lt_of_lt_csSup (hA R) (show d R/2 < d R by linarith)
      exact ⟨s,hs,by linarith⟩
    · exact ⟨v,hv,by linarith [hf R v hv]⟩
  choose s hs hp using hs
  refine ⟨d,hd,hfd,?_⟩
  have hh := mediaRect_monoF2 hp
  rw [mediaRect_escalarF2] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (h s hs) (by norm_num))

end Erdos725.Articulo2

