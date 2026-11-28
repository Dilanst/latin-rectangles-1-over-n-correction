import Erdos725Articulo2.OrdenMonomios

open Finset

namespace Erdos725.Articulo2

abbrev CotaNumero (x y K B : ℝ) (p : ℕ) :=
  CotaRetenida (Function.Embedding.refl Unit) (fun _ => x) (fun _ => y) K B p

structure CardinalesA17 (K : ℝ) (ι κ : Type) [Fintype ι] [Fintype κ] : Prop where
  izquierdo : (Fintype.card ι:ℝ) ≤ 2*K
  derecho : (Fintype.card κ:ℝ) ≤ 2*K
  perdida : (Fintype.card ι:ℝ)-(Fintype.card κ:ℝ) ≤ 4

namespace CotaRetenida

theorem ampliar {ι κ : Type*} {f : κ ↪ ι} {X : ι → ℝ} {Y : κ → ℝ}
    {K B C : ℝ} {p : ℕ} (h : CotaRetenida f X Y K B p) (hK : 0 ≤ K) (hC : B ≤ C) :
    CotaRetenida f X Y K C p := by
  have hh (q : ℕ) : B/K^q ≤ C/K^q := div_le_div_of_nonneg_right hC (pow_nonneg hK q)
  exact ⟨fun i => (h.padre i).trans (hh _),fun j => (h.hijo j).trans (hh _),fun j => (h.retenida j).trans (hh _)⟩

theorem suma_una {ι κ : Type} [Fintype ι] [Fintype κ] {f : κ ↪ ι}
    {X : ι → ℝ} {Y : κ → ℝ} {K B : ℝ} {p : ℕ} (h : CotaRetenida f X Y K B (p+1))
    (hK : 0 < K) (hB : 0 ≤ B) (hcard : CardinalesA17 K ι κ) :
    CotaNumero (∑ i, X i) (∑ j, Y j) K (6*B) p :=
  sumar f X Y hK hB hcard.izquierdo hcard.derecho hcard.perdida h

theorem suma_dos {ι κ τ μ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype μ]
    {f : κ ↪ ι} {g : μ ↪ τ} {X : ι × τ → ℝ} {Y : κ × μ → ℝ} {K B : ℝ} {p : ℕ}
    (h : CotaRetenida (f.prodMap g) X Y K B (p+2)) (hK : 0 < K) (hB : 0 ≤ B)
    (hcard : CardinalesA17 K ι κ) (hcard' : CardinalesA17 K τ μ) :
    CotaNumero (∑ i, ∑ j, X (i,j)) (∑ i, ∑ j, Y (i,j)) K (6*(6*B)) p :=
  (contraer g f X Y hK hB hcard'.izquierdo hcard'.derecho hcard'.perdida h).suma_una hK
    (by positivity) hcard

end CotaRetenida
end Erdos725.Articulo2
