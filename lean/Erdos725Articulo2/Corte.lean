import Erdos725Articulo2.Soporte

open Finset Erdos725.Articulo1
open scoped BigOperators

namespace Erdos725.Articulo2

/-! Corte de un rectángulo latino ordenado en dos bloques consecutivos de filas
    [cuadrado.tex, 3–11]. -/

private theorem latino_al_unir {a b n : ℕ}
    (x : Fin a → Equiv.Perm (Fin n)) (y : Fin b → Equiv.Perm (Fin n)) :
    EsLatino (Fin.append x y) ↔
      EsLatino x ∧ EsLatino y ∧ ∀ r i, y r i ∉ Simbolos x i := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro r s hrs i
      simpa only [Fin.append_left] using
        h (Fin.castAdd b r) (Fin.castAdd b s) (fun e => hrs (Fin.castAdd_inj.mp e)) i
    · intro r s hrs i
      simpa only [Fin.append_right] using
        h (Fin.natAdd a r) (Fin.natAdd a s) (fun e => hrs ((Fin.natAdd_inj a).mp e)) i
    · intro r i hi
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hi
      have hne : Fin.castAdd b s ≠ Fin.natAdd a r := by
        intro e
        have he := congrArg Fin.val e
        change s.val = a + r.val at he
        omega
      exact h _ _ hne i (by simpa only [Fin.append_left, Fin.append_right] using hs)
  · rintro ⟨hx, hy, hdisj⟩ r s
    induction r using Fin.addCases <;> induction s using Fin.addCases
    · rename_i r s
      intro h i
      simpa only [Fin.append_left] using hx r s (fun e => h (congrArg (Fin.castAdd b) e)) i
    · rename_i r s
      intro _ i e
      apply hdisj s i
      exact Finset.mem_image.mpr ⟨r, mem_univ _, by simpa only [Fin.append_left, Fin.append_right] using e⟩
    · rename_i r s
      intro _ i e
      apply hdisj r i
      exact Finset.mem_image.mpr ⟨s, mem_univ _, by simpa only [Fin.append_left, Fin.append_right] using e.symm⟩
    · rename_i r s
      intro h i
      simpa only [Fin.append_right] using hy r s (fun e => h (congrArg (Fin.natAdd a) e)) i

private abbrev primeras {a b n : ℕ} (T : Fin (a+b) → Equiv.Perm (Fin n))
    (r : Fin a) : Equiv.Perm (Fin n) := T (Fin.castAdd b r)

private abbrev ultimas {a b n : ℕ} (T : Fin (a+b) → Equiv.Perm (Fin n))
    (r : Fin b) : Equiv.Perm (Fin n) := T (Fin.natAdd a r)

private theorem bloques_latinos {a b n : ℕ} {T : Fin (a+b) → Equiv.Perm (Fin n)}
    (hT : EsLatino T) :
    EsLatino (primeras T) ∧ EsLatino (ultimas T) ∧
      ∀ r i, ultimas T r i ∉ Simbolos (primeras T) i := by
  apply (latino_al_unir _ _).mp
  change EsLatino (Fin.append (fun r => T (Fin.castAdd b r)) (fun r => T (Fin.natAdd a r)))
  rwa [Fin.append_castAdd_natAdd]

/-- La primera y la segunda parte pueden elegirse independientemente una vez
    fijado el soporte de la primera parte. -/
private theorem card_fibra_corte (a b n : ℕ) (G : Soporte n) :
    ((Lat (a+b) n).filter (fun T => Simbolos (primeras T) = G)).card =
      realizaSoporte a G * evitaSoporte b G := by
  classical
  unfold realizaSoporte evitaSoporte
  rw [← Finset.card_product]
  refine Finset.card_bij' (fun T _ => (primeras T, ultimas T))
    (fun p _ => Fin.append p.1 p.2) ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hL, hG⟩ := mem_filter.mp hT
    obtain ⟨hx, hy, hdisj⟩ := bloques_latinos (mem_filter.mp hL).2
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, congrFun hG⟩,
       mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy⟩, hG ▸ hdisj⟩⟩
  · rintro ⟨x,y⟩ hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    obtain ⟨hx,hG⟩ := mem_filter.mp h1
    obtain ⟨hy,hdisj⟩ := mem_filter.mp h2
    have he : Simbolos x = G := funext hG
    have hlat := (latino_al_unir x y).mpr
      ⟨(mem_filter.mp hx).2, (mem_filter.mp hy).2, he ▸ hdisj⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlat⟩, ?_⟩
    have hfirst : primeras (Fin.append x y) = x := funext (Fin.append_left x y)
    exact (congrArg Simbolos hfirst).trans he
  · intro T _
    exact Fin.append_castAdd_natAdd
  · intro p _
    exact Prod.ext (funext (Fin.append_left p.1 p.2)) (funext (Fin.append_right p.1 p.2))

/-- Conteo por el soporte de las primeras `a` filas, incluidas las alturas nulas. -/
theorem suma_producto_corte (a b n : ℕ) :
    L (a+b) n = ∑ G ∈ soportesRegulares a n, realizaSoporte a G * evitaSoporte b G := by
  classical
  have hmap : (Lat (a+b) n : Set _).MapsTo
      (fun T : Fin (a+b) → Equiv.Perm (Fin n) => Simbolos (primeras (a := a) (b := b) T))
      (soportesRegulares a n : Set _) := by
    intro T hT
    exact simbolos_mem_soportesRegulares (bloques_latinos (mem_filter.mp hT).2).1
  calc
    L (a+b) n = ∑ G ∈ soportesRegulares a n,
        ((Lat (a+b) n).filter (fun T => Simbolos (primeras T) = G)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ = _ := Finset.sum_congr rfl fun G _ => card_fibra_corte a b n G

end Erdos725.Articulo2
