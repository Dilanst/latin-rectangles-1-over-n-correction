import Erdos725Articulo2.EnergiaRegresionF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

private def recodifica (e : Equiv.Perm (Fin n)) : Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun p := e.trans p
  invFun p := e.symm.trans p
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp

theorem defecto_permuta_columnasF2 (e : Equiv.Perm (Fin n)) (r : Fin (m+1))
    (R : Rect (m+1) n) (i t : Fin n) :
    defectoCasillaF2 (borrar r (permutarColumnas e R)) i t = defectoCasillaF2 (borrar r R) (e i) t := by
  let T := borrar r (permutarColumnas e R)
  let S := borrar r R
  have hM (a b : Fin n) : Residual T a b ↔ Residual S (e a) b := Iff.rfl
  have hP (p : Equiv.Perm (Fin n)) : recodifica e p ∈ Emparejamientos (Residual T) ↔
        p ∈ Emparejamientos (Residual S) := by
    simp only [Emparejamientos,mem_filter,mem_univ,true_and,hM]
    change (∀ a, Residual S (e a) (p (e a))) ↔ _
    constructor
    · intro hy a
      obtain ⟨v,rfl⟩ := e.surjective a
      exact hy v
    · exact fun hy a => hy (e a)
  let P := Emparejamientos (Residual S)
  let Q := Emparejamientos (Residual T)
  have hmaps : P.map (recodifica e).toEmbedding=Q := by
    ext p; obtain ⟨y,rfl⟩ := (recodifica e).surjective p
    rw [mem_map_equiv,Equiv.symm_apply_apply]
    exact (hP y).symm
  have hmaps' : (P.filter fun p => p (e i)=t).map (recodifica e).toEmbedding =
      Q.filter fun p => p i=t := by
    ext p; obtain ⟨y,rfl⟩ := (recodifica e).surjective p
    simp only [mem_map_equiv,Equiv.symm_apply_apply,mem_filter]
    exact and_congr_left' (hP y).symm
  have hh : P.card=Q.card := (card_map ..).symm.trans (congrArg card hmaps)
  have hh' : (P.filter fun p => p (e i)=t).card = (Q.filter fun p => p i=t).card :=
    (card_map ..).symm.trans (congrArg card hmaps')
  change (if Residual T i t then ((n:ℝ)-m)*(((Q.filter (fun p => p i=t)).card:ℝ)/(Q.card:ℝ))-1 else 0) =
    (if Residual S (e i) t then ((n:ℝ)-m)*(((P.filter (fun p => p (e i)=t)).card:ℝ)/(P.card:ℝ))-1 else 0)
  rw [← hh',← hh]
  simp only [hM]

/-- Cada fila fija recibe en media la misma fracción de la energía total, también después del borrado. -/
theorem media_energia_fila_simetricaF2 (r : Fin (m+1)) (i : Fin n) :
    (n:ℝ)*mediaRect (fun R => ∑ t, (defectoCasillaF2 (borrar r R) i t)^2) =
      mediaRect (fun R : Rect (m+1) n => energiaCasillasF2 (borrar r R)) := by
  let f (a : Fin n) (R : Rect (m+1) n) := ∑ t, (defectoCasillaF2 (borrar r R) a t)^2
  have h (a : Fin n) : mediaRect (f i)=mediaRect (f a) := by
    let e := Equiv.swap i a
    have hh := Equiv.sum_comp (permutarColumnas e (m:=m+1)) (f i)
    have he : e i=a := Equiv.swap_apply_left _ _
    have heq (R : Rect (m+1) n) : f i (permutarColumnas e R) = f a R := by
      simp only [f,defecto_permuta_columnasF2,he]
    simp only [heq] at hh
    unfold mediaRect; rw [hh]
  change (n:ℝ)*mediaRect (f i)=_
  rw [show (n:ℝ)*mediaRect (f i) = ∑ _a : Fin n, mediaRect (f i) by simp]
  rw [sum_congr rfl (fun a _ => h a)]
  simp only [mediaRect,← sum_div]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun R _ => (Fintype.sum_prod_type
    (fun e : Fin n × Fin n => (defectoCasillaF2 (borrar r R) e.1 e.2)^2)).symm

end Erdos725.Articulo2
