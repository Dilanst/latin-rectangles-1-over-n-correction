import Erdos725Articulo2.ContraccionEtiquetasLibres

open Finset

namespace Erdos725.Articulo2

private theorem suma_funciones_sucesor {ι : Type*} [Fintype ι] {v : ℕ} (F : (Fin (v+1)→ι)→ℝ) :
    (∑ f, F f)=∑ a, ∑ f : Fin v→ι, F (Fin.cons a f) := by
  rw [←(Fin.consEquiv (fun _ : Fin (v+1) => ι)).sum_comp F,Fintype.sum_prod_type]
  rfl

theorem suma_funciones_3 {ι : Type*} [Fintype ι] (F : ι→ι→ι→ℝ) :
    (∑ f : Fin 3→ι, F (f 0) (f 1) (f 2))=suma3Lineas F := by
  unfold suma3Lineas
  rw [suma_funciones_sucesor]
  apply sum_congr rfl
  intro a _
  rw [suma_funciones_sucesor]
  apply sum_congr rfl
  intro b _
  rw [suma_funciones_sucesor]
  apply sum_congr rfl
  intro c _
  change (∑ _ : Fin 0→ι, F a b c)=F a b c
  simp

theorem suma_funciones_4 {ι : Type*} [Fintype ι] (F : ι→ι→ι→ι→ℝ) :
    (∑ f : Fin 4→ι, F (f 0) (f 1) (f 2) (f 3))=suma4Lineas F := by
  unfold suma4Lineas
  rw [suma_funciones_sucesor]
  apply sum_congr rfl
  intro a _
  rw [suma_funciones_sucesor]
  apply sum_congr rfl
  intro b _
  rw [suma_funciones_sucesor]
  apply sum_congr rfl
  intro c _
  rw [suma_funciones_sucesor]
  apply sum_congr rfl
  intro d _
  change (∑ _ : Fin 0→ι, F a b c d)=F a b c d
  simp

/-- La suma sobre cuatro líneas es invariante por cualquier permutación de sus posiciones. -/
theorem permuta_suma_cuatro {ι : Type*} [Fintype ι] (F : ι→ι→ι→ι→ℝ)
    (p : Fin 4→Fin 4) (hp : Function.Bijective p) :
    (∑ f : Fin 4→ι, F (f (p 0)) (f (p 1)) (f (p 2)) (f (p 3)))=suma4Lineas F := by
  rw [←suma_funciones_4]
  exact ((Equiv.ofBijective p hp).symm.arrowCongr (Equiv.refl ι)).sum_comp
    (fun f : Fin 4→ι => F (f 0) (f 1) (f 2) (f 3))

end Erdos725.Articulo2

