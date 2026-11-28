import Erdos725Articulo2.CuatroAristasLatinasE
import Erdos725Articulo2.ParesOrdenadosE

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

variable {a n : ℕ}

private theorem color_unico (R : Fin a→Equiv.Perm (Fin n)) (hR : EsLatino R) (i j s t : Fin n) {p q : ColoresCuatroE a}
    (hp : realizaCicloE p i j s t R) (hq : realizaCicloE q i j s t R) : p=q := by
  have hinj (x : Fin n) : Function.Injective (fun b : Fin a => R b x) :=
    fun b d he => by by_contra h; exact (hR b d h x he).elim
  obtain ⟨h0,h1,h2,h3⟩ := hp; obtain ⟨g0,g1,g2,g3⟩ := hq
  exact Prod.ext (Prod.ext (hinj i (h0.trans g0.symm)) (hinj i (h1.trans g1.symm)))
    (Prod.ext (hinj j (h2.trans g2.symm)) (hinj j (h3.trans g3.symm)))

private theorem soporte_iff_color (R : Fin a→Equiv.Perm (Fin n)) {i j s t : Fin n}
    (hij : i≠j) (hst : s≠t) :
    (s∈Simbolos R i ∩ Simbolos R j ∧ t∈Simbolos R i ∩ Simbolos R j) ↔
      ∃ p∈coloresPropiosCuatroE a, realizaCicloE p i j s t R := by
  constructor
  · rintro ⟨hs,ht⟩
    obtain ⟨p,_,h0⟩ := mem_image.mp (mem_inter.mp hs).1
    obtain ⟨q,_,h1⟩ := mem_image.mp (mem_inter.mp ht).1
    obtain ⟨r,_,h2⟩ := mem_image.mp (mem_inter.mp hs).2
    obtain ⟨v,_,h3⟩ := mem_image.mp (mem_inter.mp ht).2
    refine ⟨((p,q),(r,v)),mem_filter.mpr ⟨mem_univ _,?_⟩,h0,h1,h2,h3⟩
    change p≠q ∧ p≠r ∧ q≠v ∧ r≠v
    exact ⟨fun h => by subst q; exact hst (h0.symm.trans h1),
      fun h => by subst r; exact hij ((R p).injective (h0.trans h2.symm)),
      fun h => by subst v; exact hij ((R q).injective (h1.trans h3.symm)),
      fun h => by subst v; exact hst (h2.symm.trans h3)⟩
  · rintro ⟨p,_,h0,h1,h2,h3⟩
    exact ⟨mem_inter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,h0⟩,mem_image.mpr ⟨_,mem_univ _,h2⟩⟩,
      mem_inter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,h1⟩,mem_image.mpr ⟨_,mem_univ _,h3⟩⟩⟩

theorem suma_color_sitioE (R : Fin a→Equiv.Perm (Fin n)) (hR : EsLatino R)
    {i j s t : Fin n} (hij : i≠j) (hst : s≠t) :
    (if s∈Simbolos R i ∩ Simbolos R j ∧ t∈Simbolos R i ∩ Simbolos R j then (1:ℝ) else 0) =
      ∑ p∈coloresPropiosCuatroE a, if realizaCicloE p i j s t R then 1 else 0 := by
  let F := (coloresPropiosCuatroE a).filter (fun p => realizaCicloE p i j s t R)
  rw [sum_boole]
  change _=(F.card:ℝ)
  by_cases h : s∈Simbolos R i ∩ Simbolos R j ∧ t∈Simbolos R i ∩ Simbolos R j
  · obtain ⟨p,hp,hr⟩ := (soporte_iff_color R hij hst).mp h
    have he : F={p} := eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hp,hr⟩,
      fun q hq => color_unico R hR i j s t (mem_filter.mp hq).2 hr⟩
    simp [h,he]
  · have he : F=∅ := filter_eq_empty_iff.mpr (fun p hp hr => h ((soporte_iff_color R hij hst).mpr ⟨p,hp,hr⟩))
    rw [if_neg h,he]; simp

/-- La media latina de los ciclos es la suma de las probabilidades físicas de las prescripciones
de cuatro aristas, cada una contada con la coloración etiquetada que induce el rectángulo. -/
theorem media_latina_como_coloresE :
    mediaLatina (n:=n) a (fun G => (ciclosCuatro G:ℝ)) =
      ∑ p∈paresAscendentesE (univ : Finset (Fin n)), ∑ q∈paresAscendentesE univ, ∑ b∈coloresPropiosCuatroE a,
        proporcion (univ.filter (realizaCicloE b p.1 p.2 q.1 q.2)) (Lat a n) := by
  rw [mediaLatina_eq_media_rectangulos]
  let P := paresAscendentesE (univ : Finset (Fin n))
  let B := coloresPropiosCuatroE a
  let f (p q : Fin n×Fin n) (b : ColoresCuatroE a) (R : Fin a→Equiv.Perm (Fin n)) : ℝ :=
    if realizaCicloE b p.1 p.2 q.1 q.2 R then 1 else 0
  have hc (R : Fin a→Equiv.Perm (Fin n)) (hR : R∈Lat a n) :
      (ciclosCuatro (Simbolos R):ℝ)=∑ p∈P,∑ q∈P,∑ b∈B, f p q b R := by
    rw [cuenta_cuadrados_ordenadaE]
    apply sum_congr rfl; intro p hp; apply sum_congr rfl; intro q hq
    exact suma_color_sitioE R (mem_filter.mp hR).2 (pertenece_par_ascendenteE.mp hp).2.ne (pertenece_par_ascendenteE.mp hq).2.ne
  have hm (p q : Fin n×Fin n) (b : ColoresCuatroE a) :
      (∑ R∈Lat a n, f p q b R)/(L a n:ℝ) = proporcion (univ.filter (realizaCicloE b p.1 p.2 q.1 q.2)) (Lat a n) := by
    unfold proporcion
    simp only [f,sum_boole]
    have heq : (Lat a n).filter (realizaCicloE b p.1 p.2 q.1 q.2) = (univ.filter (realizaCicloE b p.1 p.2 q.1 q.2)) ∩ Lat a n := by
      ext R; simp [and_comm]
    rw [heq]; rfl
  unfold mediaLat
  rw [sum_congr rfl hc,sum_comm (s:=Lat a n) (t:=P),sum_div]
  apply sum_congr rfl; intro p _
  rw [sum_comm (s:=Lat a n) (t:=P),sum_div]
  apply sum_congr rfl; intro q _
  rw [sum_comm (s:=Lat a n) (t:=B),sum_div]
  exact sum_congr rfl fun b _ => hm p q b

end Erdos725.Articulo2
