import Erdos725Articulo2.ProbabilidadCicloPuntosE
import Erdos725Articulo2.ParesOrdenadosE
import Erdos725Articulo2.LeyConfiguracionUniformeE

open Finset

namespace Erdos725.Articulo2

variable {a n : ℕ}

private theorem respuestasE (w : PuertosCuatroE a) (i j s t : Fin n) (π : BiyConfigE n a) :
    realizaPuertosE w i j s t π ↔
      π (i,w.1.1.1)=(s,w.2.1.1) ∧ π (i,w.1.1.2)=(t,w.2.2.1) ∧
      π (j,w.1.2.1)=(s,w.2.1.2) ∧ π (j,w.1.2.2)=(t,w.2.2.2) := by
  constructor
  · intro h; exact ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨h0,h1,h2,h3⟩ k; fin_cases k <;> assumption

private theorem soporte_iff_puertosE (π : BiyConfigE n a) {i j s t : Fin n} (hij : i≠j) (hst : s≠t) :
    (s∈soporteConfigE π i ∩ soporteConfigE π j ∧ t∈soporteConfigE π i ∩ soporteConfigE π j) ↔
      ∃ w∈opcionesPuertosE a, realizaPuertosE w i j s t π := by
  constructor
  · rintro ⟨hs,ht⟩
    obtain ⟨p,_,h0⟩ := mem_image.mp (mem_inter.mp hs).1
    obtain ⟨q,_,h1⟩ := mem_image.mp (mem_inter.mp ht).1
    obtain ⟨r,_,h2⟩ := mem_image.mp (mem_inter.mp hs).2
    obtain ⟨v,_,h3⟩ := mem_image.mp (mem_inter.mp ht).2
    let α := (π (i,p)).2; let β := (π (i,q)).2
    let γ := (π (j,r)).2; let δ := (π (j,v)).2
    let w : PuertosCuatroE a := (((p,q),(r,v)),((α,γ),(β,δ)))
    have g0 : π (i,p)=(s,α) := Prod.ext h0 rfl
    have g1 : π (i,q)=(t,β) := Prod.ext h1 rfl
    have g2 : π (j,r)=(s,γ) := Prod.ext h2 rfl
    have g3 : π (j,v)=(t,δ) := Prod.ext h3 rfl
    have hpq : p≠q := fun he => hst (h0.symm.trans (he ▸ h1))
    have hrv : r≠v := fun he => hst (h2.symm.trans (he ▸ h3))
    have hag : α≠γ := fun he => hij (congrArg Prod.fst (π.injective ((g0.trans (congrArg (fun b => (s,b)) he)).trans g2.symm)))
    have hbd : β≠δ := fun he => hij (congrArg Prod.fst (π.injective ((g1.trans (congrArg (fun b => (t,b)) he)).trans g3.symm)))
    refine ⟨w,?_,(respuestasE w i j s t π).mpr ⟨g0,g1,g2,g3⟩⟩
    simpa only [w,opcionesPuertosE,dosPuertosE,mem_product,mem_filter,mem_univ,true_and] using And.intro (And.intro hpq hrv) (And.intro hag hbd)
  · rintro ⟨w,_,hw⟩
    obtain ⟨h0,h1,h2,h3⟩ := (respuestasE w i j s t π).mp hw
    exact ⟨mem_inter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,congrArg Prod.fst h0⟩,mem_image.mpr ⟨_,mem_univ _,congrArg Prod.fst h2⟩⟩,
      mem_inter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,congrArg Prod.fst h1⟩,mem_image.mpr ⟨_,mem_univ _,congrArg Prod.fst h3⟩⟩⟩

private theorem puertos_unicosE (π : BiyConfigE n a) (hs : emparejamientoSimple π) {i j s t : Fin n} {w v : PuertosCuatroE a}
    (hw : realizaPuertosE w i j s t π) (hv : realizaPuertosE v i j s t π) : w=v := by
  obtain ⟨h0,h1,h2,h3⟩ := (respuestasE w i j s t π).mp hw
  obtain ⟨g0,g1,g2,g3⟩ := (respuestasE v i j s t π).mp hv
  have r0 := hs i ((congrArg Prod.fst h0).trans (congrArg Prod.fst g0).symm)
  have r1 := hs i ((congrArg Prod.fst h1).trans (congrArg Prod.fst g1).symm)
  have r2 := hs j ((congrArg Prod.fst h2).trans (congrArg Prod.fst g2).symm)
  have r3 := hs j ((congrArg Prod.fst h3).trans (congrArg Prod.fst g3).symm)
  rw [r0] at h0; rw [r1] at h1; rw [r2] at h2; rw [r3] at h3
  have s0 : w.2.1.1=v.2.1.1 := congrArg (fun x : PuntoConfigE n a => x.2) (h0.symm.trans g0)
  have s1 : w.2.2.1=v.2.2.1 := congrArg (fun x : PuntoConfigE n a => x.2) (h1.symm.trans g1)
  have s2 : w.2.1.2=v.2.1.2 := congrArg (fun x : PuntoConfigE n a => x.2) (h2.symm.trans g2)
  have s3 : w.2.2.2=v.2.2.2 := congrArg (fun x : PuntoConfigE n a => x.2) (h3.symm.trans g3)
  exact Prod.ext (Prod.ext (Prod.ext r0 r1) (Prod.ext r2 r3)) (Prod.ext (Prod.ext s0 s2) (Prod.ext s1 s3))

theorem suma_puertos_sitioE (π : BiyConfigE n a) (hπ : emparejamientoSimple π) {i j s t : Fin n} (hij : i≠j) (hst : s≠t) :
    (if s∈soporteConfigE π i ∩ soporteConfigE π j ∧ t∈soporteConfigE π i ∩ soporteConfigE π j then (1:ℝ) else 0)=
      ∑ w∈opcionesPuertosE a, if realizaPuertosE w i j s t π then 1 else 0 := by
  let F := (opcionesPuertosE a).filter (fun w => realizaPuertosE w i j s t π)
  rw [sum_boole]; change _=(F.card:ℝ)
  by_cases h : s∈soporteConfigE π i ∩ soporteConfigE π j ∧ t∈soporteConfigE π i ∩ soporteConfigE π j
  · obtain ⟨w,hw,hr⟩ := (soporte_iff_puertosE π hij hst).mp h
    have he : F={w} := eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hw,hr⟩,fun v hv => puertos_unicosE π hπ (mem_filter.mp hv).2 hr⟩
    simp [h,he]
  · have he : F=∅ := filter_eq_empty_iff.mpr (fun w hw hr => h ((soporte_iff_puertosE π hij hst).mpr ⟨w,hw,hr⟩))
    rw [if_neg h,he]; simp

theorem media_uniforme_como_puertosE :
    mediaUniforme (n:=n) a (fun G => (ciclosCuatro G:ℝ)) =
      ∑ p∈paresAscendentesE (univ : Finset (Fin n)), ∑ q∈paresAscendentesE univ, ∑ w∈opcionesPuertosE a,
        proporcion (univ.filter (realizaPuertosE w p.1 p.2 q.1 q.2)) (configuracionesSimplesE a n) := by
  classical
  rw [←media_config_simpleE]
  let P := paresAscendentesE (univ : Finset (Fin n))
  let B := opcionesPuertosE a
  let M := configuracionesSimplesE a n
  let f (p q : Fin n×Fin n) (w : PuertosCuatroE a) (π : BiyConfigE n a) : ℝ := if realizaPuertosE w p.1 p.2 q.1 q.2 π then 1 else 0
  have hc (π : BiyConfigE n a) (hπ : π∈M) : (ciclosCuatro (soporteConfigE π):ℝ)=∑ p∈P,∑ q∈P,∑ w∈B, f p q w π := by
    rw [cuenta_cuadrados_ordenadaE]
    apply sum_congr rfl; intro p hp; apply sum_congr rfl; intro q hq
    exact suma_puertos_sitioE π (mem_filter.mp hπ).2 (pertenece_par_ascendenteE.mp hp).2.ne (pertenece_par_ascendenteE.mp hq).2.ne
  have hm (p q : Fin n×Fin n) (w : PuertosCuatroE a) :
      (∑ π∈M, f p q w π)/(M.card:ℝ) = proporcion (univ.filter (realizaPuertosE w p.1 p.2 q.1 q.2)) M := by
    unfold proporcion
    simp only [f,sum_boole]
    have he : M.filter (realizaPuertosE w p.1 p.2 q.1 q.2) = (univ.filter (realizaPuertosE w p.1 p.2 q.1 q.2)) ∩ M := by
      ext π; simp [and_comm]
    rw [he]
  rw [sum_congr rfl hc,sum_comm (s:=M) (t:=P),sum_div]
  apply sum_congr rfl; intro p _
  rw [sum_comm (s:=M) (t:=P),sum_div]
  apply sum_congr rfl; intro q _
  rw [sum_comm (s:=M) (t:=B),sum_div]
  exact sum_congr rfl fun w _ => hm p q w

end Erdos725.Articulo2
