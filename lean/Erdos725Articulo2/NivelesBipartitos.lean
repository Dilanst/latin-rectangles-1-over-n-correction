import Erdos725Articulo2.PrimerDefectoArbol

open Finset
namespace Erdos725.Articulo2
namespace GrafoAristas

variable {V : Type*} [Fintype V] [DecidableEq V]

def SinTriangulos (G : GrafoAristas V) : Prop :=
  ∀ v w, w ∈ G.vecinos v → ∀ y, y ∈ G.vecinos w → v ∉ G.vecinos y

theorem no_es_vecino (G : GrafoAristas V) (v : V) : v ∉ G.vecinos v :=
  fun h => ((G.vecinos_iff _ _).mp h).1 rfl

theorem iniciales (G : GrafoAristas V) (v : V) :
    G.vecinos v ∩ univ.erase v=G.vecinos v := by
  ext t
  simp only [mem_inter,mem_erase,mem_univ,and_true,and_iff_left_iff_imp]
  exact fun ht => ((G.vecinos_iff _ _).mp ht).1

theorem siguientes (G : GrafoAristas V) (v w : V) :
    G.vecinos w ∩ (univ.erase v).erase w=(G.vecinos w).erase v := by
  ext t
  simp only [mem_inter,mem_erase,mem_univ,and_true]
  have hne (h : t ∈ G.vecinos w) := ((G.vecinos_iff _ _).mp h).1
  tauto

theorem terceros (G : GrafoAristas V) (hg : G.SinTriangulos) (v w y : V)
    (hw : w ∈ G.vecinos v) (hy : y ∈ G.vecinos w) :
    G.vecinos y ∩ ((univ.erase v).erase w).erase y=(G.vecinos y).erase w := by
  ext t
  simp only [mem_inter,mem_erase,mem_univ,and_true]
  have hne (h : t ∈ G.vecinos y) := ((G.vecinos_iff _ _).mp h).1
  have hn (h : t ∈ G.vecinos y) : t≠v := fun htv => hg v w hw y hy (htv ▸ h)
  tauto

theorem cuartos (G : GrafoAristas V) (hg : G.SinTriangulos) (v w y z : V)
    (hy : y ∈ G.vecinos w) (hz : z ∈ G.vecinos y) :
    G.vecinos z ∩ (((univ.erase v).erase w).erase y).erase z=((G.vecinos z).erase y).erase v := by
  ext t
  simp only [mem_inter,mem_erase,mem_univ,and_true]
  have hne (h : t ∈ G.vecinos z) := ((G.vecinos_iff _ _).mp h).1
  have hn (h : t ∈ G.vecinos z) : t≠w := fun htw => hg w y hy z hz (htw ▸ h)
  tauto

theorem tres_niveles_completos (G : GrafoAristas V) {a : ℕ} (hd : ∀ v, (G.vecinos v).card=a)
    (hg : G.SinTriangulos) (v : V) : G.nivelesCompletos a 3 univ v a := by
  rw [nivelesCompletos,G.iniciales]
  refine ⟨hd _,?_⟩
  intro w hw
  rw [nivelesCompletos,G.siguientes,card_erase_of_mem (G.simetria hw),hd]
  refine ⟨rfl,?_⟩
  intro y hy
  rw [nivelesCompletos,G.terceros hg v w y hw (mem_of_mem_erase hy),
    card_erase_of_mem (G.simetria (mem_of_mem_erase hy)),hd]
  exact ⟨rfl,fun _ _ => trivial⟩

/-- Cuadriláteros con raíz v y sentido de recorrido distinguido. -/
def cuadrilateros (G : GrafoAristas V) (v : V) : ℕ :=
  ∑ w ∈ G.vecinos v, ∑ y ∈ (G.vecinos w).erase v, ∑ z ∈ (G.vecinos y).erase w,
    if v ∈ G.vecinos z then 1 else 0

theorem faltas_cuatro (G : GrafoAristas V) {a : ℕ} (ha : 2≤a)
    (hd : ∀ v, (G.vecinos v).card=a) (hg : G.SinTriangulos) (v : V) :
    G.faltasNivel a 4 univ v a = G.cuadrilateros v := by
  rw [faltasNivel,G.iniciales,cuadrilateros]
  apply sum_congr rfl
  intro w hw
  rw [faltasNivel,G.siguientes]
  apply sum_congr rfl
  intro y hy
  rw [faltasNivel,G.terceros hg v w y hw (mem_of_mem_erase hy)]
  apply sum_congr rfl
  intro z hz
  rw [faltasNivel,G.cuartos hg v w y z (mem_of_mem_erase hy) (mem_of_mem_erase hz)]
  have hh := card_erase_of_mem (G.simetria (mem_of_mem_erase hz))
  rw [hd] at hh
  by_cases hv : v ∈ G.vecinos z
  · have hv' : v ∈ (G.vecinos z).erase y := mem_erase.mpr ⟨(mem_erase.mp hy).1.symm,hv⟩
    rw [if_pos hv,card_erase_of_mem hv',hh]
    omega
  · rw [if_neg hv,erase_eq_of_notMem (fun he => hv (mem_of_mem_erase he)),hh,Nat.sub_self]

end GrafoAristas

theorem soporte_sin_triangulos {n : ℕ} (G : Soporte n) : (grafoSoporte G).SinTriangulos := by
  rintro (i|s) (j|t) hw (k|u) hy <;> simp_all [vecinos_columna,vecinos_simbolo]

theorem potencias_tres_primeras {a n : ℕ} (ha : 2≤a) {G : Soporte n} (hG : G ∈ soportesRegulares a n)
    {r : ℕ} (hr : r≤3) : ((raicesMu G).map (fun θ => θ^r)).sum = (n:ℝ)*paseosArbol a (2*r) 0 := by
  let H := grafoSoporte G
  have he (v : VerticeSoporte n) : H.vueltasRaiz r univ v=paseosArbol a (2*r) 0 := by
    rw [← vueltasRegulares_eq_paseosArbol]
    exact H.vueltas_completas a r _ _ _ (H.nivelesCompletos_mono hr
      (H.tres_niveles_completos (grados_grafo_soporte hG) (soporte_sin_triangulos G) v))
  rw [godsil_soporte ha hG]
  simp only [show ∀ v : VerticeSoporte n, (grafoSoporte G).vueltasRaiz r univ v=paseosArbol a (2*r) 0 from he,
    sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
  ring

theorem cuarto_orden_con_raiz {a n : ℕ} (ha : 2≤a) {G : Soporte n} (hG : G ∈ soportesRegulares a n)
    (v : VerticeSoporte n) : (grafoSoporte G).vueltasRaiz 4 univ v+(grafoSoporte G).cuadrilateros v=
      paseosArbol a 8 0 := by
  let H := grafoSoporte G
  have hd := grados_grafo_soporte hG
  have hg := soporte_sin_triangulos G
  have h := H.primer_defecto (fun u => (hd u).le) 3 univ v a (by rw [H.iniciales,hd])
    (H.tres_niveles_completos hd hg v)
  rw [H.faltas_cuatro ha hd hg,vueltasRegulares_eq_paseosArbol] at h
  exact h

end Erdos725.Articulo2
