import Erdos725Articulo2.ContraccionesCuatroLineas
import Erdos725Articulo2.DosVerticesMixtos

open Finset Matrix Erdos725.Articulo1.Diagramas
open private enumTipo from Erdos725Articulo1.GradosSoporte
open private patas_en_soporte from Erdos725Articulo2.DosVerticesMixtos

namespace Erdos725.Articulo2

private def tipo433 (i : Fin 3) : Composition 4 :=
  ![tipoCuatroTresTres,tipoTresCuatroTres,tipoTresTresCuatro] i

private theorem largo433 (i : Fin 3) : (tipo433 i).length=3 := by fin_cases i <;> rfl

private theorem bloque433 (i j : Fin 3) :
    (tipo433 i).blocksFun (Fin.cast (largo433 i).symm j)+2=(if j=i then 4 else 3) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem termino433 {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) (hs : Vᵀ=V)
    (d : ι→ℕ) (f : Fin 3 ↪ ι) (h0 : d (f 0)=4) (h1 : d (f 1)=3) (h2 : d (f 2)=3)
    (hz : ∀ i∉univ.map f,d i=0) :
    pesoGrados d*wick V 5 (patasGrados d)=(-1/36)*polWick4330 V (f 0) (f 1) (f 2) (f 2) := by
  have hp : pesoGrados d = -1/36 := by
    have he := prod_subset (f:=fun i => phi (d i)) (s₁:=univ.map f) (s₂:=univ) (subset_univ _)
      (fun i _ hi => by change phi (d i)=1; rw [hz i hi]; exact primeros_phi.1)
    unfold pesoGrados
    rw [←he,prod_map]
    change ((∏ i : Fin 3, phi (d (f i)) : ℚ):ℝ)=_
    norm_num [Fin.prod_univ_three,h0,h1,h2,primeros_phi.2.2.2.1,primeros_phi.2.2.2.2]
  rw [hp]
  congr 1
  have he := List.Perm.flatMap_right (fun i => List.replicate (d i) i) (permuta_etiquetas_soporte f)
  have ht : ((List.ofFn f).flatMap (fun i => List.replicate (d i) i))=
      patasCuatroLineas (f 0) (f 1) (f 2) (f 2) 4 3 3 0 := by
    simp [List.ofFn_succ,h0,h1,h2,patasCuatroLineas]
  rw [←patas_en_soporte d _ hz,ht] at he
  apply (wick_permuta_patas V hs _ he).trans (wick_cuatro_lineas V hs _ _ _ _).1
  rw [he.length_eq]; simp [patasCuatroLineas]

private def troca433 {ι : Type*} (i : Fin 3) : (Fin 3↪ι) ≃ (Fin 3↪ι) where
  toFun f := (Equiv.swap 0 i).toEmbedding.trans f
  invFun f := (Equiv.swap 0 i).toEmbedding.trans f
  left_inv f := by ext j; simp
  right_inv f := by ext j; simp

theorem contribucion_tres_vertices_mixtos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (hs : Vᵀ=V) :
    contribucionTipoDos V tipoCuatroTresTres+contribucionTipoDos V tipoTresCuatroTres+
      contribucionTipoDos V tipoTresTresCuatro =
      (-1/72)*∑ f : Fin 3↪ι, polWick4330 V (f 0) (f 1) (f 2) (f 2) := by
  let T (i : Fin 3) (S : Finset ι) := pesoGrados (gradosTipo (j:=2) (tipo433 i) S)*
    wick V 5 (patasGrados (gradosTipo (j:=2) (tipo433 i) S))
  let w (S : Finset ι) := ∑ i, T i S
  let p (f : Fin 3↪ι) := polWick4330 V (f 0) (f 1) (f 2) (f 2)
  have hw (f : Fin 3↪ι) : w (univ.map f)=(-1/36)*∑ i : Fin 3,p (troca433 i f) := by
    let S := univ.map f
    have hc : S.card=3 := by simp [S]
    have hmem (j : Fin 3) : f j∈S := mem_map.mpr ⟨j,mem_univ _,rfl⟩
    let σ : Fin 3 ≃ Fin 3 := Equiv.ofBijective (fun j : Fin 3 => enumTipo S hc ⟨f j,hmem j⟩)
      (Finite.injective_iff_bijective.mp (fun _ _ h => f.injective (congrArg Subtype.val
        ((enumTipo S hc).injective h))))
    change (∑ i, T i S)=_
    rw [←σ.sum_comp (fun i => T i S),mul_sum]
    apply sum_congr rfl
    intro i _
    let q := troca433 i f
    let d := gradosTipo (j:=2) (tipo433 (σ i)) S
    have hdeg (j : Fin 3) : d (f j)=if j=i then 4 else 3 := by
      have hl : S.card=(tipo433 (σ i)).length := hc.trans (largo433 _).symm
      simp only [d,gradosTipo,dif_pos hl,dif_pos (hmem j)]
      have hh := bloque433 (σ i) (σ j)
      simpa only [Equiv.apply_eq_iff_eq] using hh
    have hsupp : univ.map q=S := by
      ext z
      simp only [S,mem_map,mem_univ,true_and]
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨Equiv.swap 0 i j,rfl⟩
      · rintro ⟨j,rfl⟩
        refine ⟨Equiv.swap 0 i j,?_⟩
        change f (Equiv.swap 0 i (Equiv.swap 0 i j))=f j
        simp
    have hg (j : Fin 3) : d (q j)=(if j=0 then 4 else 3) := by
      change d (f (Equiv.swap 0 i j))=_
      rw [hdeg]
      simp only [Equiv.swap_apply_eq_iff,Equiv.swap_apply_right]
    exact termino433 V hs d q (by simpa using hg 0) (by simpa using hg 1)
      (by simpa using hg 2) (fun z hz => by rw [hsupp] at hz; simp [d,gradosTipo,hz])
  have he := etiquetas_soportes_ordenados 3 w
  simp only [hw,←mul_sum] at he
  have he' : (∑ f : Fin 3↪ι, ∑ i : Fin 3,p (troca433 i f))=3*∑ f,p f := by
    rw [sum_comm]
    simp_rw [(troca433 _).sum_comp p]
    simp
  rw [he',nsmul_eq_mul] at he
  have hsum : (∑ S∈(univ : Finset ι).powersetCard 3,w S)=
      contribucionTipoDos V tipoCuatroTresTres+contribucionTipoDos V tipoTresCuatroTres+
      contribucionTipoDos V tipoTresTresCuatro := by
    simp only [w,Fin.sum_univ_three,sum_add_distrib]
    unfold contribucionTipoDos
    rfl
  rw [hsum] at he
  norm_num at he
  change _=(-1/72)*∑ f,p f
  linarith

end Erdos725.Articulo2
