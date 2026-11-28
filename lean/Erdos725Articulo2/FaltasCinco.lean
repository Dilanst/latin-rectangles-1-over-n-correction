import Erdos725Articulo2.NivelesBipartitos

open Finset
namespace Erdos725.Articulo2

private theorem sin_pentagonos {n : ℕ} (G : Soporte n) (v w y z u : VerticeSoporte n)
    (hw : w ∈ (grafoSoporte G).vecinos v) (hy : y ∈ (grafoSoporte G).vecinos w)
    (hz : z ∈ (grafoSoporte G).vecinos y) (hu : u ∈ (grafoSoporte G).vecinos z) :
    v ∉ (grafoSoporte G).vecinos u := by
  cases v <;> cases w <;> cases y <;> cases z <;> cases u <;> simp_all [vecinos_columna,vecinos_simbolo]

private theorem quintos {n : ℕ} (G : Soporte n) (v w y z u : VerticeSoporte n)
    (hw : w ∈ (grafoSoporte G).vecinos v) (hy : y ∈ (grafoSoporte G).vecinos w)
    (hz : z ∈ (grafoSoporte G).vecinos y) (hu : u ∈ (grafoSoporte G).vecinos z) :
    (grafoSoporte G).vecinos u ∩ ((((univ.erase v).erase w).erase y).erase z).erase u =
      (((grafoSoporte G).vecinos u).erase z).erase w := by
  let H := grafoSoporte G
  ext t
  simp only [mem_inter,mem_erase,mem_univ,and_true]
  have hne (h : t ∈ H.vecinos u) := ((H.vecinos_iff _ _).mp h).1
  have hn1 (h : t ∈ H.vecinos u) : t≠y :=
    fun he => soporte_sin_triangulos G y z hz u hu (he ▸ h)
  have hn2 (h : t ∈ H.vecinos u) : t≠v :=
    fun he => sin_pentagonos G v w y z u hw hy hz hu (he ▸ h)
  tauto

theorem faltas_cinco_vecinos {a n : ℕ} (ha : 2≤a) {G : Soporte n} (hG : G ∈ soportesRegulares a n)
    (v : VerticeSoporte n) : (grafoSoporte G).faltasNivel a 5 univ v a ≤
      ∑ w ∈ (grafoSoporte G).vecinos v, (grafoSoporte G).cuadrilateros w := by
  let H := grafoSoporte G
  have hg := soporte_sin_triangulos G
  rw [GrafoAristas.faltasNivel,H.iniciales]
  apply sum_le_sum
  intro w hw
  rw [GrafoAristas.faltasNivel,H.siguientes,GrafoAristas.cuadrilateros]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset v (H.vecinos w)) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro y hy
  rw [GrafoAristas.faltasNivel,H.terceros hg v w y hw (mem_of_mem_erase hy)]
  apply sum_le_sum
  intro z hz
  rw [GrafoAristas.faltasNivel,H.cuartos hg v w y z (mem_of_mem_erase hy) (mem_of_mem_erase hz)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset v ((H.vecinos z).erase y)) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro u hu
  rw [GrafoAristas.faltasNivel,quintos G v w y z u hw (mem_of_mem_erase hy) (mem_of_mem_erase hz) (mem_of_mem_erase (mem_of_mem_erase hu))]
  have hz' := H.simetria (mem_of_mem_erase (mem_of_mem_erase hu))
  have hh : ((H.vecinos u).erase z).card=a-1 := by rw [card_erase_of_mem hz',grados_grafo_soporte hG]
  by_cases hwu : w ∈ H.vecinos u
  · have hwz : w ∈ (H.vecinos u).erase z := mem_erase.mpr ⟨(mem_erase.mp hz).1.symm,hwu⟩
    rw [if_pos hwu,card_erase_of_mem hwz,hh]
    omega
  · rw [if_neg hwu,erase_eq_of_notMem (fun hp => hwu (mem_of_mem_erase hp)),hh,Nat.sub_self]

theorem suma_sobre_vecinos {V : Type*} [Fintype V] [DecidableEq V] (H : GrafoAristas V)
    {a : ℕ} (hg : ∀ v, (H.vecinos v).card=a) (f : V → ℕ) :
    (∑ v : V, ∑ w ∈ H.vecinos v, f w)=a*∑ w : V, f w := by
  have he (v : V) : (∑ w ∈ H.vecinos v, f w) = ∑ w : V, if v ∈ H.vecinos w then f w else 0 := by
    rw [← sum_filter]
    congr 1
    ext w
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨H.simetria,H.simetria⟩
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp [hg]

end Erdos725.Articulo2

