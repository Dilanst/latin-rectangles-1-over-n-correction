import Erdos725Articulo2.NivelesBipartitos

open Finset
namespace Erdos725.Articulo2

private def marcaCuatro {n : ℕ} (G : Soporte n) (i j s t : Fin n) :=
  if i≠j ∧ s≠t ∧ s ∈ G i ∩ G j ∧ t ∈ G i ∩ G j then 1 else 0

private theorem suma_borra {V : Type*} [DecidableEq V] (S : Finset V) (v : V) (f : V → ℕ) :
    (∑ u ∈ S.erase v, f u) = ∑ u ∈ S, if u≠v then f u else 0 := by
  rw [← sum_filter]
  congr 1
  ext u
  simp [and_comm]

private theorem suma_col {n : ℕ} (G : Soporte n) (i : Fin n) (f : VerticeSoporte n → ℕ) :
    (∑ w ∈ (grafoSoporte G).vecinos (.inl i), f w) = ∑ s : Fin n, if s ∈ G i then f (.inr s) else 0 := by
  rw [vecinos_columna,sum_image (fun _ _ _ _ h => Sum.inr_injective h),← sum_filter]
  simp

private theorem suma_sym {n : ℕ} (G : Soporte n) (s : Fin n) (f : VerticeSoporte n → ℕ) :
    (∑ w ∈ (grafoSoporte G).vecinos (.inr s), f w) = ∑ i : Fin n, if s ∈ G i then f (.inl i) else 0 := by
  rw [vecinos_simbolo,sum_image (fun _ _ _ _ h => Sum.inl_injective h),sum_filter]

private theorem cuad_col {n : ℕ} (G : Soporte n) (i : Fin n) :
    (grafoSoporte G).cuadrilateros (.inl i)=∑ s : Fin n, ∑ j : Fin n, ∑ t : Fin n, marcaCuatro G i j s t := by
  unfold GrafoAristas.cuadrilateros
  simp_rw [suma_borra,suma_col,suma_sym,suma_col]
  apply sum_congr rfl
  intro s _
  by_cases hs : s ∈ G i
  · rw [if_pos hs]
    apply sum_congr rfl
    intro j _
    by_cases hj : s ∈ G j ∧ i≠j
    · simp only [if_pos hj.1,ne_eq,Sum.inl.injEq,if_pos hj.2.symm]
      apply sum_congr rfl
      intro t _
      simp [vecinos_simbolo,marcaCuatro,hs,hj.1,hj.2,eq_comm,and_comm]
      split_ifs <;> simp_all
    · by_cases hsj : s ∈ G j <;> by_cases hij : i=j <;> simp_all [marcaCuatro]
  · simp [hs,marcaCuatro]

private theorem cuad_sym {n : ℕ} (G : Soporte n) (s : Fin n) :
    (grafoSoporte G).cuadrilateros (.inr s)=∑ i : Fin n, ∑ t : Fin n, ∑ j : Fin n, marcaCuatro G i j s t := by
  unfold GrafoAristas.cuadrilateros
  simp_rw [suma_borra,suma_sym,suma_col,suma_sym]
  apply sum_congr rfl
  intro i _
  by_cases hs : s ∈ G i
  · rw [if_pos hs]
    apply sum_congr rfl
    intro t _
    by_cases ht : t ∈ G i ∧ s≠t
    · simp only [if_pos ht.1,ne_eq,Sum.inr.injEq,if_pos ht.2.symm]
      apply sum_congr rfl
      intro j _
      simp [vecinos_columna,marcaCuatro,hs,ht.1,ht.2,eq_comm,and_comm]
      split_ifs <;> simp_all
    · by_cases hti : t ∈ G i <;> by_cases hst : s=t <;> simp_all [marcaCuatro]
  · simp [hs,marcaCuatro]

private theorem suma_marca_dos {n : ℕ} (G : Soporte n) (i j : Fin n) :
    (∑ s : Fin n, ∑ t : Fin n, marcaCuatro G i j s t) =
      if i=j then 0 else 2*((G i ∩ G j).card.choose 2) := by
  by_cases hij : i=j
  · simp [hij,marcaCuatro]
  rw [if_neg hij]
  let S := G i ∩ G j
  have he (s : Fin n) : (∑ t : Fin n, marcaCuatro G i j s t) =
      if s ∈ S then (S.erase s).card else 0 := by
    by_cases hs : s ∈ S
    · rw [if_pos hs]
      have hf : (univ.filter fun t => s≠t ∧ t ∈ S)=S.erase s := by ext t; simp [eq_comm]
      change (∑ t : Fin n, if i≠j ∧ s≠t ∧ s∈S ∧ t∈S then (1:ℕ) else 0)=(S.erase s).card
      simp only [hs,true_and,sum_boole,Nat.cast_id]
      rw [← hf]
      congr 1
      ext t
      simp [ne_eq,hij]
    · simp [marcaCuatro,show s ∉ G i ∩ G j from hs,hs]
  simp_rw [he]
  rw [← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter]
  rw [sum_congr rfl (fun s hs => card_erase_of_mem hs),sum_const,nsmul_eq_mul,Nat.cast_id]
  change S.card*(S.card-1)=2*(S.card.choose 2)
  have hh := Nat.choose_two_right (n:=S.card)
  have hd := Nat.two_dvd_mul_sub_one S.card
  omega

theorem cuadrilateros_total {n : ℕ} (G : Soporte n) :
    (∑ v : VerticeSoporte n, (grafoSoporte G).cuadrilateros v)=8*ciclosCuatro G := by
  let w (i j : Fin n) := (G i ∩ G j).card.choose 2
  have core (i j : Fin n) : (if i=j then 0 else 2*w i j)=
      (if i < j then 2*w i j else 0)+(if j < i then 2*w j i else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [h]
    · simp [h,h.ne.symm,not_lt.mpr h.le,w,inter_comm]
  let B := ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin n, ∑ t : Fin n, marcaCuatro G i j s t
  have hc : B=4*ciclosCuatro G := by
    unfold B
    simp only [suma_marca_dos,show ∀ i j, ((G i ∩ G j).card.choose 2)=w i j from fun _ _ => rfl,
      core,sum_add_distrib]
    rw [sum_comm (f:=fun i j : Fin n => if j < i then 2*w j i else 0)]
    have hw : (∑ i : Fin n, ∑ j : Fin n, if i < j then 2*w i j else 0)=2*ciclosCuatro G := by
      simp only [ciclosCuatro,mul_sum,sum_filter]
      congr 1
      ext i
      apply sum_congr rfl
      intro j _
      split <;> simp [w]
    rw [hw]; omega
  rw [Fintype.sum_sum_type]
  simp only [cuad_col,cuad_sym]
  have hcol : (∑ i : Fin n, ∑ s : Fin n, ∑ j : Fin n, ∑ t : Fin n, marcaCuatro G i j s t)=B :=
    sum_congr rfl fun _ _ => sum_comm
  have hsym : (∑ s : Fin n, ∑ i : Fin n, ∑ t : Fin n, ∑ j : Fin n, marcaCuatro G i j s t)=B := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_congr rfl (fun s _ => sum_comm (f:=fun t j : Fin n => marcaCuatro G i j s t))]
    exact sum_comm
  rw [hcol,hsym,hc]; omega

theorem potencia_cuatro {a n : ℕ} (ha : 2 ≤ a) {G : Soporte n} (hG : G ∈ soportesRegulares a n) :
    (n:ℝ)*paseosArbol a 8 0 - ((raicesMu G).map (fun θ => θ^4)).sum=4*ciclosCuatro G := by
  have he := sum_congr (s₁:=univ) rfl (fun v _ => cuarto_orden_con_raiz ha hG v)
  rw [sum_add_distrib,cuadrilateros_total,sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at he
  have hr := congrArg ((↑) : ℕ → ℝ) he
  push_cast at hr
  rw [godsil_soporte ha hG]
  linarith only [hr]

end Erdos725.Articulo2
