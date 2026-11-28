import Erdos725Articulo2.Fidelidad

open Finset Matrix
namespace Erdos725.Articulo2

def matrizSoporteC4 {n : ℕ} (G : Soporte n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i t => if t∈G i then 1 else 0

def gramSoporteC4 {n : ℕ} (G : Soporte n) := (matrizSoporteC4 G)*(matrizSoporteC4 G)ᵀ

theorem gram_soporte_entrada {n : ℕ} (G : Soporte n) (i j : Fin n) :
    gramSoporteC4 G i j=((G i∩G j).card:ℝ) := by
  have h (s : Fin n) : matrizSoporteC4 G i s*matrizSoporteC4 G j s=
      if s∈G i∩G j then 1 else 0 := by
    by_cases hi : s∈G i <;> by_cases hj : s∈G j <;> simp [matrizSoporteC4,hi,hj]
  simp [gramSoporteC4,mul_apply,h]
  congr 1
  ext; simp

theorem gram_complementario {n a : ℕ} {G : Soporte n} (hG : G∈soportesRegulares a n) (i j : Fin n) :
    gramSoporteC4 (complementoSoporte G) i j=gramSoporteC4 G i j+(n:ℝ)-2*a := by
  obtain ⟨hr,_⟩ := (mem_filter.mp hG).2
  rw [gram_soporte_entrada,gram_soporte_entrada]
  have h := card_union_add_card_inter (G i) (G j)
  have hle : (G i∪G j).card≤n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hc : (complementoSoporte G i∩complementoSoporte G j)=(G i∪G j)ᶜ := by ext; simp [complementoSoporte]
  rw [hc,card_compl,Fintype.card_fin,Nat.cast_sub hle]
  rw [hr,hr] at h
  have hr' := congrArg (fun k : ℕ => (k:ℝ)) h
  push_cast at hr'
  linarith

private theorem fila_gram_C4 {n a : ℕ} {G : Soporte n} (hG : G∈soportesRegulares a n) (i : Fin n) :
    ∑ j, gramSoporteC4 G i j=(a:ℝ)^2 := by
  obtain ⟨hr,hs⟩ := (mem_filter.mp hG).2
  have hf (j : Fin n) : (G i∩G j).card=∑ s∈G i, if s∈G j then 1 else 0 := by
    simp only [←card_filter]; congr 1
  have hn : (∑ j, (G i∩G j).card)=a*a := by
    simp_rw [hf]; rw [sum_comm]
    simp only [←card_filter,hs,sum_const,nsmul_eq_mul,hr,Nat.cast_id]
  simp only [gram_soporte_entrada,←Nat.cast_sum,←Nat.cast_mul,sq]
  exact_mod_cast hn

private theorem par_en_gram_C4 (v : ℕ) : (v:ℝ)^2=2*(v.choose 2:ℝ)+v := by
  have hh := Nat.choose_two_right (n:=v)
  have hd := Nat.two_dvd_mul_sub_one v
  have h : 2*v.choose 2=v*(v-1) := by omega
  cases v with
  | zero => norm_num
  | succ k =>
    simp only [Nat.add_one_sub_one] at h
    have hr := congrArg (fun q : ℕ => (q:ℝ)) h
    push_cast at hr ⊢
    nlinarith

private theorem traza_gram_C4_aux {n : ℕ} (G : Soporte n) :
    ((gramSoporteC4 G)^2).trace=∑ i, ∑ j,(gramSoporteC4 G i j)^2 := by
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  rw [sq,diag_apply,mul_apply]
  apply sum_congr rfl
  intro j _
  simp only [gram_soporte_entrada,inter_comm (G j) (G i),sq]

theorem traza_gram_cuatro_ciclos {n a : ℕ} {G : Soporte n} (hG : G∈soportesRegulares a n) :
    ((gramSoporteC4 G)^2).trace=4*(ciclosCuatro G:ℝ)+2*n*(a:ℝ)^2-n*a := by
  obtain ⟨hr,_⟩ := (mem_filter.mp hG).2
  let w (i j : Fin n) : ℝ := if i<j then 2*((G i∩G j).card.choose 2:ℝ) else 0
  have decomp (i j : Fin n) : gramSoporteC4 G i j^2=
      w i j+w j i+gramSoporteC4 G i j+(if i=j then (a:ℝ)^2-a else 0) := by
    rw [gram_soporte_entrada]; rcases lt_trichotomy i j with hh|rfl|hh
    · simpa [w,hh,not_lt.mpr hh.le,hh.ne] using par_en_gram_C4 (G i∩G j).card
    · simp [w,hr]
    · simpa [w,hh,not_lt.mpr hh.le,hh.ne.symm,inter_comm (G j) (G i)] using par_en_gram_C4 (G i∩G j).card
  have hW : (∑ i, ∑ j, w i j)=2*(ciclosCuatro G:ℝ) := by
    simp only [ciclosCuatro,Nat.cast_sum,mul_sum,sum_filter,w]
    congr 1; ext i
    exact sum_congr rfl (fun j _ => by split <;> simp)
  rw [traza_gram_C4_aux]
  simp only [decomp,sum_add_distrib]
  rw [sum_comm (f:=fun i j => w j i),hW]
  simp [fila_gram_C4 hG,sum_ite_eq]
  ring

theorem diferencia_ciclos_complemento {n a : ℕ} {G : Soporte n} (ha : a≤n) (hG : G∈soportesRegulares a n) :
    4*((ciclosCuatro (complementoSoporte G):ℝ)-ciclosCuatro G)=
    ((n:ℝ)-2*a)^2*n^2+2*((n:ℝ)-2*a)*n*(a:ℝ)^2-
    2*n*(((n:ℝ)-a)^2-(a:ℝ)^2)+n*((n:ℝ)-2*a) := by
  have h := traza_gram_cuatro_ciclos hG
  have hc := traza_gram_cuatro_ciclos (complementoSoporte_mem hG)
  rw [Nat.cast_sub ha] at hc
  let z := (n:ℝ)-2*a
  have he (i j : Fin n) : gramSoporteC4 (complementoSoporte G) i j^2=
      (gramSoporteC4 G i j)^2+(2*z)*gramSoporteC4 G i j+z^2 := by
    rw [gram_complementario hG]; dsimp [z]; ring
  rw [traza_gram_C4_aux] at h hc
  simp only [he,sum_add_distrib,←mul_sum,fila_gram_C4 hG,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  dsimp [z] at hc
  linarith only [h,hc]

end Erdos725.Articulo2
