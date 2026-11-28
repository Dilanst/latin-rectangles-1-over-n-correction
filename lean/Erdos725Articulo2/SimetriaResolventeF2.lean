import Erdos725Articulo2.IndicadorGreenF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

private theorem perm_par (i j a b : Fin n) (hij : i≠j) (hab : a≠b) :
    ∃ e : Equiv.Perm (Fin n), e i=a ∧ e j=b := by
  let e := Equiv.swap i a
  have he : e i=a := Equiv.swap_apply_left _ _
  refine ⟨e.trans (Equiv.swap (e j) b),?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap (e j) b (e i)=a
  rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne hij) (he ▸ hab),he]

private theorem perm_bueno (e : Equiv.Perm (Fin n)) (c : ℝ) (R : Rect m n) :
    EsBueno c (permutarColumnas e R).val ↔ EsBueno c R.val := by
  constructor
  · intro h i j hij
    obtain ⟨x,rfl⟩ := e.surjective i
    obtain ⟨y,rfl⟩ := e.surjective j
    exact h x y (fun hxy => hij (congrArg e hxy))
  · exact fun h i j hij => h (e i) (e j) (e.injective.ne hij)

theorem izq_permuta_filasF2 (e : Equiv.Perm (Fin n)) (r : Fin (m+1)) (R : Rect (m+1) n) (i j : Fin n) :
    CoefResidual.Izq (Centrada (borrar r (permutarColumnas e R))) i j =
      CoefResidual.Izq (Centrada (borrar r R)) (e i) (e j) := by
  let b := Centrada (borrar r R)
  let z := Centrada (borrar r (permutarColumnas e R))
  have hz (i j) : z i j=b (e i) j := rfl
  have hB : CoefResidual.B z=CoefResidual.B b := by
    ext i j
    simp only [CoefResidual.B,Matrix.mul_apply,Matrix.transpose_apply,hz]
    exact Equiv.sum_comp e (fun t => b t i*b t j)
  have hG : CoefResidual.G z=CoefResidual.G b := by simp only [CoefResidual.G,hB]
  change CoefResidual.Izq z i j=CoefResidual.Izq b (e i) (e j)
  simp only [CoefResidual.Izq,Matrix.mul_apply,Matrix.transpose_apply,hz,hG]

theorem izq_fijo_segundoF2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
      ∀ (r : Fin (m+1)) (i j : Fin n), i≠j →
      mediaRect (fun R : Rect (m+1) n => indicadorBuenoF2 c R *
        (CoefResidual.Izq (Centrada (borrar r R)) i j)^2) ≤ C/(n:ℝ)^3 := by
  obtain ⟨N,C,hC,h⟩ := energias_bloques_greenF2 hc0 hc
  refine ⟨max N 2,2*C,by positivity,?_⟩
  intro n m hn hm hmc r i j hij
  have h2 : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  let x (i j : Fin n) (R : Rect (m+1) n) := indicadorBuenoF2 c R * (CoefResidual.Izq (Centrada (borrar r R)) i j)^2
  have he (a b : Fin n) (hab : a≠b) : mediaRect (x a b)=mediaRect (x i j) := by
    obtain ⟨e,hi,hj⟩ := perm_par i j a b hij hab
    have hyp := Equiv.sum_comp (permutarColumnas e (m:=m+1)) (x i j)
    have heq (R : Rect (m+1) n) : x i j (permutarColumnas e R)=x a b R := by
      simp only [x,indicadorBuenoF2,perm_bueno,izq_permuta_filasF2,hi,hj]
    simp only [heq] at hyp
    unfold mediaRect; rw [hyp]
  have hrow (a : Fin n) : (∑ b ∈ univ.erase a,mediaRect (x a b)) = ((n:ℝ)-1)*mediaRect (x i j) := by
    rw [sum_congr rfl (fun b hb => he a b (ne_of_mem_erase hb).symm)]
    simp [card_erase_of_mem,Nat.cast_sub (show 1≤n by omega)]
  have hz (R : Rect (m+1) n) : 0 ≤ indicadorBuenoF2 c R := by unfold indicadorBuenoF2; split <;> norm_num
  have hnn a b : 0 ≤ mediaRect (x a b) := div_nonneg (sum_nonneg fun R _ =>
    mul_nonneg (hz R) (sq_nonneg _)) (Nat.cast_nonneg _)
  have htot : (n:ℝ)*(((n:ℝ)-1)*mediaRect (x i j)) ≤ C/n := by
    have hsum : (∑ a,∑ b, mediaRect (x a b)) = mediaRect (fun R : Rect (m+1) n => indicadorBuenoF2 c R *
        ∑ a, ∑ b, (CoefResidual.Izq (Centrada (borrar r R)) a b)^2) := by
      have hs (f : Fin n → Rect (m+1) n → ℝ) : mediaRect (fun R => ∑ a, f a R) = ∑ a, mediaRect (f a) := by
        unfold mediaRect; rw [sum_comm,sum_div]
      simp only [mul_sum]
      simp_rw [hs]
      rfl
    calc
      _ = ∑ a, ∑ b ∈ univ.erase a,mediaRect (x a b) := by simp only [hrow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ ∑ a,∑ b, mediaRect (x a b) := sum_le_sum fun a _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hnn a b
      _ = _ := hsum
      _ ≤ C/n := (h n m (by omega) hm hmc r).1
  change mediaRect (x i j) ≤ _
  apply (le_div_iff₀ (pow_pos hn0 3)).mpr
  have hu := (le_div_iff₀ hn0).mp htot
  have hco : (n:ℝ)^3 ≤ 2*((n:ℝ)-1)*n^2 := by
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (show 0≤(n:ℝ)-2 by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hco (hnn i j)]

end Erdos725.Articulo2
