import Erdos725Articulo1.FactoresPolares

open Finset Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Todos los momentos espectrales de una factorización polar física se
recuperan de las potencias del Gram. -/
theorem traza_potencias_factores {n : ℕ} (b X Y : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n→ℝ)
    (hXY : X*Yᵀ=b) (hX : Xᵀ*X=diagonal σ) (hY : Yᵀ*Y=diagonal σ) (p : ℕ) :
    ((bᵀ*b)^p).trace = ∑ i, (σ i)^(2*p) := by
  let T := diagonal σ
  have hg : bᵀ*b=Y*T*Yᵀ := by
    rw [←hXY,transpose_mul,transpose_transpose]
    change Y*Xᵀ*(X*Yᵀ)=Y*(diagonal σ)*Yᵀ
    rw [←hX]; simp only [Matrix.mul_assoc]
  have hp (k : ℕ) : (bᵀ*b)^(k+1)=Y*((T*T)^k*T)*Yᵀ := by
    induction k with
    | zero => simp [hg]
    | succ k ih =>
      rw [pow_succ _ (k+1),ih,pow_succ _ k]
      calc
        _ = Y*((T*T)^k*T)*((Yᵀ*Y)*T)*Yᵀ := by rw [hg]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hY]; simp only [T,Matrix.mul_assoc]
  cases p with
  | zero => simp
  | succ k =>
    rw [hp,trace_mul_comm _ Yᵀ,←Matrix.mul_assoc,hY]
    change (T*((T*T)^k*T)).trace=_
    rw [trace_mul_comm T,Matrix.mul_assoc,←pow_succ]
    simp [T,diagonal_mul_diagonal,diagonal_pow,trace,pow_mul,sq]

end Erdos725.Articulo2
