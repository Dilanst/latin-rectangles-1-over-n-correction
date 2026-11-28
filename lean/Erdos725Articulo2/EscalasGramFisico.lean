import Erdos725Articulo2.CubosResolventeFisico

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.CoefResidual

namespace Erdos725.Articulo2

theorem gram_escalado_fisico {n : ℕ} (b : Mat n) (s : ℝ) :
    B (s • b)=s^2 • B b := by
  simp only [B,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]

theorem traza_gram_escalada {n : ℕ} (b : Mat n) (s : ℝ) (p : ℕ) :
    ((B (s • b))^p).trace=(s^2)^p*((B b)^p).trace := by
  rw [gram_escalado_fisico,smul_pow,trace_smul,smul_eq_mul]

/-- Los dos bloques tienen las mismas trazas de potencias de orden positivo. -/
theorem traza_gram_transpuesta {n : ℕ} (b : Mat n) (p : ℕ) :
    ((B bᵀ)^(p+1)).trace=((B b)^(p+1)).trace := by
  have hid (k : ℕ) : (b*bᵀ)^k*b=b*(bᵀ*b)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',pow_succ' (bᵀ*b),Matrix.mul_assoc,ih]; simp only [Matrix.mul_assoc]
  simp only [B,transpose_transpose]
  rw [pow_succ (b*bᵀ),←Matrix.mul_assoc,hid,trace_mul_comm _ bᵀ,←Matrix.mul_assoc,←pow_succ']

theorem fuera_diagonal_escalada {n : ℕ} (b : Mat n) (s : ℝ) :
    cubosFueraDiagonal (B (s • b))=s^6*cubosFueraDiagonal (B b) := by
  rw [gram_escalado_fisico]
  have he (i j : Fin n) : (if i=j then 0 else |(s^2 • B b) i j|^3)=
      s^6*(if i=j then 0 else |B b i j|^3) := by
    split_ifs
    · simp
    · simp only [smul_apply,smul_eq_mul,abs_mul,mul_pow,abs_of_nonneg (sq_nonneg s)]
      ring
  simp only [cubosFueraDiagonal,he,←mul_sum]

end Erdos725.Articulo2
