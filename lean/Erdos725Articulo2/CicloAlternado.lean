import Erdos725Articulo2.PatronesPrincipales
import Erdos725Articulo1.CoefResidual

open Finset Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Identidad binaria que transforma cada haz doble en la parte centrada y una constante. -/
theorem haz_doble_binario {m n : ℕ} {R : Fin m → Equiv.Perm (Fin n)} (hm : m<n) (i j : Fin n) :
    Centrada R i j^2 = ((Razon m n-1)/n)*Centrada R i j+Razon m n/(n:ℝ)^2 := by
  rw [centrada_entrada hm]
  split_ifs <;> ring

private theorem contraccion_haz {n : ℕ} (b c : Matrix (Fin n) (Fin n) ℝ) {a t : ℝ}
    (hc : ∀ i j, c i j=a*b i j+t) (h0 : ∀ i, ∑ j, b i j=0) :
    b*cᵀ = a • (b*bᵀ) := by
  ext i j
  simp only [mul_apply,transpose_apply,smul_apply,smul_eq_mul,hc,mul_add,sum_add_distrib,←sum_mul,h0,zero_mul,add_zero]
  rw [mul_sum]
  exact sum_congr rfl (fun k _ => by ring)

/-- Suma orientada de los ciclos de longitud cuatro con haces 1,2,1,2. -/
noncomputable def cicloMultiplicidades {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let c := b.map (fun x => x^2)
  ((b*cᵀ)^2).trace + ((bᵀ*c)^2).trace

/-- El quinto patrón con cuatro vértices cúbicos es exactamente 2α²ε.
Las dos orientaciones son las dos partes de la bipartición de las líneas. -/
theorem ciclo_alternado_fisico {m n : ℕ} {R : Fin m → Equiv.Perm (Fin n)}
    (hR : EsLatino R) (hm : m<n) :
    cicloMultiplicidades (Centrada R) = 2*((Razon m n-1)/n)^2*CoefResidual.Eps (Centrada R) := by
  let b := Centrada R
  let c := b.map (fun x => x^2)
  let a := (Razon m n-1)/n
  have hc (i j) : c i j = a*b i j+Razon m n/(n:ℝ)^2 := haz_doble_binario hm i j
  have h1 := contraccion_haz b c hc (centrada_fila_cero hR hm)
  have h2 := contraccion_haz bᵀ cᵀ (fun i j => hc j i) (centrada_columna_cero hR hm)
  simp only [transpose_transpose] at h2
  have ht : ((b*bᵀ)^2).trace=((bᵀ*b)^2).trace := by
    rw [sq,sq,Matrix.mul_assoc,Matrix.trace_mul_comm b]
    simp only [Matrix.mul_assoc]
  change ((b*cᵀ)^2).trace + ((bᵀ*c)^2).trace = 2*a^2*((bᵀ*b)^2).trace
  rw [h1,h2,smul_pow,smul_pow,Matrix.trace_smul,Matrix.trace_smul,ht]
  simp only [smul_eq_mul]; ring

end Erdos725.Articulo2
