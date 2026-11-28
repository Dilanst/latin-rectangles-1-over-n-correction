import Erdos725Articulo2.TresFactoresF2
import Erdos725Articulo2.TrazaAlBorrarF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila
namespace Erdos725.Articulo2

variable {m n : ℕ}

/-- Incidencia centrada en las coordenadas columna–símbolo del menor. -/
noncomputable def incidenciaCentradaF2 (S : Fin m → Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Ocupada S i j-(m:ℝ)/n

noncomputable def incidenciaFilaF2 (S : Fin m → Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin n)) :=
  (incidenciaCentradaF2 S).submatrix id π

private theorem frob_submatrix (A : Matrix (Fin n) (Fin n) ℝ) (p q : Equiv.Perm (Fin n)) :
    frob2 (A.submatrix p q)=frob2 A := by
  change (∑ i, ∑ j, A (p i) (q j)^2)=∑ i, ∑ j, A i j^2
  have h (i : Fin n) := Equiv.sum_comp q (fun j => A (p i) j^2)
  simp only [h]
  exact Equiv.sum_comp p (fun i => ∑ j, A i j^2)

private theorem frob_transpuesta (A : Matrix (Fin n) (Fin n) ℝ) : frob2 Aᵀ=frob2 A := by
  change (∑ i, ∑ j, A j i^2)=∑ i, ∑ j,A i j^2
  exact sum_comm

private theorem frob_gram_transpuesta (A : Matrix (Fin n) (Fin n) ℝ) :
    frob2 (A*Aᵀ)=frob2 (Aᵀ*A) := by
  rw [frob2_traza_gram,frob2_traza_gram,transpose_mul,transpose_mul,transpose_transpose]
  rw [mul_assoc A Aᵀ]
  rw [trace_mul_comm A]
  simp only [mul_assoc]

private theorem gramo_igual (A : Matrix (Fin n) (Fin n) ℝ) (p : Equiv.Perm (Fin n)) :
    frob2 ((A.submatrix id p)ᵀ*(A.submatrix id p))=frob2 (Aᵀ*A) := by
  have h : (A.submatrix id p)ᵀ*(A.submatrix id p) = (Aᵀ*A).submatrix p p := by
    ext i j
    rfl
  rw [h,frob_submatrix]

theorem incidencia_gramo_fisicaF2 (S : Fin m → Equiv.Perm (Fin n)) (hS : EsLatino S) (hm : m<n) :
    frob2 ((incidenciaCentradaF2 S)ᵀ*incidenciaCentradaF2 S) =
      (m:ℝ)^2*((n:ℝ)-m)^2/n + Energia S := by
  let d := (n:ℝ)-m
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hm)
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hscale : incidenciaCentradaF2 S = (-d) • Centrada S := by
    rw [centrada_matriz hm]
    ext i j
    dsimp [incidenciaCentradaF2,U,smul_eq_mul,d]
    field_simp [show (n:ℝ)-m ≠ 0 from hd.ne']
    ring
  rw [frob2_traza_gram,transpose_mul,transpose_transpose,← sq,hscale]
  simp only [transpose_smul,smul_mul_assoc,Matrix.mul_smul,smul_smul,neg_mul_neg]
  rw [smul_pow,trace_smul,traza_gram_cuadrado hS hm]
  dsimp [d] at hd
  dsimp [Razon,d,smul_eq_mul]
  field_simp [hd.ne',hn.ne']

private theorem incidencia_frob (S : Fin m → Equiv.Perm (Fin n)) (hm : m<n) :
    frob2 (incidenciaCentradaF2 S) ≤ (n:ℝ)^2 := by
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hx : (m:ℝ)/n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hm.le)
  have hpos : 0≤(m:ℝ)/n := by positivity
  have he (i j : Fin n) : (incidenciaCentradaF2 S i j)^2 ≤ 1 := by
    dsimp only [incidenciaCentradaF2,Matrix.of_apply,Ocupada]
    split <;> nlinarith [mul_nonneg hpos (sub_nonneg.mpr hx)]
  calc
    frob2 (incidenciaCentradaF2 S) ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1:ℝ) := sum_le_sum fun i _ => sum_le_sum fun j _ => he i j
    _ = _ := by simp; ring

private theorem combinacion_dos_resta {a b c d K : ℝ} (ha : |a|≤K) (hb : |b|≤K)
    (hc : |c|≤K) (hd : |d|≤K) : |(a+b)-(c+d)|≤4*K := by
  linarith [abs_sub (a+b) (c+d),abs_add_le a b,abs_add_le c d]

/-- Dos matrices que sólo difieren en los nombres de los símbolos tienen
la misma energía de Gram en todas las orientaciones del triángulo. -/
theorem suma_incrementos_trazaF2 (S : Fin m → Equiv.Perm (Fin n)) (hm : m<n) (p q : Equiv.Perm (Fin n)) :
    let B := incidenciaFilaF2 S p
    let C := incidenciaFilaF2 S q
    let D := (B+Bᵀ)-(C+Cᵀ)
    |((B+Bᵀ)*D*D).trace| ≤ 32*n*Real.sqrt (frob2 ((incidenciaCentradaF2 S)ᵀ*incidenciaCentradaF2 S)) := by
  let A := incidenciaCentradaF2 S
  let B := incidenciaFilaF2 S p
  let C := incidenciaFilaF2 S q
  let D := (B+Bᵀ)-(C+Cᵀ)
  let V := frob2 (Aᵀ*A)
  let P (X : Matrix (Fin n) (Fin n) ℝ) := X=B ∨ X=Bᵀ ∨ X=C ∨ X=Cᵀ
  have hb : P B := Or.inl rfl
  have hbt : P Bᵀ := Or.inr (Or.inl rfl)
  have hc : P C := Or.inr (Or.inr (Or.inl rfl))
  have hct : P Cᵀ := Or.inr (Or.inr (Or.inr rfl))
  have hsmall (X) (hx : P X) : frob2 X ≤ (n:ℝ)^2 := by
    have hf (e : Equiv.Perm (Fin n)) : frob2 (incidenciaFilaF2 S e)=frob2 A := frob_submatrix A (Equiv.refl _) e
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [frob_transpuesta,B,C,hf] <;> exact incidencia_frob S hm
  have hbig (X) (hx : P X) : frob2 (Xᵀ*X)=V := by
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [transpose_transpose,frob_gram_transpuesta,B,C,incidenciaFilaF2,gramo_igual,V,A]
  let K := (n:ℝ)*Real.sqrt V
  have h3 (X Y Z) (hx : P X) (hy : P Y) (hz : P Z) : |(X*Y*Z).trace|≤K :=
    abs_traza_tres_comun_F2 X Y Z (hsmall X hx) (hbig Y hy).le
      ((frob_gram_transpuesta Z).trans (hbig Z hz)).le (Nat.cast_nonneg _) (energia_frobenius_no_neg _)
  have h2 (X Y) (hx : P X) (hy : P Y) : |(X*Y*D).trace|≤4*K := by
    simp only [D,mul_sub,mul_add,trace_sub,trace_add]
    exact combinacion_dos_resta (h3 X Y B hx hy hb) (h3 X Y Bᵀ hx hy hbt) (h3 X Y C hx hy hc) (h3 X Y Cᵀ hx hy hct)
  have h1 (X) (hx : P X) : |(X*D*D).trace|≤4*(4*K) := by
    change |(X*((B+Bᵀ)-(C+Cᵀ))*D).trace|≤_
    rw [mul_sub X (B+Bᵀ) (C+Cᵀ),mul_add X B Bᵀ,mul_add X C Cᵀ,sub_mul _ _ D,add_mul _ _ D,add_mul _ _ D,trace_sub,trace_add,trace_add]
    exact combinacion_dos_resta (h2 X B hx hb) (h2 X Bᵀ hx hbt) (h2 X C hx hc) (h2 X Cᵀ hx hct)
  change |((B+Bᵀ)*D*D).trace| ≤ 32*n*Real.sqrt V
  rw [add_mul,add_mul,trace_add]
  exact (abs_add_le ..).trans ((add_le_add (h1 B hb) (h1 Bᵀ hbt)).trans_eq (by dsimp only [K]; ring))

end Erdos725.Articulo2
