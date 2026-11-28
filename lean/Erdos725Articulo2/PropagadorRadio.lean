import Erdos725Articulo2.Lineal
import Erdos725Articulo1.Propagador

open Finset Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2

noncomputable def bloqueAbsoluto {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun a b => |Propagador.simetrico D a b|

theorem fila_bloque_absoluto {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (a : Fin n ⊕ Fin n) :
    ∑ b, bloqueAbsoluto D a b ≤ radioLineas D := by
  cases a with
  | inl i =>
    have hh := le_ciSup (Finite.bddAbove_range (fun i => ∑ j, |D i j-U n i j|)) i
    simpa [bloqueAbsoluto,Propagador.simetrico,Fintype.sum_sum_type,radioLineas,U]
      using hh.trans (le_max_left _ (⨆ j, ∑ i, |D i j-U n i j|))
  | inr j =>
    have hh := le_ciSup (Finite.bddAbove_range (fun j => ∑ i, |D i j-U n i j|)) j
    simpa [bloqueAbsoluto,Propagador.simetrico,Fintype.sum_sum_type,radioLineas,U]
      using hh.trans (le_max_right (⨆ i, ∑ j, |D i j-U n i j|) _)

private theorem potencia_positiva {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hp : ∀ i j, 0 ≤ A i j) (r : ℕ) (i j : ι) : 0 ≤ (A^r) i j := by
  induction r generalizing i j with
  | zero => simp only [pow_zero,Matrix.one_apply]; split <;> norm_num
  | succ r ih => rw [pow_succ,Matrix.mul_apply]; exact sum_nonneg fun b _ => mul_nonneg (ih i b) (hp b j)

theorem suma_potencia_absoluta {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (a : Fin n ⊕ Fin n) :
    ∑ b, (bloqueAbsoluto D ^ r) a b ≤ (radioLineas D)^r := by
  classical
  have hp (i j : Fin n ⊕ Fin n) : 0 ≤ bloqueAbsoluto D i j := abs_nonneg _
  have hr : 0 ≤ radioLineas D := (sum_nonneg fun b _ => hp a b).trans (fila_bloque_absoluto D a)
  induction r with
  | zero => simp [Matrix.one_apply]
  | succ r ih =>
    rw [pow_succ,pow_succ]
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum]
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (fila_bloque_absoluto D i)
      (potencia_positiva hp r a i)).trans (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right ih hr)

theorem entrada_potencia_absoluta {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (hM : 1≤M) (h : ∀ i j, D i j ≤ M/n)
    (r : ℕ) (a b : Fin n ⊕ Fin n) :
    (bloqueAbsoluto D^(r+1)) a b ≤ (M/n)*(radioLineas D)^r := by
  have hp (i j : Fin n ⊕ Fin n) : 0 ≤ bloqueAbsoluto D i j := abs_nonneg _
  rw [pow_succ,Matrix.mul_apply]
  calc
    _ ≤ ∑ i, (bloqueAbsoluto D^r) a i*(M/n) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Propagador.primera_entrada hn hD hM h i b) (potencia_positiva hp r a i)
    _ = (M/n)*∑ i, (bloqueAbsoluto D^r) a i := by rw [← sum_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (suma_potencia_absoluta D r a)
      (div_nonneg (by linarith) (Nat.cast_nonneg n))

private theorem serie_radio_mayor {f : ℕ → ℝ} {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hq' : q ≤ 3/8)
    (h : ∀ i, 0 ≤ f i) (hm : ∀ i, f i ≤ A*q^i) :
    Summable f ∧ ∑' i, f i ≤ (8/5)*A := by
  have hq1 : q<1 := by linarith
  have hs := (summable_geometric_of_lt_one hq hq1).mul_left A
  have hf := Summable.of_nonneg_of_le h hm hs
  refine ⟨hf,(hf.tsum_le_tsum hm hs).trans ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1]
  rw [mul_comm]
  gcongr
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

theorem serie_entrada_radio {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (hM : 1≤M) (h : ∀ i j, D i j ≤ M/n)
    (hr : radioLineas D ≤ 1/4) (a b : Fin n ⊕ Fin n) :
    let t := fun r : ℕ => (3/2:ℝ)^(r+1)*(bloqueAbsoluto D^(r+1)) a b
    Summable t ∧ ∑' r, t r ≤ 3*(M/n) := by
  let ρ := radioLineas D
  have hρ : 0≤ρ := (sum_nonneg fun j _ => abs_nonneg (Propagador.simetrico D a j)).trans
    (fila_bloque_absoluto D a)
  have hC : 0 ≤ M/(n:ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hraw := serie_radio_mayor (A:=(3/2)*(M/n)) (q:=(3/2)*ρ) (by positivity)
    (by positivity) (by dsimp [ρ]; linarith) (fun r => mul_nonneg (by positivity : 0≤(3/2:ℝ)^(r+1))
      (potencia_positiva (fun i j => abs_nonneg (Propagador.simetrico D i j)) _ a b))
    (fun r => calc
      _ ≤ (3/2:ℝ)^(r+1)*((M/n)*ρ^r) := mul_le_mul_of_nonneg_left
        (entrada_potencia_absoluta hn hD hM h r a b) (by positivity)
      _ = _ := by rw [mul_pow,pow_succ]; ring)
  exact ⟨hraw.1,hraw.2.trans (by linarith)⟩

noncomputable def mayoranteRadio {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n ⊕ Fin n) : ℝ :=
  ∑' r : ℕ, (3/2:ℝ)^(r+1)*(bloqueAbsoluto D^(r+1)) a b

theorem diagonal_radio {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (hM : 1≤M) (h : ∀ i j, D i j ≤ M/n)
    (hr : radioLineas D ≤ 1/4) (a : Fin n ⊕ Fin n) :
    mayoranteRadio D a a ≤ 4*(M/n)*radioLineas D := by
  let ρ := radioLineas D
  have hρ : 0≤ρ := (sum_nonneg fun j _ => abs_nonneg (Propagador.simetrico D a j)).trans
    (fila_bloque_absoluto D a)
  have hC : 0 ≤ M/(n:ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hdiag : bloqueAbsoluto D a a = 0 := by
    cases a <;> simp [bloqueAbsoluto,Propagador.simetrico]
  have hraw := serie_radio_mayor (A:=(3/2)^2*(M/n)*ρ) (q:=(3/2)*ρ) (by positivity)
    (by positivity) (by dsimp [ρ]; linarith) (fun r => mul_nonneg (by positivity : 0≤(3/2:ℝ)^(r+2))
      (potencia_positiva (fun i j => abs_nonneg (Propagador.simetrico D i j)) _ a a))
    (fun r => calc
      _ ≤ (3/2:ℝ)^(r+2)*((M/n)*ρ^(r+1)) := mul_le_mul_of_nonneg_left
        (entrada_potencia_absoluta hn hD hM h (r+1) a a) (by positivity)
      _ = _ := by rw [mul_pow,pow_add,pow_succ]; ring)
  unfold mayoranteRadio
  rw [(serie_entrada_radio hn hD hM h hr a a).1.tsum_eq_zero_add]
  simp only [zero_add,pow_one,hdiag,mul_zero]
  exact hraw.2.trans (by dsimp [ρ] at *; nlinarith [mul_nonneg hC hρ])

theorem suma_mayorante_radio {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (hM : 1≤M) (h : ∀ i j, D i j ≤ M/n)
    (hr : radioLineas D ≤ 1/4) (a : Fin n ⊕ Fin n) :
    ∑ b, mayoranteRadio D a b ≤ 3*radioLineas D := by
  let ρ := radioLineas D
  have hρ : 0≤ρ := (sum_nonneg fun j _ => abs_nonneg (Propagador.simetrico D a j)).trans
    (fila_bloque_absoluto D a)
  have hraw := serie_radio_mayor (A:=(3/2)*ρ) (q:=(3/2)*ρ) (by positivity)
    (by positivity) (by dsimp [ρ]; linarith) (fun r => mul_nonneg (by positivity : 0≤(3/2:ℝ)^(r+1))
      (sum_nonneg fun b _ => potencia_positiva (fun i j => abs_nonneg (Propagador.simetrico D i j)) _ a b))
    (fun r => calc
      _ ≤ (3/2:ℝ)^(r+1)*ρ^(r+1) := mul_le_mul_of_nonneg_left (suma_potencia_absoluta D (r+1) a)
        (by positivity)
      _ = _ := by rw [← mul_pow,pow_succ]; ring)
  unfold mayoranteRadio
  rw [← Summable.tsum_finsetSum (fun b _ => (serie_entrada_radio hn hD hM h hr a b).1)]
  simp_rw [← mul_sum]
  exact hraw.2.trans (by dsimp [ρ] at *; linarith)

end Erdos725.Articulo2
