import Mathlib

open Finset

namespace Erdos725.Articulo2

/-- El cambio de una suma finita por restricción e identificación de índices.
Se distinguen el error en cada índice retenido y la masa de los índices suprimidos. -/
theorem suma_por_inyeccion {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ ↪ ι)
    (u : ι → ℝ) (v : κ → ℝ) {D M : ℝ} (hD : ∀ j, |u (f j)-v j| ≤ D)
    (hM : ∀ i, |u i| ≤ M) :
    |(∑ i, u i) - ∑ j, v j| ≤
      (Fintype.card κ:ℝ)*D + ((Fintype.card ι:ℝ)-(Fintype.card κ:ℝ))*M := by
  classical
  let S := (univ : Finset κ).map f
  have hScard : S.card = Fintype.card κ := by simp [S]
  have hcomp : ((univ \ S).card:ℝ) = (Fintype.card ι:ℝ)-(Fintype.card κ:ℝ) := by
    rw [card_sdiff_of_subset (subset_univ _),Nat.cast_sub (card_le_card (subset_univ S)),hScard,card_univ]
  have hbad := (abs_sum_le_sum_abs u (univ \ S)).trans (sum_le_sum (fun i _ => hM i))
  have hret := (abs_sum_le_sum_abs (fun j => u (f j)-v j) univ).trans (sum_le_sum (fun j _ => hD j))
  simp only [sum_const,nsmul_eq_mul,hcomp] at hbad
  simp only [sum_const,nsmul_eq_mul,card_univ,sum_sub_distrib] at hret
  have hsplit := sum_sdiff (s₁:=S) (s₂:=univ) (subset_univ _) (f:=u)
  rw [show ∑ i ∈ S, u i = ∑ j, u (f j) by simp [S]] at hsplit
  rw [← hsplit, add_sub_assoc,add_comm ((∑ i ∈ univ \ S, u i) : ℝ)]
  exact (abs_add_le _ _).trans (add_le_add hret hbad)

/-- Variación de un monomio de grado m en componentes uniformemente controladas,
con m sumandos en la fórmula telescópica. -/
theorem diferencia_producto_acotado {ι : Type*} [Fintype ι] (u v : ι → ℝ) {D M : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hu : ∀ i, |u i| ≤ M) (hv : ∀ i, |v i| ≤ M)
    (hd : ∀ i, |u i-v i| ≤ D) :
    |(∏ i, u i) - ∏ i, v i| ≤ (Fintype.card ι : ℝ)*D*M^(Fintype.card ι-1) := by
  classical
  suffices h : ∀ s : Finset ι, |(∏ i ∈ s, u i) - ∏ i ∈ s, v i| ≤
      (s.card : ℝ)*D*M^(s.card-1) by simpa using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha]
    by_cases hs : s = ∅
    · simpa [hs] using hd a
    have hpos : 1 ≤ s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
    have hp : |∏ i ∈ s, v i| ≤ M^s.card := by
      rw [Finset.abs_prod]
      simpa using (Finset.prod_le_prod (fun i _ => abs_nonneg (v i)) (fun i _ => hv i) :
        (∏ i ∈ s, |v i|) ≤ ∏ _i ∈ s, M)
    have he (x y A B : ℝ) : x*A-y*B = x*(A-B)+(x-y)*B := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul (hu a) ih (abs_nonneg _) hM)
      (mul_le_mul (hd a) hp (abs_nonneg _) hD)).trans_eq
    have hpow : M * M^(s.card-1) = M^s.card := by
      rw [← pow_succ',Nat.sub_add_cancel hpos]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [show M*((s.card:ℝ)*D*M^(s.card-1))=(s.card:ℝ)*D*(M*M^(s.card-1)) by ring,hpow]
    ring

/-- Cota simultánea para el cambio de todas las entradas, los índices que
desaparecen y el prefactor del monomio [A.17, pasos 1–3]. -/
theorem cambio_monomio_por_inyeccion {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (f : κ ↪ ι) (X : ι → μ → ℝ) (Y : κ → μ → ℝ) {D M a b : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hX : ∀ i l, |X i l| ≤ M) (hY : ∀ j l, |Y j l| ≤ M)
    (hc : ∀ j l, |X (f j) l - Y j l| ≤ D) :
    |a*(∑ i, ∏ l, X i l)-b*(∑ j, ∏ l, Y j l)| ≤
      |a| * ((Fintype.card κ:ℝ) * ((Fintype.card μ:ℝ)*D*M^(Fintype.card μ-1)) +
        ((Fintype.card ι:ℝ)-(Fintype.card κ:ℝ))*M^Fintype.card μ) +
      |a-b| * ((Fintype.card κ:ℝ)*M^Fintype.card μ) := by
  classical
  have hprod {z : μ → ℝ} (hz : ∀ l, |z l| ≤ M) : |∏ l, z l| ≤ M^Fintype.card μ := by
    rw [Finset.abs_prod]
    simpa using (Finset.prod_le_prod (fun l _ => abs_nonneg (z l)) (fun l _ => hz l) :
      (∏ l, |z l|) ≤ ∏ _l : μ, M)
  have hmain := suma_por_inyeccion f (fun i => ∏ l, X i l) (fun j => ∏ l, Y j l)
    (fun j => diferencia_producto_acotado _ _ hD hM (hX (f j)) (hY j) (hc j))
    (fun i => hprod (hX i))
  have hsecondary := (abs_sum_le_sum_abs (fun j => ∏ l, Y j l) univ).trans
    (sum_le_sum (fun j _ => hprod (hY j)))
  simp only [sum_const,card_univ,nsmul_eq_mul] at hsecondary
  have he (u v : ℝ) : a*u-b*v = a*(u-v)+(a-b)*v := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hmain (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hsecondary (abs_nonneg _))

end Erdos725.Articulo2
