import Erdos725Articulo2.TorresOrientadas

open Finset Matrix Equiv.Perm

namespace Erdos725.Articulo2

variable {n : ℕ} {K : Type*} [CommSemiring K]

/-- Contracción de una matriz binaria a lo largo de una permutación de columnas. -/
noncomputable def contraccionCiclos (σ : Equiv.Perm (Fin n)) (T : Matrix Bool Bool K) : K :=
  ∑ b : Fin n → Bool, ∏ i : Fin n, T (b i) (b (σ i))

private theorem contraccion_producto (σ : Equiv.Perm (Fin n)) (A B : Matrix Bool Bool K) :
    contraccionCiclos σ (A*B) = contraccionCiclos σ (B*A) := by
  let e := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
  have he (b : Fin n → Bool) (i : Fin n) : (e b) i = b (σ i) := rfl
  simp only [contraccionCiclos, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← Equiv.sum_comp e (fun a : Fin n → Bool =>
    (∏ i, B (b i) (a i)) * ∏ i, A (a i) (b (σ i)))]
  apply sum_congr rfl
  intro a _
  simp only [he]
  rw [Equiv.prod_comp σ (fun i => A (a i) (b i)),mul_comm]

private theorem contraccion_diagonal (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) (v : Bool → K) :
    contraccionCiclos σ (Matrix.diagonal v) =
    ∏ c : σ.cycleFactorsFinset, ((v false)^c.val.support.card+(v true)^c.val.support.card) := by
  classical
  let C (i : Fin n) : σ.cycleFactorsFinset :=
    ⟨σ.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (hσ i))⟩
  have hC (i : Fin n) : C (σ i)=C i := Subtype.ext (cycleOf_self_apply _ _)
  have hs : Function.Surjective C := by
    intro c
    obtain ⟨i,hi⟩ := (mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
    exact ⟨i,Subtype.ext (cycle_is_cycleOf hi c.property).symm⟩
  let S := univ.filter fun b : Fin n → Bool => ∀ i, b (σ i)=b i
  have he : contraccionCiclos σ (Matrix.diagonal v) =
      ∑ b ∈ S, ∏ i, v (b i) := by
    dsimp only [S,contraccionCiclos]
    rw [sum_filter]
    apply sum_congr rfl
    intro b _
    split_ifs with hb
    · simp [hb]
    · push_neg at hb
      obtain ⟨i,hi⟩ := hb
      exact prod_eq_zero (mem_univ i) (Matrix.diagonal_apply_ne _ hi.symm)
  let F (a : σ.cycleFactorsFinset → Bool) : ↥S :=
    ⟨fun i => a (C i),mem_filter.mpr ⟨mem_univ _,fun i => congrArg a (hC i)⟩⟩
  have hinj : Function.Injective F := by
    intro a b he
    funext c
    obtain ⟨i,rfl⟩ := hs c
    exact congrArg (fun d : ↥S => d.val i) he
  have hsurj : Function.Surjective F := by
    intro b
    have hb := (mem_filter.mp b.property).2
    let rep := Function.surjInv hs
    have hr (c) : C (rep c) = c := Function.rightInverse_surjInv hs c
    refine ⟨fun c => b.val (rep c),Subtype.ext (funext fun i => ?_)⟩
    have hsc : σ.SameCycle (rep (C i)) i :=
      (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr (hσ _)) (mem_support.mpr (hσ _))).mpr
        (congrArg Subtype.val (hr (C i)))
    obtain ⟨k,hk⟩ := hsc.exists_nat_pow_eq
    have hf (j : Fin n) (k : ℕ) : b.val ((σ^k) j) = b.val j := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,hb,ih]
    exact (hf _ k).symm.trans (congrArg b.val hk)
  have hprod (a : σ.cycleFactorsFinset → Bool) : (∏ i, v (a (C i))) =
      ∏ c : σ.cycleFactorsFinset, (v (a c))^c.val.support.card := by
    rw [← prod_fiberwise_of_maps_to' (t := univ) (s := univ) (g := C) (fun _ _ => mem_univ _)
      (fun c => v (a c))]
    apply prod_congr rfl
    intro c _
    have hh : univ.filter (fun i => C i=c) = c.val.support := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      exact Subtype.ext_iff.trans (eq_comm.trans (σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ c.property i))
    rw [hh,prod_const]
  let e := Equiv.ofBijective F ⟨hinj,hsurj⟩
  calc
    _ = ∑ b : ↥S, ∏ i, v (b.val i) := he.trans (sum_coe_sort S (fun b => ∏ i, v (b i))).symm
    _ = ∑ a : σ.cycleFactorsFinset → Bool, ∏ i, v (a (C i)) :=
      (Equiv.sum_comp e (fun b : ↥S => ∏ i, v (b.val i))).symm
    _ = _ := by simp only [hprod]
                rw [← Fintype.prod_sum (fun (c : σ.cycleFactorsFinset) (b : Bool) => (v b)^c.val.support.card)]
                simp [add_comm]

/-- Matriz de transferencia de las dos orientaciones. -/
def transferenciaDos {R : Type*} [Ring R] (t : R) : Matrix Bool Bool R :=
  Matrix.of fun b c => if c then -1 else t-(if b then 0 else 1)

/-- Evaluación por ciclos en las dos raíces de producto uno. -/
theorem transferencia_dos_raices {F : Type*} [Field F] (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i)
    (s : F) (hs : s ≠ 0) (hd : s-s⁻¹ ≠ 0) :
    contraccionCiclos σ (transferenciaDos (s+2+s⁻¹)) =
      ∏ c : σ.cycleFactorsFinset, (s^c.val.support.card + (s⁻¹)^c.val.support.card) := by
  let A : Matrix Bool Bool F := Matrix.of fun b c =>
    if b then (if c then 1+s else 1+s⁻¹) else 1
  let B : Matrix Bool Bool F := Matrix.of fun b c =>
    (if b then (if c then 1 else -(1+s⁻¹))
     else (if c then -(s^2) else s^2*(1+s)))/(s^2-1)
  let v : Bool → F := fun b => if b then s⁻¹ else s
  have hden : s^2-1 ≠ 0 := by
    intro h
    apply hd
    field_simp [hs]
    linear_combination h
  have hAB : A*B = transferenciaDos (s+2+s⁻¹) := by
    ext b c
    cases b <;> cases c <;> simp only [Matrix.mul_apply,Fintype.sum_bool,A,B,transferenciaDos,Matrix.of_apply,
      Bool.false_eq_true,↓reduceIte] <;> field_simp [hs,hden] <;> ring
  have hBA : B*A=Matrix.diagonal v := by
    ext b c
    cases b <;> cases c <;> simp [Matrix.mul_apply,A,B,v]
      <;> field_simp [hs,hden] <;> ring
  rw [← hAB,contraccion_producto, hBA,contraccion_diagonal σ hσ]
  rfl

/-- El polinomio de torres físico es la contracción de la matriz de transferencia. -/
theorem polinomioTorresDos_contraccion (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) (t : ℝ) :
    polinomioTorresDos σ t = contraccionCiclos σ (transferenciaDos t) := by
  classical
  let e : Finset (Fin n) ≃ (Fin n → Bool) :=
    { toFun := fun B i => decide (i ∈ B)
      invFun := fun b => univ.filter (fun i => b i)
      left_inv := fun B => by ext; simp
      right_inv := fun b => by funext i; simp }
  rw [polinomioTorresDos_orientado σ hσ,contraccionCiclos,← Equiv.sum_comp e]
  apply sum_congr rfl
  intro B _
  rw [← Equiv.prod_comp σ.symm (fun i => transferenciaDos t (e B i) (e B (σ i)))]
  simp only [Equiv.apply_symm_apply]
  rw [← prod_mul_prod_compl B]
  unfold pesoOrientacion
  congr 1
  · rw [← show (∏ _ ∈ B, (-1:ℝ)) = (-1:ℝ)^B.card by rw [prod_const]]
    apply prod_congr rfl
    intro i hi
    simp [transferenciaDos,e,hi]
  · apply prod_congr rfl
    intro i hi
    have hB := mem_compl.mp hi
    have him : i ∈ B.image σ ↔ σ.symm i ∈ B := by
      constructor
      · rintro h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        simpa using hj
      · intro hj
        exact mem_image.mpr ⟨_,hj,σ.apply_symm_apply i⟩
    by_cases hx : σ.symm i ∈ B <;> simp [transferenciaDos,e,hB,him,hx]

/-- Factorización física del tablero a la derecha del punto de ramificación. -/
theorem polinomioTorresDos_raiz (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) {t : ℝ} (ht : 4 < t) :
    polinomioTorresDos σ t = ∏ c : σ.cycleFactorsFinset,
      ((raizCiclo t)^c.val.support.card+((raizCiclo t)⁻¹)^c.val.support.card) := by
  let s := raizCiclo t
  have hd : 0 ≤ (t-2)^2-4 := by nlinarith [sq_nonneg (t-4)]
  have hs : 1 < s := by dsimp [s,raizCiclo]; linarith [Real.sqrt_nonneg ((t-2)^2-4)]
  have hp : 0 < s := by linarith
  have hroot : s^2+1 = (t-2)*s := by
    dsimp [s,raizCiclo]
    nlinarith [Real.sq_sqrt hd]
  have he : s+2+s⁻¹=t := by field_simp; nlinarith
  have hdiff : s-s⁻¹ ≠ 0 := sub_ne_zero.mpr ((inv_le_one_of_one_le₀ hs.le).trans_lt hs).ne'
  rw [polinomioTorresDos_contraccion σ hσ]
  have tr := transferencia_dos_raices σ hσ s hp.ne' hdiff
  rw [he] at tr
  exact tr


end Erdos725.Articulo2
