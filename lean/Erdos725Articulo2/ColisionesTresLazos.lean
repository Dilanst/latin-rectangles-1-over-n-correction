import Erdos725Articulo2.PerturbacionClaseDos

open Finset

namespace Erdos725.Articulo2

attribute [local instance] Classical.propDecidable

private def equivalenciaInyectivas (α β : Type*) : {f : α→β // Function.Injective f} ≃ (α ↪ β) where
  toFun f := ⟨f.val,f.property⟩
  invFun f := ⟨f.toFun,f.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Número de asignaciones de líneas que repiten al menos una etiqueta,
para los cuatro tamaños de soporte posibles en exceso dos. -/
theorem colisiones_soporte_cuatro {ι : Type*} [Fintype ι] {v : ℕ} (hv : v≤4) (hn : 4≤Fintype.card ι) :
    (Fintype.card {f : Fin v→ι // ¬Function.Injective f}:ℝ)≤6*(Fintype.card ι:ℝ)^(v-1) := by
  classical
  let N := Fintype.card ι
  have hinj : Fintype.card {f : Fin v→ι // Function.Injective f}=N.descFactorial v := by
    rw [Fintype.card_congr (equivalenciaInyectivas (Fin v) ι),Fintype.card_embedding_eq,Fintype.card_fin]
  have hbad := Fintype.card_subtype_compl (fun f : Fin v→ι => Function.Injective f)
  rw [Fintype.card_fun,Fintype.card_fin,hinj] at hbad
  have hle : N.descFactorial v≤N^v := by
    rw [←hinj]
    convert Fintype.card_le_of_injective (fun f : {f : Fin v→ι // Function.Injective f} => f.val)
      Subtype.val_injective using 1
    simp [N]
  have hN : 4≤N := hn
  have hNr : (4:ℝ)≤N := by exact_mod_cast hN
  rw [hbad,Nat.cast_sub hle,Nat.cast_pow]
  change (N:ℝ)^v-(N.descFactorial v:ℝ)≤6*(N:ℝ)^(v-1)
  interval_cases v <;> norm_num [Nat.descFactorial_succ,Nat.cast_sub (show 1≤N by omega),
    Nat.cast_sub (show 2≤N by omega),Nat.cast_sub (show 3≤N by omega)] <;>
    nlinarith only [hNr,sq_nonneg (N:ℝ),mul_nonneg (show 0≤(N:ℝ) by positivity) (show 0≤(N:ℝ)-1 by linarith)]

/-- Al pasar de etiquetas inyectivas a libres, el coste absoluto de cualquier
patrón de exceso dos, conectado o desconectado, es O(n⁻³). -/
theorem error_colisiones_tres_lazos {ι : Type*} [Fintype ι] {n v : ℕ} (hn : 2≤n) (hv : 1≤v) (hv' : v≤4)
    (hc : Fintype.card ι=2*n) (f : (Fin v→ι)→ℝ) {C : ℝ} (hC : 0≤C)
    (hf : ∀ x, |f x|≤C/(n:ℝ)^(v+2)) :
    |(∑ x, f x)-(∑ x : {x : Fin v→ι // Function.Injective x}, f x.val)|≤48*C/(n:ℝ)^3 := by
  classical
  let P (x : Fin v→ι) := Function.Injective x
  have hsplit := Fintype.sum_subtype_add_sum_subtype (p:=P) f
  have hid : (∑ x, f x)-(∑ x : {x : Fin v→ι // Function.Injective x}, f x.val)=
      ∑ x : {x : Fin v→ι // ¬Function.Injective x}, f x.val := by rw [←hsplit,add_sub_cancel_left]
  rw [hid]
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun x _ => hf x.val)).trans _)
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have h4 : 4≤Fintype.card ι := hc ▸ (by omega : 4≤2*n)
  apply (mul_le_mul_of_nonneg_right (colisiones_soporte_cuatro hv' h4) (div_nonneg hC (by positivity))).trans
  rw [hc,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  have h2 : (2:ℝ)^(v-1)≤8 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show v-1≤3 by omega)).trans_eq (by norm_num)
  have hh : 6*(2:ℝ)^(v-1)*((n:ℝ)^(v-1))≤48*((n:ℝ)^(v-1)) := by gcongr; linarith
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right hh (div_nonneg hC (by positivity))).trans_eq
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  rw [show v+2=(v-1)+3 by omega,pow_add]
  field_simp

end Erdos725.Articulo2
