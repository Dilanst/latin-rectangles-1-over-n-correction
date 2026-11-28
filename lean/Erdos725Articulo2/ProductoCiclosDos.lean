import Erdos725Articulo2.ContraccionCiclos

open Finset Equiv.Perm

namespace Erdos725.Articulo2

noncomputable def productoTipo (p : Multiset ℕ) (y : ℝ) := (p.map fun l => 1+y^l).prod
private noncomputable def sumaTipo (p : Multiset ℕ) (y : ℝ) := (p.map fun l => y^l).sum

private theorem cotas_suma_tipo (p : Multiset ℕ) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hp : ∀ l ∈ p, 2 ≤ l) :
    let S := sumaTipo p y
    let c (l : ℕ) := (p.count l : ℝ)
    0 ≤ S ∧ c 2*y^2+c 3*y^3 ≤ S ∧
    S ≤ c 2*y^2 + c 3*y^3 + c 4*y^4 + p.card*y^5 ∧
    S ≤ c 2*y^2 + p.card*y^3 ∧ S ≤ p.card*y^2 := by
  dsimp only
  induction p using Multiset.induction_on with
  | empty => simp [sumaTipo]
  | cons l p ih =>
    have hl := hp l (Multiset.mem_cons_self _ _)
    obtain ⟨h0,hlo,hhi,hsh,hs⟩ := ih fun k hk => hp k (Multiset.mem_cons_of_mem hk)
    have hpow (a b : ℕ) (hab : a ≤ b) : y^b ≤ y^a := pow_le_pow_of_le_one hy hy1 hab
    have hnon (a : ℕ) : 0 ≤ y^a := pow_nonneg hy a
    simp only [sumaTipo,Multiset.map_cons,Multiset.sum_cons] at *
    have hA := hpow 2 l hl
    rcases eq_or_ne l 2 with rfl | h2
    · norm_num [Multiset.count_cons]
      repeat' apply And.intro
      all_goals nlinarith [hnon 2,hnon 3,hnon 5]
    have hB := hpow 3 l (by omega)
    rcases eq_or_ne l 3 with rfl | h3
    · norm_num [Multiset.count_cons]
      repeat' apply And.intro
      all_goals nlinarith [hnon 3,hnon 5]
    rcases eq_or_ne l 4 with rfl | h4
    · norm_num [Multiset.count_cons]
      repeat' apply And.intro
      all_goals nlinarith [hnon 4,hnon 5]
    have hC := hpow 5 l (by omega)
    simp [Ne.symm h2,Ne.symm h3,Ne.symm h4]
    repeat' apply And.intro
    all_goals nlinarith [hnon l]

private theorem cota_producto_tipo (p : Multiset ℕ) {y : ℝ} (hy : 0 ≤ y) (hS : sumaTipo p y ≤ 1) :
    1+sumaTipo p y ≤ productoTipo p y ∧ productoTipo p y ≤ 1+sumaTipo p y+(sumaTipo p y)^2 := by
  induction p using Multiset.induction_on with
  | empty => simp [sumaTipo,productoTipo]
  | cons l p ih =>
    let x := y^l
    let S := sumaTipo p y
    let P := productoTipo p y
    have hx : 0 ≤ x := pow_nonneg hy _
    have hs : 0 ≤ S := Multiset.sum_nonneg (by simpa [S,sumaTipo] using (fun l (_ : l ∈ p) => pow_nonneg hy l))
    simp only [sumaTipo,Multiset.map_cons,Multiset.sum_cons] at hS
    change x+S ≤ 1 at hS
    obtain ⟨hL,hU⟩ := ih (by change S ≤ 1; linarith)
    change 1+S ≤ P at hL
    change P ≤ 1+S+S^2 at hU
    simp only [productoTipo,sumaTipo,Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons]
    change 1+(x+S) ≤ (1+x)*P ∧ (1+x)*P ≤ 1+(x+S)+(x+S)^2
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ 1+x by linarith), mul_nonneg hx hs]
    · have hss : S^2 ≤ S := by nlinarith [mul_nonneg hs (show 0 ≤ 1-S by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hU (show 0 ≤ 1+x by linarith),
        mul_le_mul_of_nonneg_left hss hx, sq_nonneg x]

/-- Cota uniforme del producto sobre los ciclos. Los dos observables del término
de grado cuatro se conservan explícitamente hasta tomar la esperanza. -/
theorem producto_tipo_resto (p : Multiset ℕ) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hp : ∀ l ∈ p, 2 ≤ l) (hs : (p.card:ℝ)*y^2 ≤ 1) :
    let c (l : ℕ) := (p.count l : ℝ)
    let r := productoTipo p y-1-c 2*y^2-c 3*y^3
    0 ≤ r ∧ r ≤ (c 4+2*(c 2)^2)*y^4+p.card*y^5+2*(p.card:ℝ)^2*y^6 := by
  dsimp only
  obtain ⟨h0,hlo,hhi,hm,hle⟩ := cotas_suma_tipo p hy hy1 hp
  obtain ⟨hpl,hpu⟩ := cota_producto_tipo p hy (hle.trans hs)
  have hsq := pow_le_pow_left₀ h0 hm 2
  constructor
  · linarith
  · nlinarith [sq_nonneg ((p.count 2:ℝ)*y^2-p.card*y^3)]

/-- Para un desarreglo, la potencia común de la raíz tiene exponente n. -/
theorem polinomioTorresDos_productoTipo {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i)
    {t : ℝ} (ht : 4 < t) : polinomioTorresDos σ t =
    (raizCiclo t)^n * productoTipo σ.cycleType ((raizCiclo t)⁻¹^2) := by
  let s := raizCiclo t
  have hs : 0 < s := by dsimp [s,raizCiclo]; linarith [Real.sqrt_nonneg ((t-2)^2-4)]
  have hfact (k : ℕ) : s^k+(s⁻¹)^k = s^k*(1+(s⁻¹^2)^k) := by
    rw [← pow_mul, mul_comm 2 k,pow_mul, inv_pow]
    field_simp
  have hsum : σ.cycleType.sum = n := by
    rw [sum_cycleType,show σ.support = univ by ext i; simp [hσ i]]
    simp
  have hp (f : ℕ → ℝ) : (σ.cycleType.map f).prod = ∏ c : σ.cycleFactorsFinset, f c.val.support.card := by
    rw [prod_coe_sort σ.cycleFactorsFinset (fun c => f c.support.card)]
    unfold cycleType
    rw [Multiset.map_map]
    rfl
  have hpow (p : Multiset ℕ) : (p.map fun k => s^k).prod = s^p.sum := by
    induction p using Multiset.induction_on with
    | empty => simp
    | cons l p ih => simp [ih,pow_add]
  rw [polinomioTorresDos_raiz σ hσ ht]
  change (∏ c : σ.cycleFactorsFinset, (s^c.val.support.card+(s⁻¹)^c.val.support.card)) = _
  simp_rw [hfact]
  rw [prod_mul_distrib, ← hp (fun k => s^k),hpow,hsum,← hp (fun k => 1+(s⁻¹^2)^k)]
  rfl


end Erdos725.Articulo2
