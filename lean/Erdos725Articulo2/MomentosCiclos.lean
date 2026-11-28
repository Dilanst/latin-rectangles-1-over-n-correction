import Erdos725Articulo2.Fidelidad
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Combinatorics.Derangements.Exponential

open Finset Equiv.Perm Filter

namespace Erdos725.Articulo2

/-- Masa de los desarreglos ponderados, dividida por n! [apoyo.tex, 71–83]. -/
noncomputable def masaCiclosNormalizada (n : ℕ) (w : ℝ) : ℝ :=
  (∑ σ ∈ desarreglos n, w^σ.cycleType.card) / (n.factorial : ℝ)

private def tiposCiclos (n : ℕ) := (desarreglos n).image fun σ => σ.cycleType

private theorem mem_desarreglos_suma_tipo {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ ∈ desarreglos n ↔ σ.cycleType.sum = n := by
  have he := @Finset.card_eq_iff_eq_univ (Fin n) _ σ.support
  rw [Fintype.card_fin] at he
  rw [sum_cycleType, he]
  simp [desarreglos, eq_univ_iff_forall, mem_support]

private theorem mem_tipos {n : ℕ} {p : Multiset ℕ} :
    p ∈ tiposCiclos n ↔ p.sum = n ∧ ∀ k ∈ p, 2 ≤ k := by
  constructor
  · rintro hp
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hp
    exact ⟨(mem_desarreglos_suma_tipo σ).mp hσ, fun _ => two_le_of_mem_cycleType⟩
  · rintro ⟨hs,hp⟩
    obtain ⟨σ,hσ⟩ := (exists_with_cycleType_iff (Fin n)).mpr ⟨by simp [hs], hp⟩
    exact mem_image.mpr ⟨σ,(mem_desarreglos_suma_tipo σ).mpr (hσ ▸ hs),hσ⟩

private def zTipo (p : Multiset ℕ) : ℕ := p.prod * ∏ k ∈ p.toFinset, (p.count k).factorial

private theorem zTipo_pos {n : ℕ} {p : Multiset ℕ} (hp : p ∈ tiposCiclos n) : 0 < zTipo p :=
  Nat.mul_pos (Multiset.prod_pos (fun k hk => by have := (mem_tipos.mp hp).2 k hk; omega))
    (prod_pos fun _ _ => Nat.factorial_pos _)

private theorem zTipo_cons (p : Multiset ℕ) (l : ℕ) :
    zTipo (l ::ₘ p) = l*(p.count l+1)*zTipo p := by
  let s := insert l p.toFinset
  have hfact (k : ℕ) :
      ((l ::ₘ p).count k).factorial = (if l=k then p.count l+1 else 1)*(p.count k).factorial := by
    by_cases h : l=k
    · subst k; simp [Nat.factorial_succ]
    · simp [h,Ne.symm h]
  have hs : (∏ k ∈ s, (p.count k).factorial) = ∏ k ∈ p.toFinset, (p.count k).factorial := by
    by_cases hl : l ∈ p.toFinset
    · simp [s,hl]
    · have hz : p.count l = 0 := Multiset.count_eq_zero.mpr (by simpa using hl)
      simp [s,hl,hz]
  have hprod : (∏ k ∈ s, (if l=k then p.count l+1 else 1)) = p.count l+1 := by simp [s]
  rw [zTipo, Multiset.prod_cons, Multiset.toFinset_cons]
  change _ * (∏ k ∈ s, _) = _
  simp_rw [hfact]
  rw [prod_mul_distrib, hprod, hs, zTipo]
  ring

private theorem suma_por_tipos (n : ℕ) (f : Multiset ℕ → ℝ) :
    (∑ σ ∈ desarreglos n, f σ.cycleType) / (n.factorial : ℝ) =
      ∑ p ∈ tiposCiclos n, f p / zTipo p := by
  have hfib (p : Multiset ℕ) (hp : p ∈ tiposCiclos n) :
      ((desarreglos n).filter fun σ => σ.cycleType = p) =
      (univ.filter fun σ : Equiv.Perm (Fin n) => σ.cycleType = p) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_desarreglos_suma_tipo]
    exact ⟨And.right, fun he => ⟨he ▸ (mem_tipos.mp hp).1, he⟩⟩
  have hcount (p : Multiset ℕ) (hp : p ∈ tiposCiclos n) :
      (((desarreglos n).filter fun σ => σ.cycleType = p).card : ℝ) * zTipo p = n.factorial := by
    have h := card_of_cycleType_mul_eq (Fin n) p
    obtain ⟨hs,hp'⟩ := mem_tipos.mp hp
    rw [if_pos ⟨by simp [hs],hp'⟩] at h
    simp only [Fintype.card_fin, hs, Nat.sub_self, Nat.factorial_zero, one_mul] at h
    rw [hfib p hp]
    exact_mod_cast h
  have hs := sum_fiberwise_of_maps_to (fun σ (hσ : σ ∈ desarreglos n) =>
    (mem_image_of_mem (fun σ : Equiv.Perm (Fin n) => σ.cycleType) hσ :
      σ.cycleType ∈ tiposCiclos n)) (fun σ => f σ.cycleType)
  rw [← hs, sum_div]
  apply sum_congr rfl
  intro p hp
  rw [sum_congr rfl (fun σ hσ => congrArg f (mem_filter.mp hσ).2)]
  simp only [sum_const, nsmul_eq_mul]
  have hz : (0:ℝ) < zTipo p := by exact_mod_cast zTipo_pos hp
  have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  apply (div_eq_div_iff hn.ne' hz.ne').mpr
  rw [mul_right_comm, hcount p hp, mul_comm]

private theorem tipos_con_marca {n l : ℕ} (hl : 2 ≤ l) (hn : l ≤ n) :
    (tiposCiclos n).filter (fun p => l ∈ p) = (tiposCiclos (n-l)).image (l ::ₘ ·) := by
  ext p
  constructor
  · intro h
    obtain ⟨hp,hlp⟩ := mem_filter.mp h
    obtain ⟨hs,ht⟩ := mem_tipos.mp hp
    refine mem_image.mpr ⟨p.erase l, mem_tipos.mpr ⟨?_, ?_⟩, Multiset.cons_erase hlp⟩
    · have hh := congrArg Multiset.sum (Multiset.cons_erase hlp)
      simp only [Multiset.sum_cons,hs] at hh
      omega
    · exact fun k hk => ht k (Multiset.mem_of_mem_erase hk)
  · rintro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨hs,ht⟩ := mem_tipos.mp hq
    exact mem_filter.mpr ⟨mem_tipos.mpr ⟨by simp only [Multiset.sum_cons, hs]; omega,
      fun k hk => (Multiset.mem_cons.mp hk).elim (fun h => h ▸ hl) (ht k)⟩, Multiset.mem_cons_self ..⟩

/-- Suma de un observable del tipo cíclico con peso w^c y normalización n!. -/
noncomputable def sumaTipoNormalizada (n : ℕ) (w : ℝ) (F : Multiset ℕ → ℝ) :=
  (∑ σ ∈ desarreglos n, w^σ.cycleType.card * F σ.cycleType)/(n.factorial : ℝ)

/-- Marcar una órbita de longitud l conservando cualquier observable de las órbitas restantes. -/
theorem marca_con_observable {n l : ℕ} (hl : 2 ≤ l) (hn : l ≤ n) (w : ℝ) (F : Multiset ℕ → ℝ) :
    sumaTipoNormalizada n w (fun p => (p.count l : ℝ)*F (p.erase l)) =
      (w/l)*sumaTipoNormalizada (n-l) w F := by
  let f (p : Multiset ℕ) := w^p.card*((p.count l : ℝ)*F (p.erase l))/zTipo p
  have hs : (∑ p ∈ tiposCiclos n, f p) = ∑ p ∈ (tiposCiclos n).filter (fun p => l ∈ p), f p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : l ∈ p <;> simp [hp,f]
  unfold sumaTipoNormalizada
  rw [suma_por_tipos n (fun p => w^p.card*((p.count l : ℝ)*F (p.erase l)))]
  change (∑ p ∈ tiposCiclos n, f p) = _
  rw [hs, tipos_con_marca hl hn, sum_image (fun _ _ _ _ h => (Multiset.cons_inj_right l).mp h)]
  rw [suma_por_tipos _ (fun p => w^p.card*F p), mul_sum]
  apply sum_congr rfl
  intro p hp
  dsimp [f]
  rw [Multiset.card_cons, Multiset.count_cons_self, Multiset.erase_cons_head, zTipo_cons, pow_succ]
  push_cast
  have hLp : (l:ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  have hz : (zTipo p : ℝ) ≠ 0 := by exact_mod_cast (zTipo_pos hp).ne'
  have hc : 0 < (p.count l : ℝ)+1 := by positivity
  field_simp

private theorem suma_tipo_uno (n : ℕ) (w : ℝ) : sumaTipoNormalizada n w (fun _ => 1) =
    masaCiclosNormalizada n w := by simp [sumaTipoNormalizada,masaCiclosNormalizada]

private theorem media_de_suma_tipo (n : ℕ) (w : ℝ) (F : Multiset ℕ → ℝ) :
    mediaDesarreglos n w (fun σ => F σ.cycleType) = sumaTipoNormalizada n w F/masaCiclosNormalizada n w := by
  rw [mediaDesarreglos, sumaTipoNormalizada, masaCiclosNormalizada, div_div_div_cancel_right₀]
  exact_mod_cast (Nat.factorial_pos n).ne'

/-- Marcar un ciclo de longitud l deja un desarreglo de n−l puntos.
La igualdad es exacta también para pesos con masa total nula. -/
theorem media_ciclos_marcados {n l : ℕ} (hl : 2 ≤ l) (hn : l ≤ n) (w : ℝ) :
    mediaCiclos n l w = (w/l) * masaCiclosNormalizada (n-l) w / masaCiclosNormalizada n w := by
  have h := marca_con_observable hl hn w (fun _ => 1)
  simp only [mul_one,suma_tipo_uno] at h
  rw [mediaCiclos, media_de_suma_tipo n w (fun p => (p.count l : ℝ)), h]

/-- Dos marcas distintas dan el segundo momento factorial de c_l. -/
theorem segundo_momento_ciclos {n l : ℕ} (hl : 2 ≤ l) (hn : 2*l ≤ n) (w : ℝ) :
    mediaDesarreglos n w (fun σ => (σ.cycleType.count l : ℝ)^2) = mediaCiclos n l w +
      (w/l)^2 * masaCiclosNormalizada (n-2*l) w / masaCiclosNormalizada n w := by
  have h₁ := marca_con_observable hl (show l ≤ n-l by omega) w (fun _ => 1)
  simp only [mul_one,suma_tipo_uno] at h₁
  have h₂ := marca_con_observable hl (show l ≤ n by omega) w (fun p => (p.count l : ℝ))
  rw [h₁,show n-l-l=n-2*l by omega] at h₂
  have hpoly (p : Multiset ℕ) : (p.count l : ℝ)^2 = (p.count l : ℝ)+(p.count l : ℝ)*((p.erase l).count l : ℝ) := by
    rw [Multiset.count_erase_self]
    cases p.count l <;> push_cast <;> ring
  rw [media_de_suma_tipo n w (fun p => (p.count l : ℝ)^2), mediaCiclos,
    media_de_suma_tipo n w (fun p => (p.count l : ℝ))]
  have he : sumaTipoNormalizada n w (fun p => (p.count l : ℝ)^2) =
      sumaTipoNormalizada n w (fun p => (p.count l : ℝ)) +
      sumaTipoNormalizada n w (fun p => (p.count l : ℝ)*((p.erase l).count l : ℝ)) := by
    simp only [sumaTipoNormalizada,hpoly,mul_add,sum_add_distrib,add_div]
  rw [he,h₂]
  ring

private theorem masa_peso_uno (n : ℕ) :
    masaCiclosNormalizada n 1 = (numDerangements n : ℝ) / n.factorial := by
  have e : ↥(desarreglos n) ≃ derangements (Fin n) :=
    Equiv.subtypeEquivRight (fun σ => by simp [desarreglos, derangements])
  have h : (desarreglos n).card = numDerangements n := by
    rw [← Fintype.card_coe, Fintype.card_congr e, card_derangements_fin_eq_numDerangements]
  simp [masaCiclosNormalizada,h]

private theorem paso_masa_uno (n : ℕ) :
    |masaCiclosNormalizada (n+1) 1 - masaCiclosNormalizada n 1| = 1/((n+1).factorial : ℝ) := by
  have hD : (numDerangements (n+1) : ℝ) =
      ((n:ℝ)+1)*numDerangements n - (-1:ℝ)^n := by exact_mod_cast numDerangements_succ n
  have hF : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have he : masaCiclosNormalizada (n+1) 1 - masaCiclosNormalizada n 1 =
      -((-1:ℝ)^n)/((n+1).factorial : ℝ) := by
    rw [masa_peso_uno, masa_peso_uno, hD, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp
    ring
  rw [he, abs_div, abs_neg, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]

private theorem diferencia_masa_uno (m l : ℕ) :
    |masaCiclosNormalizada (m+l) 1 - masaCiclosNormalizada m 1| ≤ l / (m.factorial : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    calc
      _ ≤ |masaCiclosNormalizada (m+l+1) 1 - masaCiclosNormalizada (m+l) 1| +
          |masaCiclosNormalizada (m+l) 1 - masaCiclosNormalizada m 1| := abs_sub_le .. 
      _ ≤ 1/(m.factorial:ℝ) + (l:ℝ)/m.factorial := by
        rw [paso_masa_uno]
        apply add_le_add _ ih
        apply one_div_le_one_div_of_le (by exact_mod_cast Nat.factorial_pos m)
        exact_mod_cast Nat.factorial_le (show m ≤ m+l+1 by omega)
      _ = _ := by push_cast; ring

/-- Error factorial para la media del número de l-ciclos con peso uno
[apoyo.tex, 73–75]; el umbral y la constante son uniformes en l. -/
theorem media_ciclos_uno_error_factorial :
    ∃ n₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ n₀, ∀ l : ℕ, 2 ≤ l → l ≤ n →
      |mediaCiclos n l 1 - 1/l| ≤ K/((n-l).factorial : ℝ) := by
  let c := Real.exp (-1)/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hb := numDerangements_tendsto_inv_e.eventually (lt_mem_nhds
    (show c < Real.exp (-1) by dsimp [c]; linarith [Real.exp_pos (-1)]))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  refine ⟨N,1/c,by positivity,?_⟩
  intro n hn l hl hln
  have hg : c ≤ masaCiclosNormalizada n 1 := by rw [masa_peso_uno]; exact (hN n hn).le
  have hg0 := hc.trans_le hg
  have hl0 : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hf : (0:ℝ) < (n-l).factorial := by exact_mod_cast Nat.factorial_pos _
  have hd := diferencia_masa_uno (n-l) l
  rw [Nat.sub_add_cancel hln, abs_sub_comm] at hd
  rw [media_ciclos_marcados hl hln, show (1/(l:ℝ))*masaCiclosNormalizada (n-l) 1 /
      masaCiclosNormalizada n 1 - 1/l =
      (masaCiclosNormalizada (n-l) 1 - masaCiclosNormalizada n 1)/(l*masaCiclosNormalizada n 1)
        by field_simp, abs_div, abs_of_pos (mul_pos hl0 hg0)]
  calc
    _ ≤ ((l:ℝ)/(n-l).factorial)/(l*c) := by gcongr
    _ = _ := by field_simp

/-- Para l fijo, el error de peso uno verifica la precisión n⁻⁴ de (D). -/
theorem media_ciclos_uno_error_cuarto {l : ℕ} (hl : 2 ≤ l) :
    ∃ n₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ n₀, |mediaCiclos n l 1 - 1/l| ≤ K/(n:ℝ)^4 := by
  obtain ⟨N,K,hK,h⟩ := media_ciclos_uno_error_factorial
  refine ⟨max N (2*(l+4)), 16*K, by positivity, ?_⟩
  intro n hn
  let m := n-l-4
  have hm : m+4 = n-l := by dsimp [m]; omega
  have hhalf : n ≤ 2*(m+1) := by dsimp [m]; omega
  have hpow : n^4 ≤ 16*(n-l).factorial := calc
    _ ≤ (2*(m+1))^4 := Nat.pow_le_pow_left hhalf _
    _ = 16*(m+1)^4 := by ring
    _ ≤ 16*(m.factorial*(m+1)^4) := by
      gcongr
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ 16*(n-l).factorial := by rw [← hm]; gcongr; exact Nat.factorial_mul_pow_le_factorial
  apply (h n (by omega) l hl (by omega)).trans
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos _) (by positivity)).mpr
  have hp : (n:ℝ)^4 ≤ 16*((n-l).factorial : ℝ) := by exact_mod_cast hpow
  nlinarith [mul_le_mul_of_nonneg_left hp hK]

end Erdos725.Articulo2
