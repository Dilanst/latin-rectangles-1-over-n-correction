import Erdos725Articulo2.Fidelidad
import Erdos725Articulo2.Covarianza

open Finset Erdos725.Articulo1 Equiv.Perm

namespace Erdos725.Articulo2

variable {n : ℕ}

/-- Soporte de las filas τ y τ ∘ σ, donde σ es el desarreglo relativo. -/
def soporteDosFilas (τ σ : Equiv.Perm (Fin n)) : Soporte n := fun i => {τ i, τ (σ i)}

private def filasPar (u v : Equiv.Perm (Fin n)) : Fin 2 → Equiv.Perm (Fin n) := ![u,v]

private theorem par_latino {u v : Equiv.Perm (Fin n)} (h : ∀ i, u i ≠ v i) :
    EsLatino (filasPar u v) := by
  intro r t hrt
  fin_cases r <;> fin_cases t <;> simp_all [filasPar, ne_comm]

private theorem simbolos_par (u v : Equiv.Perm (Fin n)) (i : Fin n) :
    Simbolos (filasPar u v) i = {u i, v i} := by
  ext s
  simp [Simbolos, Fin.exists_fin_two, filasPar, eq_comm]

private noncomputable def colorCiclo (σ : Equiv.Perm (Fin n)) (h : ∀ i, σ i ≠ i)
    (i : Fin n) : σ.cycleFactorsFinset :=
  ⟨σ.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (h i))⟩

private theorem color_aplica (σ : Equiv.Perm (Fin n)) (h : ∀ i, σ i ≠ i) (i : Fin n) :
    colorCiclo σ h (σ i) = colorCiclo σ h i := Subtype.ext (cycleOf_self_apply _ _)

private theorem color_sobreyectivo (σ : Equiv.Perm (Fin n)) (h : ∀ i, σ i ≠ i) :
    Function.Surjective (colorCiclo σ h) := by
  intro c
  obtain ⟨i, hi⟩ := (mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
  exact ⟨i, Subtype.ext (cycle_is_cycleOf hi c.property).symm⟩

/-- En cada órbita se elige la identidad o la restricción de σ. -/
private noncomputable def elegirFila (σ : Equiv.Perm (Fin n)) (b : Fin n → Bool)
    (h : ∀ i, b (σ i) = b i) : Equiv.Perm (Fin n) where
  toFun i := if b i then σ i else i
  invFun i := if b i then σ.symm i else i
  left_inv i := by cases hb : b i <;> simp [hb, h]
  right_inv i := by
    have hs : b (σ.symm i) = b i := by simpa only [σ.apply_symm_apply] using (h (σ.symm i)).symm
    cases hb : b i <;> simp [hb, hs]

private theorem eleccion_constante {σ u : Equiv.Perm (Fin n)} (hσ : ∀ i, σ i ≠ i)
    (hu : ∀ i, u i = i ∨ u i = σ i) {i j : Fin n} (hij : σ.SameCycle i j) :
    u i = σ i → u j = σ j := by
  have step (k : Fin n) (hk : u k = σ k) : u (σ k) = σ (σ k) := by
    rcases hu (σ k) with he | he
    · exact (hσ k (u.injective (he.trans hk.symm))).elim
    · exact he
  obtain ⟨k, rfl⟩ := hij.exists_nat_pow_eq
  clear hij
  intro hi
  induction k with
  | zero => simpa
  | succ k ih => simpa only [pow_succ', mul_apply] using step _ ih

/-- La fibra física de un soporte con desarreglo relativo σ tiene exactamente
dos elecciones independientes por ciclo [apoyo.tex, 5–8]. -/
theorem realizaSoporte_dos_filas (τ σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) :
    realizaSoporte 2 (soporteDosFilas τ σ) = 2^σ.cycleType.card := by
  classical
  let C := colorCiclo σ hσ
  let S := (Lat 2 n).filter fun R => ∀ i, Simbolos R i = soporteDosFilas τ σ i
  let u (b : σ.cycleFactorsFinset → Bool) :=
    elegirFila σ (fun i => b (C i)) (fun i => congrArg b (color_aplica σ hσ i))
  let v (b : σ.cycleFactorsFinset → Bool) :=
    elegirFila σ (fun i => !(b (C i))) (fun i => congrArg (fun c => !(b c)) (color_aplica σ hσ i))
  let F (b : σ.cycleFactorsFinset → Bool) := filasPar ((u b).trans τ) ((v b).trans τ)
  have hu (b : σ.cycleFactorsFinset → Bool) (i : Fin n) :
      (u b) i = if b (C i) then σ i else i := rfl
  have hv (b : σ.cycleFactorsFinset → Bool) (i : Fin n) :
      (v b) i = if !(b (C i)) then σ i else i := rfl
  have hF (b : σ.cycleFactorsFinset → Bool) : F b ∈ S := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, par_latino (fun i => ?_)⟩, fun i => ?_⟩
    · change τ (u b i) ≠ τ (v b i)
      cases hb : b (C i) <;> simp [hu,hv,hb,hσ i, (hσ i).symm]
    · rw [show Simbolos (F b) i = _ from simbolos_par _ _ i]
      cases hb : b (C i) <;> simp [hu,hv,hb,soporteDosFilas, Finset.pair_comm]
  let F' (b : σ.cycleFactorsFinset → Bool) : S := ⟨F b, hF b⟩
  have hinj : Function.Injective F' := by
    intro b b' he
    funext c
    obtain ⟨i, hi⟩ := color_sobreyectivo σ hσ c
    have he0 := congrArg (fun R : ↥S => R.val 0 i) he
    change τ (u b i) = τ (u b' i) at he0
    have hu' := τ.injective he0
    change C i = c at hi
    cases hb : b c <;> cases hb' : b' c <;> simp_all [hσ i,(hσ i).symm]
  have hsurj : Function.Surjective F' := by
    intro R
    obtain ⟨hR, hs⟩ := mem_filter.mp R.property
    have hr := (mem_filter.mp hR).2
    let p := (R.val 0).trans τ.symm
    have hopt (k : Fin 2) (i : Fin n) : R.val k i = τ i ∨ R.val k i = τ (σ i) := by
      have hm : R.val k i ∈ Simbolos R.val i := mem_image_of_mem _ (mem_univ k)
      rw [hs i] at hm
      simpa [soporteDosFilas] using hm
    have hp (i : Fin n) : p i = i ∨ p i = σ i := by
      rcases hopt 0 i with he | he <;> simp [p,he]
    let rep := Function.surjInv (color_sobreyectivo σ hσ)
    have hrep (c : σ.cycleFactorsFinset) : C (rep c) = c :=
      Function.rightInverse_surjInv (color_sobreyectivo σ hσ) c
    let b (c : σ.cycleFactorsFinset) := decide (p (rep c) = σ (rep c))
    have hb (i : Fin n) : b (C i) = true ↔ p i = σ i := by
      have hsc : σ.SameCycle (rep (C i)) i :=
        (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr (hσ _)) (mem_support.mpr (hσ _))).mpr
          (congrArg Subtype.val (hrep (C i)))
      exact decide_eq_true_iff.trans
        ⟨eleccion_constante hσ hp hsc, eleccion_constante hσ hp hsc.symm⟩
    have h0 (i : Fin n) : τ (u b i) = R.val 0 i := by
      rw [hu]
      split_ifs with h
      · exact (τ.symm_apply_eq.mp ((hb i).mp h)).symm
      · have hf := (hp i).resolve_right (fun h' => h ((hb i).mpr h'))
        exact (τ.symm_apply_eq.mp hf).symm
    refine ⟨b, Subtype.ext (funext (fun k => Equiv.ext (fun i => ?_)))⟩
    fin_cases k
    · exact h0 i
    · change τ (v b i) = R.val 1 i
      have hne : τ (u b i) ≠ R.val 1 i := (h0 i) ▸ hr 0 1 (by decide) i
      cases hbi : b (C i) <;> rcases hopt 1 i with e | e <;>
        simp_all
  have hcard := Fintype.card_congr (Equiv.ofBijective F' ⟨hinj,hsurj⟩)
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Equiv.Perm.cycleType_def,
    Multiset.card_map, S, realizaSoporte] using hcard.symm

private theorem empareja_regular {d : ℕ} (hd : 0 < d) {G : Soporte n}
    (hG : G ∈ soportesRegulares d n) : ∃ τ : Equiv.Perm (Fin n), ∀ i, τ i ∈ G i := by
  obtain ⟨hcol, hsimb⟩ := (mem_filter.mp hG).2
  have hh (s : Finset (Fin n)) : s.card ≤ (s.biUnion G).card := by
    let v := s.biUnion G
    have he (i : Fin n) (hi : i ∈ s) : v.filter (fun j => j ∈ G i) = G i := by
      ext j
      exact ⟨fun h => (mem_filter.mp h).2, fun hj => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, hi, hj⟩, hj⟩⟩
    have hc : s.card*d ≤ v.card*d := calc
      _ = ∑ _i ∈ s, d := by simp
      _ = ∑ i ∈ s, ∑ j ∈ v, if j ∈ G i then 1 else 0 := by
        apply sum_congr rfl
        intro i hi
        rw [← card_filter, he i hi, hcol]
      _ = ∑ j ∈ v, ∑ i ∈ s, if j ∈ G i then 1 else 0 := sum_comm
      _ ≤ ∑ _j ∈ v, d := by
        apply sum_le_sum
        intro j _
        rw [← card_filter, ← hsimb j]
        exact card_le_card (filter_subset_filter _ (subset_univ s))
      _ = _ := by simp
    exact Nat.le_of_mul_le_mul_right hc hd
  obtain ⟨f, hf, h⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' G).mp hh
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), h⟩

/-- Todo soporte regular de grado dos admite una descomposición inicial. -/
theorem existe_soporteDosFilas {G : Soporte n} (hG : G ∈ soportesRegulares 2 n) :
    ∃ τ σ : Equiv.Perm (Fin n), (∀ i, σ i ≠ i) ∧ G = soporteDosFilas τ σ := by
  obtain ⟨τ, hτ⟩ := empareja_regular (by decide : 0 < 2) hG
  obtain ⟨hcol, hsimb⟩ := (mem_filter.mp hG).2
  let H (i : Fin n) := (G i).erase (τ i)
  have hH : H ∈ soportesRegulares 1 n := by
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_, fun s => ?_⟩
    · simp [H, card_erase_of_mem (hτ i), hcol]
    · have hset : (univ.filter fun i => s ∈ H i) =
          (univ.filter fun i => s ∈ G i).erase (τ.symm s) := by
        ext i
        simp only [H, mem_filter, mem_univ, true_and, mem_erase]
        exact and_congr ((eq_comm.trans τ.apply_eq_iff_eq_symm_apply).not) Iff.rfl
      rw [hset, card_erase_of_mem, hsimb]
      exact mem_filter.mpr ⟨mem_univ _, by simpa only [τ.apply_symm_apply] using hτ (τ.symm s)⟩
  obtain ⟨υ, hυ⟩ := empareja_regular (by decide : 0 < 1) hH
  refine ⟨τ, υ.trans τ.symm, fun i hi => (ne_of_mem_erase (hυ i)) (τ.symm_apply_eq.mp hi), ?_⟩
  funext i
  change G i = {τ i, τ (τ.symm (υ i))}
  rw [τ.apply_symm_apply]
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (hτ i) (singleton_subset_iff.mpr (mem_of_mem_erase (hυ i)))
  · simp [hcol, (ne_of_mem_erase (hυ i)).symm]

private noncomputable def parametrizaDosFilas (n : ℕ) :
    (Equiv.Perm (Fin n) × ↥(desarreglos n)) ≃ ↥(Lat 2 n) where
  toFun p := ⟨filasPar p.1 (p.2.val.trans p.1), mem_filter.mpr ⟨mem_univ _, par_latino
    (fun i => p.1.injective.ne ((mem_filter.mp p.2.property).2 i).symm)⟩⟩
  invFun R := ⟨R.val 0, ⟨(R.val 1).trans (R.val 0).symm, mem_filter.mpr ⟨mem_univ _,
    fun i hi => (mem_filter.mp R.property).2 1 0 (by decide) i ((R.val 0).symm_apply_eq.mp hi)⟩⟩⟩
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact Equiv.ext (fun i => p.1.symm_apply_apply _)
  right_inv R := by
    apply Subtype.ext
    funext k
    fin_cases k
    · rfl
    · exact Equiv.ext (fun i => (R.val 0).apply_symm_apply _)

private theorem simbolos_parametriza (p : Equiv.Perm (Fin n) × ↥(desarreglos n)) :
    Simbolos (parametrizaDosFilas n p).val = soporteDosFilas p.1 p.2.val :=
  funext (simbolos_par _ _)

/-- Una fila que evita el soporte se transforma, al aplicar τ⁻¹, en una
permutación que evita simultáneamente la identidad y σ [apoyo.tex, 3–5]. -/
theorem evita_soporteDosFilas (τ σ : Equiv.Perm (Fin n)) :
    evitaSoporte 1 (soporteDosFilas τ σ) = filasAdmisibles σ := by
  let T := (univ.filter fun π : Equiv.Perm (Fin n) => ∀ i, π i ≠ i ∧ π i ≠ σ i)
  let S := (Lat 1 n).filter fun R => ∀ k i, R k i ∉ soporteDosFilas τ σ i
  let e : ↥T ≃ ↥S := {
    toFun := fun π => ⟨fun _ => π.val.trans τ, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      fun k j h => (h (Subsingleton.elim k j)).elim⟩, fun _ i => by
        simpa [soporteDosFilas] using (mem_filter.mp π.property).2 i⟩⟩
    invFun := fun R => ⟨(R.val 0).trans τ.symm, mem_filter.mpr ⟨mem_univ _, fun i => by
      have h := (mem_filter.mp R.property).2 0 i
      simpa [soporteDosFilas, Equiv.symm_apply_eq] using h⟩⟩
    left_inv := fun π => Subtype.ext (Equiv.ext fun i => τ.symm_apply_apply _)
    right_inv := fun R => Subtype.ext (funext fun k => Equiv.ext fun i => by
      change τ (τ.symm (R.val 0 i)) = R.val k i
      rw [τ.apply_symm_apply, Subsingleton.elim k 0]) }
  simpa only [Fintype.card_coe] using (Fintype.card_congr e).symm

private theorem media_dos_filas (f : Soporte n → ℝ) (v : Equiv.Perm (Fin n) → ℝ)
    (hv : ∀ τ σ, σ ∈ desarreglos n → f (soporteDosFilas τ σ) = v σ) :
    mediaLatina 2 f = mediaDesarreglos n 1 v := by
  let e := parametrizaDosFilas n
  have hnum : (∑ R ∈ Lat 2 n, f (Simbolos R)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ σ ∈ desarreglos n, v σ := by
    calc
      _ = ∑ R : ↥(Lat 2 n), f (Simbolos R.val) := (sum_coe_sort _ _).symm
      _ = ∑ p, f (Simbolos (e p).val) := (e.sum_comp (fun R => f (Simbolos R.val))).symm
      _ = ∑ p : Equiv.Perm (Fin n) × ↥(desarreglos n), v p.2.val := by
        apply sum_congr rfl
        intro p _
        rw [show Simbolos (e p).val = _ from simbolos_parametriza p, hv _ _ p.2.property]
      _ = _ := by rw [Fintype.sum_prod_type]; simp only [sum_const, card_univ, nsmul_eq_mul];
                  rw [sum_coe_sort]
  have hsize : L 2 n = Fintype.card (Equiv.Perm (Fin n)) * (desarreglos n).card := by
    simpa only [L, Fintype.card_coe, Fintype.card_prod] using (Fintype.card_congr e).symm
  rw [mediaLatina_eq_media_rectangulos, mediaLat, hnum, hsize, Nat.cast_mul, mediaDesarreglos_uno]
  exact mul_div_mul_left _ _ (by exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin n))).ne')

private theorem media_uniforme_dos_filas (hn : 2 ≤ n) (f : Soporte n → ℝ)
    (v : Equiv.Perm (Fin n) → ℝ)
    (hv : ∀ τ σ, σ ∈ desarreglos n → f (soporteDosFilas τ σ) = v σ) :
    mediaUniforme 2 f = mediaDesarreglos n (1/2) v := by
  let A (G : Soporte n) := (realizaSoporte 2 G : ℝ)
  have hA (G : Soporte n) (hG : G ∈ soportesRegulares 2 n) : A G ≠ 0 := by
    obtain ⟨τ, σ, hσ, rfl⟩ := existe_soporteDosFilas hG
    simp [A, realizaSoporte_dos_filas τ σ hσ]
  have hcan (φ : Soporte n → ℝ) :
      mediaLatina 2 (fun G => φ G / A G) = (∑ G ∈ soportesRegulares 2 n, φ G) / (L 2 n : ℝ) := by
    unfold mediaLatina
    congr 1
    apply sum_congr rfl
    intro G hG
    change A G * (φ G / A G) = φ G
    field_simp [hA G hG]
  have hL : (L 2 n : ℝ) ≠ 0 := by exact_mod_cast (L_pos 2 n hn).ne'
  have hU : mediaUniforme 2 f =
      mediaLatina 2 (fun G => f G/A G) / mediaLatina 2 (fun G => 1/A G) := by
    rw [hcan, hcan (fun _ => 1), div_div_div_cancel_right₀ hL]
    simp [mediaUniforme, numeroSoportes]
  have hice (τ σ : Equiv.Perm (Fin n)) (hσ : σ ∈ desarreglos n) :
      1/A (soporteDosFilas τ σ) = (1/2:ℝ)^σ.cycleType.card := by
    simp [A, realizaSoporte_dos_filas τ σ ((mem_filter.mp hσ).2)]
  have h1 := media_dos_filas (fun G => 1/A G) (fun σ => (1/2:ℝ)^σ.cycleType.card) hice
  have hf := media_dos_filas (fun G => f G / A G) (fun σ => (1/2:ℝ)^σ.cycleType.card * v σ)
    (fun τ σ hσ => by dsimp only; rw [hv τ σ hσ, ← hice τ σ hσ]; ring)
  have hD : ((desarreglos n).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (desarreglos_no_vacio hn)).ne'
  rw [hU,h1,hf,mediaDesarreglos_uno,mediaDesarreglos_uno, div_div_div_cancel_right₀ hD]
  rfl

/-- Identidad exacta de las dos leyes de ciclos [apoyo.tex, 3–9]. -/
theorem Q_dos_una_eq_medias {n : ℕ} (hn : 3 ≤ n) :
    Q 2 1 n = mediaFilas n 1 / mediaFilas n (1/2) := by
  rw [Q_eq_cociente_medias (show 2+1 ≤ n from hn)]
  have hv (τ σ : Equiv.Perm (Fin n)) (_ : σ ∈ desarreglos n) :
      (evitaSoporte 1 (soporteDosFilas τ σ) : ℝ) = filasAdmisibles σ := by
    rw [evita_soporteDosFilas]
  rw [media_dos_filas (fun G => (evitaSoporte 1 G : ℝ)) _ hv,
    media_uniforme_dos_filas (by omega) (fun G => (evitaSoporte 1 G : ℝ)) _ hv]
  rfl

end Erdos725.Articulo2
