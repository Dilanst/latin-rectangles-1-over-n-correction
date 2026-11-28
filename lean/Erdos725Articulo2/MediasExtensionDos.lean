import Erdos725Articulo2.RecurrenciaCiclos

open Finset Filter

namespace Erdos725.Articulo2

private theorem masa_retrocede (m k : ℕ) (hm : 2 ≤ m) {w : ℝ} (hw : 0 < w) :
    masaCiclosNormalizada m w ≤ 2^k * masaCiclosNormalizada (m+k) w := by
  induction k with
  | zero => simp
  | succ k ih =>
    let i := m+k
    have hi : 2 ≤ i := by dsimp [i]; omega
    have hiR : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    have hi0 : (0:ℝ) < i := by linarith
    have hg := masaCiclos_pos (n := i+1) (by omega) hw
    have hp : 0 ≤ masaCiclosNormalizada (i-1) w :=
      div_nonneg (sum_nonneg fun σ _ => (pow_pos hw σ.cycleType.card).le) (Nat.cast_nonneg _)
    have hr := recurrencia_masa_ciclos hi hw
    have hstep : masaCiclosNormalizada i w ≤ 2*masaCiclosNormalizada (i+1) w := by
      apply (mul_le_mul_iff_of_pos_left hi0).mp
      nlinarith [mul_nonneg hw.le hp, mul_nonneg (sub_nonneg.mpr hiR) hg.le]
    exact ih.trans ((mul_le_mul_of_nonneg_left hstep (by positivity : (0:ℝ) ≤ 2^k)).trans_eq (by
      dsimp [i]; rw [pow_succ]; ring_nf))

/-- Los dos términos que multiplican n⁻⁸ en el resto puntual tienen esperanza
uniformemente acotada, para las dos leyes de apoyo.tex (y para 0<w≤1). -/
theorem momentos_resto_dos_filas {n : ℕ} (hn : 6 ≤ n) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    mediaCiclos n 4 w ≤ 4 ∧
    mediaDesarreglos n w (fun σ => (σ.cycleType.count 2 : ℝ)^2) ≤ 6 := by
  let g (k : ℕ) := masaCiclosNormalizada k w
  have hg : 0 < g n := masaCiclos_pos (by omega) hw
  have h (k : ℕ) (hk : k+2 ≤ n) : g (n-k) ≤ 2^k * g n := by
    simpa [g, Nat.sub_add_cancel (show k ≤ n by omega)] using masa_retrocede (n-k) k (by omega) hw
  have h₂ := h 2 (by omega)
  have h₄ := h 4 (by omega)
  norm_num at h₂ h₄
  have h2w : w/2 ≤ 1/2 := by linarith
  have h4w : w/4 ≤ 1/4 := by linarith
  have hg4 : 0 ≤ g (n-4) := (masaCiclos_pos (by omega) hw).le
  have hg2 : 0 ≤ g (n-2) := (masaCiclos_pos (by omega) hw).le
  constructor
  · rw [media_ciclos_marcados (by decide : 2 ≤ 4) (by omega) w]
    change (w/4)*g (n-4)/g n ≤ 4
    rw [div_le_iff₀ hg]
    calc
      _ ≤ (1/4)*(16*g n) := by gcongr
      _ = _ := by ring
  · rw [segundo_momento_ciclos (by decide : 2 ≤ 2) (by omega),media_ciclos_marcados (by decide : 2 ≤ 2) (by omega)]
    change (w/2)*g (n-2)/g n + (w/2)^2*g (n-4)/g n ≤ 6
    rw [← add_div,div_le_iff₀ hg]
    calc
      _ ≤ (1/2)*(4*g n) + (1/2)^2*(16*g n) := by gcongr
      _ = _ := by ring

/-- Forma puntual del lema de expansión de las extensiones [apoyo.tex, 48–55]. -/
def ExpansionPuntualDosFilas : Prop :=
  ∃ n₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ n₀, ∃ η : ℝ,
    η ≤ 100*Real.sqrt n*(12/Real.sqrt n)^n ∧
    ∀ σ ∈ desarreglos n,
      let r := (filasAdmisibles σ : ℝ)/pesoCiclos n - 1 -
        yCiclos n 2*(σ.cycleType.count 2 : ℝ)-yCiclos n 3*(σ.cycleType.count 3 : ℝ);
      -η ≤ r ∧ r ≤ C*((σ.cycleType.count 2 : ℝ)^2 + (σ.cycleType.count 4 : ℝ))/(n:ℝ)^8 +
        C/(n:ℝ)^9 + η

private theorem cola_expansion_dos :
    ∀ᶠ n : ℕ in atTop, 100*Real.sqrt n*(12/Real.sqrt n)^n ≤ 1/(n:ℝ)^8 := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 9 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).const_mul 100
  have he := h.eventually (gt_mem_nhds (by norm_num : (100:ℝ)*0 < 1))
  filter_upwards [he,eventually_ge_atTop 576] with n he hn
  have hn' : (576:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hs := Real.sq_sqrt hn0.le
  have hs0 := Real.sqrt_nonneg (n:ℝ)
  have h24 : 24 ≤ Real.sqrt (n:ℝ) := by nlinarith [sq_nonneg (Real.sqrt (n:ℝ)-24)]
  have hsN : Real.sqrt (n:ℝ) ≤ n := by nlinarith
  have hbase : 12/Real.sqrt (n:ℝ) ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [le_div_iff₀ (pow_pos hn0 _)]
  calc
    _ ≤ (100*(n:ℝ)*(1/2)^n)*(n:ℝ)^8 := by gcongr
    _ = 100*((n:ℝ)^9*(1/2)^n) := by ring
    _ ≤ 1 := he.le

theorem promedio_resto_puntual {n : ℕ} (hn : 6 ≤ n) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    {C η : ℝ} (hC : 0 ≤ C) (hη : η ≤ 1/(n:ℝ)^8)
    (hr : ∀ σ ∈ desarreglos n,
      let r := (filasAdmisibles σ : ℝ)/pesoCiclos n - 1 -
        yCiclos n 2*(σ.cycleType.count 2 : ℝ)-yCiclos n 3*(σ.cycleType.count 3 : ℝ);
      -η ≤ r ∧ r ≤ C*((σ.cycleType.count 2 : ℝ)^2 + (σ.cycleType.count 4 : ℝ))/(n:ℝ)^8 +
        C/(n:ℝ)^9 + η) :
    |mediaFilas n w/pesoCiclos n -
      (1+yCiclos n 2*mediaCiclos n 2 w+yCiclos n 3*mediaCiclos n 3 w)| ≤ (11*C+1)/(n:ℝ)^8 := by
  let S := desarreglos n
  let Z := ∑ σ ∈ S, w^σ.cycleType.card
  let p (σ : Equiv.Perm (Fin n)) := w^σ.cycleType.card/Z
  have hZ : 0 < Z := masa_desarreglos_pos (by omega) hw
  have hp (σ : Equiv.Perm (Fin n)) : 0 ≤ p σ := div_nonneg (by positivity) hZ.le
  have hm (f : Equiv.Perm (Fin n) → ℝ) : (∑ σ ∈ S, p σ * f σ) = mediaDesarreglos n w f := by
    unfold mediaDesarreglos
    rw [sum_div]
    apply sum_congr rfl
    intro σ _
    dsimp [p,Z,S]; ring
  have h1 : (∑ σ ∈ S, p σ) = 1 := by dsimp [p]; rw [← sum_div, div_self hZ.ne']
  let c (k : ℕ) (σ : Equiv.Perm (Fin n)) := (σ.cycleType.count k : ℝ)
  let f (σ : Equiv.Perm (Fin n)) := (filasAdmisibles σ : ℝ)
  let y := yCiclos n
  let B := pesoCiclos n
  let r (σ : Equiv.Perm (Fin n)) := f σ/B-1-y 2*c 2 σ-y 3*c 3 σ
  have lo := sum_le_sum (fun σ (hσ : σ ∈ S) => mul_le_mul_of_nonneg_left (hr σ hσ).1 (hp σ))
  have up := sum_le_sum (fun σ (hσ : σ ∈ S) => mul_le_mul_of_nonneg_left (hr σ hσ).2 (hp σ))
  change (∑ σ ∈ S, p σ * (-η)) ≤ ∑ σ ∈ S, p σ*r σ at lo
  change (∑ σ ∈ S, p σ*r σ) ≤
    ∑ σ ∈ S, p σ*(C*((c 2 σ)^2+c 4 σ)/(n:ℝ)^8+C/(n:ℝ)^9+η) at up
  have hsum : (∑ σ ∈ S, p σ*r σ) = mediaFilas n w/B -
      (1+y 2*mediaCiclos n 2 w+y 3*mediaCiclos n 3 w) := by
    have ht (σ) : p σ*r σ = p σ*f σ/B - p σ - y 2*(p σ*c 2 σ) - y 3*(p σ*c 3 σ) := by dsimp [r]; ring
    simp only [ht, sum_sub_distrib, ← sum_div, ← mul_sum, hm, h1, mediaFilas, mediaCiclos, f, c]
    ring
  rw [hsum, ← sum_mul, h1, one_mul] at lo
  rw [hsum] at up
  have hsU (σ) : p σ*(C*((c 2 σ)^2+c 4 σ)/(n:ℝ)^8+C/(n:ℝ)^9+η) =
      C*(p σ*(c 2 σ)^2+p σ*c 4 σ)/(n:ℝ)^8 + p σ*(C/(n:ℝ)^9)+p σ*η := by ring
  have hcst (x : ℝ) : mediaDesarreglos n w (fun _ => x) = x := by
    rw [← hm, ← sum_mul, h1, one_mul]
  simp only [hsU,sum_add_distrib,← sum_div,← mul_sum,hm,hcst] at up
  obtain ⟨h4,h22⟩ := momentos_resto_dos_filas hn hw hw1
  have h8 : 0 < (n:ℝ)^8 := by exact_mod_cast pow_pos (show 0<n by omega) 8
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h9 : C/(n:ℝ)^9 ≤ C/(n:ℝ)^8 := div_le_div_of_nonneg_left hC h8
    (pow_le_pow_right₀ hn1 (by decide : 8 ≤ 9))
  change mediaFilas n w/B - _ ≤ C*(mediaDesarreglos n w (fun σ => (σ.cycleType.count 2:ℝ)^2) +
       mediaCiclos n 4 w)/(n:ℝ)^8 + C/(n:ℝ)^9+η at up
  apply abs_le.mpr
  constructor
  · linarith [div_le_div_of_nonneg_right (show 1 ≤ 11*C+1 by linarith) h8.le]
  · apply up.trans
    calc
      _ ≤ C*(6+4)/(n:ℝ)^8 + C/(n:ℝ)^8 + 1/(n:ℝ)^8 := by gcongr
      _ = _ := by ring

/-- El promedio del resto puntual usa el segundo momento de c₂ y el primer
momento de c₄ para ambas leyes, como en [apoyo.tex, 88–91]. -/
theorem medias21_de_expansion_puntual (h : ExpansionPuntualDosFilas) : HipMedias21 := by
  obtain ⟨N,C,hC,h⟩ := h
  obtain ⟨N',hN'⟩ := eventually_atTop.mp cola_expansion_dos
  refine ⟨max 6 (max N N'),11*C+1,by positivity,?_⟩
  intro n hn w hw
  obtain ⟨η,hη,hr⟩ := h n (by omega)
  apply promedio_resto_puntual (by omega) _ _ hC (hη.trans (hN' n (by omega))) hr <;>
    rcases hw with rfl | rfl <;> norm_num

end Erdos725.Articulo2
