import Erdos725Articulo2.CasillaSegundoF2

open Finset Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2

variable {n : ℕ}

noncomputable def probUnoF2 (M : Fin n → Fin n → Prop) [DecidableRel M] (i j : Fin n) : ℝ :=
  (((Emparejamientos M).filter (fun π => π i=j)).card:ℝ)/(Emparejamientos M).card

noncomputable def probParF2 (M : Fin n → Fin n → Prop) [DecidableRel M] (i j a b : Fin n) : ℝ :=
  (((Emparejamientos M).filter (fun π => π i=j ∧ π a=b)).card:ℝ)/(Emparejamientos M).card

/-- Covarianza de dos celdas compatibles con su término de Green [momentos_d.tex, paso 2]. -/
theorem covarianza_par_greenF2 (hR0 : HipR0) {M₀ γ : ℝ}
    (hM : 1 ≤ M₀) (hγ : 0<γ) (hg : γ≤1) :
    ∃ N C, 0 ≤ C ∧ ∀ n d : ℕ, N ≤ n → 1 ≤ d →
      ∀ (M : Fin n → Fin n → Prop) [DecidableRel M], MascaraRegularClase M d M₀ γ →
      ∀ i s j t, M i s → M j t → i≠j → s≠t →
      let p := (1/(d:ℝ)) • matriz M
      |(d:ℝ)^2*(probParF2 M i s j t-probUnoF2 M i s*probUnoF2 M j t)+
        greenCasillas p (i,s) (j,t)| ≤ C/(n:ℝ)^2 := by
  obtain ⟨N₁,A,hA,h₁⟩ := casilla_segundo_de_R0 hR0 hM hγ hg
  obtain ⟨N₂,B,hB,h₂⟩ := hR0 M₀ γ hM hγ hg
  obtain ⟨N₃,D,h₃⟩ := casillas_por_insercion M₀ γ hM hγ hg
  refine ⟨N₁+N₂+N₃+2,B+2*A+|D|^2,by positivity,?_⟩
  intro n d hn hd M inst hcl i s j t his hjt hij hst p
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2≤n by omega)
  rw [Nat.add_comm] at hk
  subst n
  rcases i.eq_self_or_eq_succAbove j with he|⟨u,rfl⟩
  · exact (hij he.symm).elim
  rcases s.eq_self_or_eq_succAbove t with he|⟨v,rfl⟩
  · exact (hst he.symm).elim
  let N := ((k+2:ℕ):ℝ)
  have hn0 : 0<N := by dsimp [N]; positivity
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hdN : (d:ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast (hcl.1 i).symm.le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))
  let e := (i,s)
  let f := (i.succAbove u,s.succAbove v)
  let w (z : Fin (k+2) × Fin (k+2)) := (d:ℝ)*probUnoF2 M z.1 z.2-1
  let q := probParF2 M i s f.1 f.2
  let g := greenCasillas p e f
  let K := fun z => correccionWard p z
  have herr (z : Fin (k+2) × Fin (k+2)) (hz : M z.1 z.2) : |K z-w z| ≤ A/N^2 := by
    have hh := h₁ k d (by omega) M hcl z.1 z.2 hz
    rw [← prob_casilla_eq_cociente hz] at hh
    rw [abs_sub_comm]
    dsimp only [w,probUnoF2,K,p,N]
    push_cast
    convert hh using 2
    ring
  have hsmall (z : Fin (k+2) × Fin (k+2)) (hz : M z.1 z.2) : |w z| ≤ |D|/N := by
    obtain ⟨θ,hθ,hq⟩ := (h₃ (k+2) d (by omega) M hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2).1 z.1 z.2 hz
    have heq : w z=θ := by
      dsimp [w,probUnoF2]; rw [hq]; field_simp; ring
    rw [heq]
    exact hθ.trans (div_le_div_of_nonneg_right (le_abs_self _) hn0.le)
  have he := herr e his
  have hf := herr f hjt
  have het := hsmall e his
  have hft := hsmall f hjt
  have hpair : |q-(1-g+K e+K f)/(d:ℝ)^2| ≤ B/N^4 := by
    dsimp only [q,probParF2,f,g,K,e,p]
    rw [prob_dos_casillas_eq_cociente his hjt]
    simpa only [N,Nat.cast_add,Nat.cast_ofNat] using (h₂ k d (by omega) M hcl i s his u v hjt).1
  let z := (d:ℝ)^2*q-(1-g+K e+K f)
  have hz : |z| ≤ B/N^2 := by
    rw [show z=(d:ℝ)^2*(q-(1-g+K e+K f)/(d:ℝ)^2) by dsimp [z]; field_simp,abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ N^2 * (B/N^4) := mul_le_mul (pow_le_pow_left₀ hd0.le hdN 2) hpair (abs_nonneg _) (sq_nonneg _)
      _ = _ := by field_simp
  have hcross : |w e*w f| ≤ |D|^2/N^2 := by
    rw [abs_mul]
    exact (mul_le_mul het hft (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hid : (d:ℝ)^2*(q-probUnoF2 M e.1 e.2*probUnoF2 M f.1 f.2)+g =
      z+(K e-w e)+(K f-w f)-w e*w f := by dsimp [z,w]; ring
  change |(d:ℝ)^2*(q-probUnoF2 M e.1 e.2*probUnoF2 M f.1 f.2)+g| ≤ _
  rw [hid]
  change _ ≤ (B+2*A+|D|^2)/N^2
  have hs := (abs_sub (z+(K e-w e)+(K f-w f)) (w e*w f)).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)) hcross)
  linarith only [hs,hz,he,hf,show (B+2*A+|D|^2)/N^2=B/N^2+2*(A/N^2)+|D|^2/N^2 by ring]

end Erdos725.Articulo2
