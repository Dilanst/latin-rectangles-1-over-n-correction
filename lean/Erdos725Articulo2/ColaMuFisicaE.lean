import Erdos725Articulo2.HeilmannLiebFisico
import Erdos725Articulo2.NormalizacionPesoArbol

open Finset MeasureTheory Set
namespace Erdos725.Articulo2

/-- La integrabilidad en la semirrecta se obtiene integrando término a término el polinomio físico. -/
theorem integrable_integrando_muE {n : ℕ} (G : Soporte n) :
    IntegrableOn (fun t : ℝ => Real.exp (-t)*polinomioMu G t) (Ioi 0) := by
  let b (k : ℕ) := (-1:ℝ)^k*numeroEmparejamientos G k
  have hγ (k : ℕ) : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^k) (Ioi 0) := by
    simpa only [add_sub_cancel_right,Real.rpow_natCast] using
      Real.GammaIntegral_convergent (show (0:ℝ)<k+1 by positivity)
  have he : (fun t : ℝ => Real.exp (-t)*polinomioMu G t)=fun t =>
      ∑ k∈range (n+1), b k*(Real.exp (-t)*t^(n-k)) := by
    funext t
    rw [polinomioMu,mul_sum]
    apply sum_congr rfl
    intro k _
    dsimp only [b]; ring
  rw [he]
  exact integrable_finset_sum _ (fun k _ => (hγ _).const_mul (b k))

private theorem producto_acotado (S : Multiset ℝ) {t b : ℝ} (hb : 0≤b)
    (h : ∀ θ ∈ S, |t-θ|≤b) : |(S.map (t-·)).prod| ≤ b^S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons θ S ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ',abs_mul]
    exact mul_le_mul (h θ (by simp)) (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))) (abs_nonneg _) hb

/-- En el corte t₀ = n/8 cada uno de los n factores físicos tiene valor absoluto a lo sumo t₀. -/
theorem integrando_mu_cortoE {a n : ℕ} (ha : 2≤a) (hn : 128*a≤n) {G : Soporte n}
    (hG : G ∈ soportesRegulares a n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) ((n:ℝ)/8)) :
    |Real.exp (-t)*polinomioMu G t| ≤ ((n:ℝ)/8)^n := by
  obtain ⟨hc,hr,hp⟩ := heilmann_lieb_soporte ha hG
  have hθ (θ : ℝ) (hθ : θ∈raicesMu G) : |t-θ|≤(n:ℝ)/8 := by
    have hN : 128*(a:ℝ)≤n := by exact_mod_cast hn
    obtain ⟨h0,h1⟩ := hr θ hθ
    exact abs_le.mpr ⟨by linarith [ht.1, Nat.cast_nonneg (α:=ℝ) a],by linarith [ht.2]⟩
  rw [abs_mul,abs_of_pos (Real.exp_pos _),hp]
  calc
    _ ≤ 1*|((raicesMu G).map (t-·)).prod| := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith [ht.1])) (abs_nonneg _)
    _ ≤ _ := by simpa only [one_mul,hc] using producto_acotado _ (by positivity) hθ

/-- Identidad de corte y error exponencial con la constante del artículo. -/
theorem cola_mu_fisicaE {a n : ℕ} (ha : 2≤a) (hn : 128*a≤n) {G : Soporte n}
    (hG : G ∈ soportesRegulares a n) :
    let f (t : ℝ) := Real.exp (-t)*polinomioMu G t
    let T := (n:ℝ)/8
    let Z := pesoUnaFila a n
    (evitaSoporte 1 G : ℝ)/Z-(∫ t in Ici T, f t)/Z = (∫ t in Ioo 0 T, f t)/Z ∧
    |(evitaSoporte 1 G : ℝ)/Z-(∫ t in Ici T, f t)/Z| ≤ errorUnaFila a n := by
  let T := (n:ℝ)/8
  let Z := pesoUnaFila a n
  let f (t : ℝ) := Real.exp (-t)*polinomioMu G t
  change (evitaSoporte 1 G : ℝ)/Z-_/Z= _/Z ∧ |(evitaSoporte 1 G : ℝ)/Z-_/Z|≤_
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ht : 0<T := div_pos hn0 (by norm_num)
  have h1 : Ioo 0 T ⊆ Ioi 0 := fun _ h => h.1
  have h2 : Ici T ⊆ Ioi 0 := fun _ h => ht.trans_le h
  have hdj : Disjoint (Ioo 0 T) (Ici T) := disjoint_left.mpr (fun _ h h' => (not_lt_of_ge h') h.2)
  have hu : Set.Ioo 0 T ∪ Set.Ici T=Set.Ioi (0:ℝ) := by
    ext t
    change (0<t ∧ t<T) ∨ T≤t ↔ 0<t
    constructor
    · rintro (h|h)
      · exact h.1
      · exact ht.trans_le h
    · intro h; rcases lt_or_ge t T with hh|hh
      · exact Or.inl ⟨h,hh⟩
      · exact Or.inr hh
  have hi : IntegrableOn f (Ioi 0) := integrable_integrando_muE G
  have hsplit := setIntegral_union hdj measurableSet_Ici (hi.mono_set h1) (hi.mono_set h2)
  rw [hu,←evita_una_integral_mu] at hsplit
  have hid : (evitaSoporte 1 G : ℝ)/Z-(∫ t in Ici T,f t)/Z=(∫ t in Ioo 0 T,f t)/Z := by rw [hsplit]; ring
  refine ⟨hid,?_⟩
  rw [hid,abs_div]
  obtain ⟨_,_,hZ⟩ := peso_y_coeficiente_arbolE a ha
  obtain ⟨hZl,hZ0,_⟩ := hZ n hn
  rw [abs_of_pos hZ0]
  have hf : 0<(n.factorial:ℝ) := by positivity
  have he : 0<Real.exp (-(8*(a:ℝ)))*(n.factorial:ℝ)/2 := by positivity
  have hshort : |∫ t in Ioo 0 T, f t| ≤ T*T^n := by
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ _t in Ioo 0 T, T^n := by
        apply setIntegral_mono_on (hi.mono_set h1).abs (integrableOn_const (by simp)) measurableSet_Ioo
        intro t ht'
        exact integrando_mu_cortoE ha hn hG ⟨ht'.1.le,ht'.2.le⟩
      _ = _ := by rw [setIntegral_const,Real.volume_real_Ioo_of_le ht.le,sub_zero,smul_eq_mul]
  have hfact := Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg n) n
  have hp : (n:ℝ)^n≤(Real.exp 1)^n*(n.factorial:ℝ) := by
    rw [←Real.exp_nat_mul]; simpa using (div_le_iff₀ hf).mp hfact
  apply (div_le_div₀ (by positivity) hshort he hZl).trans
  rw [div_le_iff₀ he]
  dsimp [T,errorUnaFila]
  rw [div_pow,div_pow]
  have hcancel := Real.exp_add (8*(a:ℝ)) (-(8*(a:ℝ)))
  rw [add_neg_cancel,Real.exp_zero] at hcancel
  calc
    _ ≤ (n:ℝ)/8*((Real.exp 1)^n*(n.factorial:ℝ)/8^n) := by gcongr
    _ = _ := by
      have hc : Real.exp (8*(a:ℝ))*Real.exp (-(8*(a:ℝ)))=1 := hcancel.symm
      calc
        _ = (n:ℝ)/8*((Real.exp 1)^n*(n.factorial:ℝ)/8^n) * 1 := (mul_one _).symm
        _ = _ := by rw [←hc]; ring

end Erdos725.Articulo2

