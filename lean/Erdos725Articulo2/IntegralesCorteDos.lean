import Erdos725Articulo2.ProductoCiclosDos


open Set Filter MeasureTheory Finset

namespace Erdos725.Articulo2

noncomputable def nucleoRaiz (k : ℕ) (t : ℝ) := Real.exp (-t)*(raizCiclo t)^k

theorem raizCiclo_cotas {t : ℝ} (ht : 4 ≤ t) :
    1 ≤ raizCiclo t ∧ (t-2)/2 ≤ raizCiclo t ∧ raizCiclo t ≤ t := by
  have hp := Real.sqrt_nonneg ((t-2)^2-4)
  have hq := Real.sq_sqrt (show 0 ≤ (t-2)^2-4 by nlinarith [sq_nonneg (t-4)])
  unfold raizCiclo
  exact ⟨by linarith,by linarith,by nlinarith⟩

theorem nucleoRaiz_integrable (k : ℕ) : IntegrableOn (nucleoRaiz k) (Ioi 4) := by
  have hG : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^k) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (show (0:ℝ) < k+1 by positivity)
  refine (hG.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 4))).mono' ?_ ?_
  · unfold nucleoRaiz raizCiclo; fun_prop
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    obtain ⟨hs,_,hs'⟩ := raizCiclo_cotas ht.le
    have : 0 ≤ raizCiclo t := by linarith
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold nucleoRaiz; positivity)]
    unfold nucleoRaiz
    gcongr

theorem pesoCiclos_integral (k : ℕ) : pesoCiclos k = ∫ t in Ioi 4, nucleoRaiz k t := by
  rw [pesoCiclos,integral_Ici_eq_integral_Ioi]
  rfl

/-- Cota inferior localizada en una ventana de longitud uno, suficiente para el corte lineal. -/
theorem pesoCiclos_cota_ventana (n : ℕ) (hn : 2 ≤ n) :
    Real.exp (-((n:ℝ)+4))*((n:ℝ)/2)^n ≤ pesoCiclos n := by
  let a : ℝ := n+3
  let b : ℝ := n+4
  let c := Real.exp (-b)*((n:ℝ)/2)^n
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hsub : Ioc a b ⊆ Ioi 4 := fun t ht => by dsimp [a] at ht; exact lt_of_le_of_lt (by linarith) ht.1
  have hg := nucleoRaiz_integrable n
  have hloc : (∫ _ : ℝ in Ioc a b, c) ≤ ∫ t in Ioc a b, nucleoRaiz n t := by
    apply setIntegral_mono_on (integrableOn_const (by simp)) (hg.mono_set hsub) measurableSet_Ioc
    intro t ht
    have hr := (raizCiclo_cotas (hsub ht).le).2.1
    have h' : (n:ℝ)/2 ≤ raizCiclo t := by have := ht.1; dsimp [a] at *; linarith
    dsimp [c,nucleoRaiz]
    gcongr
    exact ht.2
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi (4:ℝ))] nucleoRaiz n := by
    change ∀ᵐ t : ℝ ∂volume.restrict (Ioi 4), 0 ≤ nucleoRaiz n t
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have hr := (raizCiclo_cotas ht.le).1
    have : 0 ≤ raizCiclo t := by linarith
    unfold nucleoRaiz
    positivity
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hab,show b-a=1 by dsimp [b,a]; ring,one_smul] at hloc
  rw [pesoCiclos_integral]
  exact hloc.trans (setIntegral_mono_set hg hpos (Filter.Eventually.of_forall hsub))

/-- Cota del tablero de torres en el tramo inicial. -/
theorem polinomioTorresDos_cota_corta {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ i ≠ i) {t T : ℝ} (ht : 0 ≤ t) (hT : 1 ≤ T) (htT : t ≤ T) :
    |polinomioTorresDos σ t| ≤ (2*T)^n := by
  rw [polinomioTorresDos_contraccion σ hσ,contraccionCiclos]
  have he (b c : Bool) : |transferenciaDos t b c| ≤ T := by
    cases b <;> cases c <;> simp [transferenciaDos,abs_le] <;> (try constructor) <;> linarith
  calc
    _ ≤ ∑ b : Fin n → Bool, |∏ i, transferenciaDos t (b i) (b (σ i))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n → Bool, T^n := by
      apply sum_le_sum
      intro b _
      rw [abs_prod]
      calc
        _ ≤ ∏ _ : Fin n, T := prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => he _ _)
        _ = _ := by simp
    _ = _ := by simp [mul_pow]

/-- La escala lineal da un resto relativo con los observables de longitud cuatro intactos. -/
theorem resto_integrando_corte {n : ℕ} (hn : 65536 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ i ≠ i) {t : ℝ} (ht : (n:ℝ)/64 ≤ t) :
    let s := raizCiclo t
    let c (l : ℕ) := (σ.cycleType.count l : ℝ)
    let D := polinomioTorresDos σ t-s^n-c 2*s^(n-4)-c 3*s^(n-6)
    0 ≤ D ∧ D ≤ s^n * ((100000:ℝ)^8*(c 2^2+c 4)/(n:ℝ)^8+(100000:ℝ)^8/(n:ℝ)^9) := by
  let N : ℝ := n
  have hN : 65536 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have ht4 : 4 < t := by change N/64 ≤ t at ht; linarith
  let s := raizCiclo t
  let y := s⁻¹^2
  obtain ⟨hs1,hsl,_⟩ := raizCiclo_cotas ht4.le
  change 1 ≤ s at hs1
  change (t-2)/2 ≤ s at hsl
  have hs : 0 < s := by linarith
  have hsl' : N/256 ≤ s := by change N/64 ≤ t at ht; linarith
  have hinv : s⁻¹ ≤ 256/N := by rw [inv_le_iff_one_le_mul₀ hs, div_mul_eq_mul_div,le_div_iff₀ hN0]; linarith
  have hy : 0 ≤ y := sq_nonneg _
  have hy1 : y ≤ 1 := by
    have := pow_le_pow_left₀ (inv_nonneg.mpr hs.le) (inv_le_one_of_one_le₀ hs1) 2
    simpa [y] using this
  have hyN : y ≤ 65536/N^2 := by
    have := pow_le_pow_left₀ (inv_nonneg.mpr hs.le) hinv 2
    norm_num [y,div_pow] at this ⊢; exact this
  have hy' : y ≤ 1/N := by apply hyN.trans; apply (div_le_div_iff₀ (pow_pos hN0 _) hN0).mpr; nlinarith [mul_nonneg hN0.le (sub_nonneg.mpr hN)]
  let p := σ.cycleType
  have hp : ∀ l ∈ p, 2 ≤ l := fun _ _ => Equiv.Perm.two_le_of_mem_cycleType ‹_›
  have hpn : (p.card:ℝ) ≤ N := by
    have allcard (q : Multiset ℕ) (hq : ∀ l ∈ q, 2 ≤ l) : q.card ≤ q.sum := by
      induction q using Multiset.induction_on with
      | empty => simp
      | cons l q ih =>
        have h := hq l (Multiset.mem_cons_self _ _)
        have h' := ih fun k hk => hq k (Multiset.mem_cons_of_mem hk)
        simp only [Multiset.card_cons,Multiset.sum_cons]; omega
    have hh := allcard p hp
    have ht' : p.sum ≤ n := by rw [show p.sum=σ.support.card from Equiv.Perm.sum_cycleType σ]; simpa using card_le_univ σ.support
    dsimp [N]
    exact_mod_cast hh.trans ht'
  have hSy : (p.card:ℝ)*y^2 ≤ 1 := by
    have hNy : N*y ≤ 1 := by simpa [mul_comm] using (le_div_iff₀ hN0).mp hy'
    calc
      _ ≤ N*y := by gcongr; nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1)]
      _ ≤ _ := hNy
  obtain ⟨hpos,hup⟩ := producto_tipo_resto p hy hy1 hp hSy
  let c (l : ℕ) := (p.count l : ℝ)
  have he (k : ℕ) (hk : 2*k ≤ n) : s^n*y^k = s^(n-2*k) := by
    rw [← Nat.sub_add_cancel hk,pow_add]
    dsimp [y]
    rw [← pow_mul,inv_pow]
    simp [hs.ne']
  have heD : polinomioTorresDos σ t - s^n - c 2*s^(n-4)-c 3*s^(n-6) =
      s^n*(productoTipo p y-1-c 2*y^2-c 3*y^3) := by
    rw [polinomioTorresDos_productoTipo σ hσ ht4]
    have h2 := he 2 (by omega)
    have h3 := he 3 (by omega)
    change s^n * productoTipo p y - _ - _ - _ = _
    linear_combination (c 2)*h2 + (c 3)*h3
  change 0 ≤ polinomioTorresDos σ t - s^n - c 2*s^(n-4)-c 3*s^(n-6) ∧ _
  rw [heD]
  refine ⟨mul_nonneg (pow_nonneg hs.le _) hpos, mul_le_mul_of_nonneg_left (hup.trans ?_) (pow_nonneg hs.le _)⟩
  change (c 4+2*c 2^2)*y^4+p.card*y^5+2*(p.card:ℝ)^2*y^6 ≤ _
  let B : ℝ := 65536
  let K : ℝ := 100000^8
  have hc : 0 ≤ c 4 := Nat.cast_nonneg _
  calc
    _ ≤ (c 4+2*c 2^2)*(B/N^2)^4+N*(B/N^2)^5+2*N^2*(B/N^2)^6 := by gcongr
    _ = (c 4+2*c 2^2)*B^4/N^8 + B^5/N^9 + (2*B^6/N)/N^9 := by field_simp
    _ ≤ K*(c 2^2+c 4)/N^8 + K/N^9 := by
      have h1 : (c 4+2*c 2^2)*B^4 ≤ K*(c 2^2+c 4) := by dsimp [K,B]; nlinarith [sq_nonneg (c 2)]
      have h2 : 2*B^6/N ≤ 2*B^6 := div_le_self (by dsimp [B]; positivity) hN1
      have h3 : B^5+2*B^6 ≤ K := by norm_num [B,K]
      rw [add_assoc, ← add_div]
      gcongr
      linarith



/-- El error del tramo anterior a n/64, después de normalizar, es menor que n⁻⁸. -/
theorem corte_lineal_despreciable :
    ∀ᶠ n : ℕ in atTop, (2+2*(n:ℝ))*((n:ℝ)/64)*(2*((n:ℝ)/64))^n ≤
      pesoCiclos n/(n:ℝ)^8 := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 10 (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1:ℝ)/4 < 1)).const_mul (Real.exp 4)
  have he := ht.eventually (gt_mem_nhds (by norm_num : Real.exp 4*0 < 1))
  filter_upwards [he,eventually_ge_atTop 2] with n he hn
  let N : ℝ := n
  have hnR : 2 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hN : 0 < N := by linarith
  have heq : Real.exp (N+4) = Real.exp 4*(Real.exp 1)^n := by
    rw [Real.exp_add,mul_comm]
    simp [N]
  have hratio : (Real.exp 1)/16 ≤ 1/4 := by linarith [Real.exp_one_lt_d9]
  have H : Real.exp (N+4)*((2+2*N)*(N/64))*(1/16)^n*N^8 ≤ 1 := by
    rw [heq]
    calc
      _ = Real.exp 4 * (((2+2*N)*(N/64))*N^8) * ((Real.exp 1)/16)^n := by simp only [div_pow,one_pow]; ring
      _ ≤ Real.exp 4*(N^10)*(1/4)^n := by
        gcongr
        nlinarith [mul_nonneg (pow_nonneg hN.le 9) (show 0 ≤ N-1 by linarith)]
      _ ≤ 1 := by simpa [mul_assoc,N] using he.le
  apply (le_div_iff₀ (pow_pos hN _)).mpr
  apply le_trans _ (pesoCiclos_cota_ventana n hn)
  change (2+2*N)*(N/64)*(2*(N/64))^n*N^8 ≤ Real.exp (-(N+4))*(N/2)^n
  rw [Real.exp_neg,inv_mul_eq_div]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  have hnbase : 2*(N/64) = (1/16)*(N/2) := by ring
  rw [hnbase,mul_pow]
  calc
    _ = (Real.exp (N+4)*((2+2*N)*(N/64))*(1/16)^n*N^8)*(N/2)^n := by ring
    _ ≤ 1*(N/2)^n := mul_le_mul_of_nonneg_right H (by positivity)
    _ = _ := one_mul _



end Erdos725.Articulo2
