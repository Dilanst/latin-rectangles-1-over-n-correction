import Erdos725Articulo2.MediasExtensionDos
import Erdos725Articulo2.IntegralesCorteDos

open Set Filter MeasureTheory Finset

namespace Erdos725.Articulo2

private theorem torres_integrable {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IntegrableOn (fun t => Real.exp (-t)*polinomioTorresDos σ t) (Ioi 0) := by
  let a (I : Finset (Fin n)) := (-1:ℝ)^I.card*Articulo1.sumaMenores (prohibidasDos σ) I
  have hG (k : ℕ) : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^k) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (show (0:ℝ) < k+1 by positivity)
  have he (t : ℝ) : Real.exp (-t)*polinomioTorresDos σ t =
      ∑ I : Finset (Fin n), a I*(Real.exp (-t)*t^(n-I.card)) := by
    rw [polinomioTorresDos,mul_sum]
    apply sum_congr rfl
    intro I _
    dsimp [a]
    ring
  simp_rw [he]
  exact integrable_finset_sum univ fun I _ => (hG _).const_mul (a I)

private theorem separa_corte {a T : ℝ} {f : ℝ → ℝ} (ha : a ≤ T) (hf : IntegrableOn f (Ioi a)) :
    (∫ t in Ioi a, f t) = (∫ t in Ioc a T, f t) + ∫ t in Ioi T, f t := by
  rw [← Ioc_union_Ioi_eq_Ioi ha]
  exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi ha))

private theorem integral_corta {a T C : ℝ} {f : ℝ → ℝ} (ha : a ≤ T)
    (hf : IntegrableOn f (Ioi a)) (h : ∀ t ∈ Ioc a T, |f t| ≤ C) :
    |∫ t in Ioc a T, f t| ≤ (T-a)*C := by
  apply abs_integral_le_integral_abs.trans
  have hp := setIntegral_mono_on (hf.mono_set Ioc_subset_Ioi_self).abs (integrableOn_const (by simp))
    measurableSet_Ioc h
  simpa only [setIntegral_const, Real.volume_real_Ioc_of_le ha,smul_eq_mul] using hp

private theorem cuenta_ciclo_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : ℕ) : (σ.cycleType.count l : ℝ) ≤ n := by
  have aux (p : Multiset ℕ) (hp : ∀ k ∈ p, 2 ≤ k) : p.card ≤ p.sum := by
    induction p using Multiset.induction_on with
    | empty => simp
    | cons k p ih =>
      have := hp k (Multiset.mem_cons_self _ _)
      have := ih fun j hj => hp j (Multiset.mem_cons_of_mem hj)
      simp only [Multiset.card_cons,Multiset.sum_cons]
      omega
  have h := aux σ.cycleType (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h)
  rw [Equiv.Perm.sum_cycleType] at h
  exact_mod_cast (Multiset.count_le_card l σ.cycleType).trans (h.trans (by simpa using card_le_univ σ.support))

private theorem resto_integrado {n : ℕ} (hn : 65536 ≤ n)
    (hsmall : (2+2*(n:ℝ))*((n:ℝ)/64)*(2*((n:ℝ)/64))^n ≤ pesoCiclos n/(n:ℝ)^8)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i ≠ i) :
    let c (k : ℕ) := (σ.cycleType.count k : ℝ)
    let r := (filasAdmisibles σ : ℝ)/pesoCiclos n-1-yCiclos n 2*c 2-yCiclos n 3*c 3;
    -(1/(n:ℝ)^8) ≤ r ∧ r ≤ (100000:ℝ)^8*(c 2^2+c 4)/(n:ℝ)^8+(100000:ℝ)^8/(n:ℝ)^9+1/(n:ℝ)^8 := by
  let N : ℝ := n
  let T := N/64
  let c (k : ℕ) := (σ.cycleType.count k : ℝ)
  let P (t : ℝ) := Real.exp (-t)*polinomioTorresDos σ t
  let B (t : ℝ) := nucleoRaiz n t+c 2*nucleoRaiz (n-4) t+c 3*nucleoRaiz (n-6) t
  let K := (100000:ℝ)^8*(c 2^2+c 4)/N^8+(100000:ℝ)^8/N^9
  have hN : 65536 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  have hT : 4 ≤ T := by dsimp [T]; linarith
  have hT0 : 0 ≤ T := by linarith
  have hK : 0 ≤ K := by dsimp [K,c]; positivity
  have hP : IntegrableOn P (Ioi 0) := torres_integrable σ
  have hB : IntegrableOn B (Ioi 4) := ((nucleoRaiz_integrable n).add
    ((nucleoRaiz_integrable (n-4)).const_mul (c 2))).add ((nucleoRaiz_integrable (n-6)).const_mul (c 3))
  have pc : |∫ t in Ioc 0 T, P t| ≤ T*(2*T)^n := by
    refine (integral_corta hT0 hP (C := (2*T)^n) ?_).trans_eq (by rw [sub_zero])
    intro t ht
    rw [show P t=Real.exp (-t)*polinomioTorresDos σ t from rfl, abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ 1*(2*T)^n := by gcongr; exact Real.exp_le_one_iff.mpr (by linarith [ht.1]); exact polinomioTorresDos_cota_corta σ hσ ht.1.le (by linarith) ht.2
      _ = _ := one_mul _
  have bc : |∫ t in Ioc 4 T, B t| ≤ (T-4)*((1+2*N)*(2*T)^n) := by
    apply integral_corta hT hB
    intro t ht
    obtain ⟨hroot,_,hrootT⟩ := raizCiclo_cotas ht.1.le
    have hbase : 0 ≤ raizCiclo t := by linarith
    have hpow (k : ℕ) (hk : k ≤ n) : 0 ≤ nucleoRaiz k t ∧ nucleoRaiz k t ≤ (2*T)^n := by
      dsimp [nucleoRaiz]
      constructor
      · positivity
      calc
        _ ≤ 1*(raizCiclo t)^n := by exact mul_le_mul (Real.exp_le_one_iff.mpr (by linarith [ht.1])) (pow_le_pow_right₀ hroot hk) (pow_nonneg hbase k) zero_le_one
        _ ≤ (2*T)^n := by rw [one_mul]; gcongr; linarith [ht.2]
    obtain ⟨h0,h0'⟩ := hpow n le_rfl
    obtain ⟨h2,h2'⟩ := hpow (n-4) (Nat.sub_le _ _)
    obtain ⟨h3,h3'⟩ := hpow (n-6) (Nat.sub_le _ _)
    have hcn (k) : c k ≤ N := cuenta_ciclo_le σ k
    have hcp (k) : 0 ≤ c k := Nat.cast_nonneg _
    rw [abs_of_nonneg (by dsimp only [B]; positivity : 0 ≤ B t)]
    calc
      B t ≤ (2*T)^n+N*(2*T)^n+N*(2*T)^n := by dsimp only [B]; gcongr <;> apply hcn
      _ = _ := by ring
  have hnear : |(∫ t in Ioc 0 T, P t)-(∫ t in Ioc 4 T, B t)| ≤ pesoCiclos n/N^8 := by
    apply (abs_sub _ _).trans
    apply (add_le_add pc bc).trans
    apply le_trans _ hsmall
    change _ ≤ (2+2*N)*T*(2*T)^n
    nlinarith [mul_nonneg (show 0 ≤ 1+2*N by linarith) (pow_nonneg (by linarith : 0 ≤ 2*T) n)]
  have pT := hP.mono_set (Ioi_subset_Ioi hT0)
  have bT := hB.mono_set (Ioi_subset_Ioi hT)
  have hfarP (t : ℝ) (ht : t ∈ Ioi T) : 0 ≤ P t-B t ∧ P t-B t ≤ nucleoRaiz n t*K := by
    obtain ⟨hlo,hhi⟩ := resto_integrando_corte hn σ hσ ht.le
    have he : P t-B t = Real.exp (-t)*(polinomioTorresDos σ t-(raizCiclo t)^n-c 2*(raizCiclo t)^(n-4)-c 3*(raizCiclo t)^(n-6)) := by dsimp only [P,B,nucleoRaiz]; ring
    rw [he]
    refine ⟨mul_nonneg (Real.exp_pos _).le hlo,?_⟩
    exact (mul_le_mul_of_nonneg_left hhi (Real.exp_pos _).le).trans_eq (by dsimp only [K,nucleoRaiz,N,c]; ring)
  let D := (∫ t in Ioi T, P t)-(∫ t in Ioi T, B t)
  have hfar : 0 ≤ D ∧ D ≤ pesoCiclos n*K := by
    dsimp only [D]
    rw [← integral_sub pT bT]
    refine ⟨setIntegral_nonneg measurableSet_Ioi (fun t ht => (hfarP t ht).1),?_⟩
    have h := setIntegral_mono_on (pT.sub bT) (((nucleoRaiz_integrable n).mono_set (Ioi_subset_Ioi hT)).mul_const K)
      measurableSet_Ioi (fun t ht => (hfarP t ht).2)
    rw [integral_mul_const] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hK
    rw [pesoCiclos_integral]
    apply setIntegral_mono_set (nucleoRaiz_integrable n) _ (Filter.Eventually.of_forall (Ioi_subset_Ioi hT))
    change ∀ᵐ t : ℝ ∂volume.restrict (Ioi 4), 0 ≤ nucleoRaiz n t
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have hs := (raizCiclo_cotas ht.le).1
    have : 0 ≤ raizCiclo t := by linarith
    dsimp [nucleoRaiz]; positivity
  have heB : (∫ t in Ioi 4, B t) = pesoCiclos n + c 2*pesoCiclos (n-4)+c 3*pesoCiclos (n-6) := by
    dsimp only [B]
    have i2 : IntegrableOn (fun t => nucleoRaiz n t+c 2*nucleoRaiz (n-4) t) (Ioi 4) := (nucleoRaiz_integrable n).add ((nucleoRaiz_integrable _).const_mul _)
    rw [integral_add i2 ((nucleoRaiz_integrable (n-6)).const_mul (c 3)),
      integral_add (nucleoRaiz_integrable n) ((nucleoRaiz_integrable (n-4)).const_mul (c 2))]
    simp only [integral_const_mul,pesoCiclos_integral]
  let X := (filasAdmisibles σ : ℝ)-(pesoCiclos n+c 2*pesoCiclos (n-4)+c 3*pesoCiclos (n-6))
  have heX : X = ((∫ t in Ioc 0 T, P t)-(∫ t in Ioc 4 T, B t))+D := by
    dsimp only [X,D]
    rw [filas_eq_integral_torres,← heB,separa_corte hT0 hP,separa_corte hT hB]
    ring
  have hz : 0 < pesoCiclos n := lt_of_lt_of_le (by positivity) (pesoCiclos_cota_ventana n (by omega))
  have hnorm : (filasAdmisibles σ : ℝ)/pesoCiclos n-1-yCiclos n 2*c 2-yCiclos n 3*c 3 = X/pesoCiclos n := by
    dsimp only [X,yCiclos]
    norm_num
    field_simp
    ring
  change -(1/N^8) ≤ _ ∧ _ ≤ K+1/N^8
  rw [hnorm,le_div_iff₀ hz, div_le_iff₀ hz, heX]
  obtain ⟨hl,hu⟩ := abs_le.mp hnear
  rw [neg_mul,add_mul,show 1/N^8*pesoCiclos n = pesoCiclos n/N^8 by ring, mul_comm K (pesoCiclos n)]
  constructor <;> linarith only [hl,hu,hfar.1,hfar.2]

/-- Promediar el resto físico da el error absoluto de orden n⁻⁸ bajo ambas leyes. -/
theorem medias_extension_21 : HipMedias21 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp corte_lineal_despreciable
  refine ⟨max 65536 N,11*(100000:ℝ)^8+1,by positivity,?_⟩
  intro n hn w hw
  have hn' : 65536 ≤ n := by omega
  have hc := hN n (by omega)
  have hw' : 0 < w ∧ w ≤ 1 := by rcases hw with rfl | rfl <;> norm_num
  apply promedio_resto_puntual (by omega) hw'.1 hw'.2 (by positivity) (le_refl _)
  intro σ hσ
  apply resto_integrado hn' hc σ
  exact (mem_filter.mp hσ).2


end Erdos725.Articulo2
