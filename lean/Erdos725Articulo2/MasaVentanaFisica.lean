import Erdos725Articulo1.MediaTaylorGamma

open Set MeasureTheory Erdos725.Articulo1

namespace Erdos725.Articulo2

def ventanaFisica (K : ℕ) (δ : ℝ) : Set ℝ := {t | 0<t ∧ |(K:ℝ)/t-1|≤δ}

theorem ventana_fisica_medible (K : ℕ) (δ : ℝ) : MeasurableSet (ventanaFisica K δ) :=
  measurableSet_Ioi.inter (measurableSet_le (show Measurable (fun t : ℝ => |(K:ℝ)/t-1|) by fun_prop) measurable_const)

theorem densidad_fisica_integrable (K : ℕ) : IntegrableOn (densidadGamma K) (Set.Ioi 0) := by
  simpa only [densidadGamma,pow_zero,one_mul] using integrable_gamma_potencia (K:=K) (l:=0) (Nat.zero_le _)

/-- Masa al menos 1/2 y momento absoluto de primer orden O(K⁻¹ᐟ²) en la ventana. -/
theorem masa_y_desviacion_gamma {δ : ℝ} (hd : 0<δ) :
    ∃ k0 : ℕ, ∀ K : ℕ, k0≤K →
      1/2 ≤ ∫ t in ventanaFisica K δ, densidadGamma K t ∧
      (∫ t in ventanaFisica K δ, |(K:ℝ)/t-1| * densidadGamma K t) ≤ 2/Real.sqrt K := by
  obtain ⟨k,hk⟩ := exists_nat_ge (4/δ^2)
  refine ⟨max 4 k,?_⟩
  intro K hK
  let N := (K:ℝ)
  let S := Real.sqrt N
  let u (t : ℝ) := N/t-1
  let d := densidadGamma K
  let Z := ventanaFisica K δ
  let P := Set.Ioi (0:ℝ)
  let E := P\Z
  have h4 : 4≤K := by omega
  have hn : 4≤N := by dsimp [N]; exact_mod_cast h4
  have hn0 : 0<N := by linarith
  have hs : 0<S := Real.sqrt_pos.mpr hn0
  have hs2 : S^2=N := Real.sq_sqrt hn0.le
  have hz : MeasurableSet Z := ventana_fisica_medible K δ
  have hsub : Z⊆P := fun _ h => h.1
  have hE : MeasurableSet E := measurableSet_Ioi.diff hz
  have hI : IntegrableOn d P := densidad_fisica_integrable K
  have hden (t : ℝ) (ht : t∈P) : 0≤d t := by
    change 0<t at ht; dsimp only [d,densidadGamma]; positivity
  have hZpos : 0≤∫ t in Z, d t := by
    apply integral_nonneg_of_ae; filter_upwards [ae_restrict_mem hz] with t ht; exact hden _ (hsub ht)
  have htotal : (∫ t in P, d t)=1 := by
    simpa [d,P,densidadGamma,mediaGamma,Nat.factorial_ne_zero] using momento_gamma K 0 (Nat.zero_le _)
  have hquad : IntegrableOn (fun t => (u t)^2*d t) P := integrable_gamma_centrada (by omega : 2≤K)
  have hmean2 : (∫ t in P, (u t)^2*d t)≤2/N := by
    change mediaGamma K (fun t => ((K:ℝ)/t-1)^2)≤2/N
    rw [(momentos_gamma_centrados K h4).2.1]
    change 1/(N-1)≤2/N
    exact (div_le_div_iff₀ (by linarith) hn0).mpr (by linarith)
  have hrest (W : Set ℝ) (hW : W⊆P) :
      (∫ t in W, (u t)^2*d t) ≤ ∫ t in P, (u t)^2*d t := by
    apply setIntegral_mono_set hquad _ hW.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (sq_nonneg _) (hden t ht)
  have hEP : E⊆P := diff_subset
  have htail : (∫ t in E, d t) ≤ 2/N/δ^2 := by
    have hm := setIntegral_mono_on (hI.mono_set hEP) ((hquad.mono_set hEP).const_mul (1/δ^2)) hE (fun t ht => by
      change d t ≤ (1/δ^2)*((u t)^2*d t)
      have hx : δ < |u t| := by by_contra! ha; exact ht.2 ⟨ht.1,ha⟩
      have hq := pow_le_pow_left₀ hd.le hx.le 2
      rw [sq_abs] at hq
      have h1 : 1≤(1/δ^2)*(u t)^2 := by rw [one_div,←div_eq_inv_mul]; exact (one_le_div (sq_pos_of_pos hd)).mpr hq
      rw [←mul_assoc]; exact le_mul_of_one_le_left (hden t ht.1) h1)
    rw [integral_const_mul] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_left ((hrest E hEP).trans hmean2) (by positivity)).trans_eq (by ring))
  have hdis : Disjoint Z E := Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha)
  have hrep := setIntegral_union hdis hE (hI.mono_set hsub) (hI.mono_set hEP)
  have hZE : Z∪E=P := Set.union_diff_cancel hsub
  rw [hZE,htotal] at hrep
  have hkK : 4/δ^2≤N := hk.trans (show (k:ℝ)≤N by dsimp [N]; exact_mod_cast (show k≤K by omega))
  have he2 : 2/N/δ^2≤1/2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hd),div_le_iff₀ hn0]
    nlinarith only [(div_le_iff₀ (sq_pos_of_pos hd)).mp hkK]
  have hZ1 : (∫ t in Z, d t)≤1 := by
    rw [←htotal]; apply setIntegral_mono_set hI _ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hden t ht
  refine ⟨by linarith [htail.trans he2],?_⟩
  let G (t : ℝ) := (1/S)*d t+S*((u t)^2*d t)
  have hG : IntegrableOn G Z := ((hI.mono_set hsub).const_mul (1/S)).add ((hquad.mono_set hsub).const_mul S)
  have hpoint t (ht : t∈Z) : 2*(|u t| * d t)≤G t := by
    have hh : 2*|u t| ≤ 1/S+S*(u t)^2 := by
      apply (mul_le_mul_iff_of_pos_right hs).mp
      field_simp
      nlinarith [sq_nonneg (S*|u t|-1),sq_abs (u t)]
    calc
      _ = (2*|u t|)*d t := by ring
      _ ≤ (1/S+S*(u t)^2)*d t := mul_le_mul_of_nonneg_right hh (hden t (hsub ht))
      _ = _ := by dsimp [G]; ring
  have hm : Measurable (fun t => 2*(|u t| * d t)) := by
    dsimp only [u,d,densidadGamma]; fun_prop
  have habs : IntegrableOn (fun t => 2*(|u t| * d t)) Z := by
    apply hG.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hz] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (by have := hden _ (hsub ht); positivity)]
    exact hpoint t ht
  have hb := setIntegral_mono_on habs hG hz hpoint
  change _ ≤ ∫ t in Z, (1/S)*d t+S*((u t)^2*d t) at hb
  rw [integral_const_mul,integral_add ((hI.mono_set hsub).const_mul (1/S)) ((hquad.mono_set hsub).const_mul S),
    integral_const_mul,integral_const_mul] at hb
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hZ1 (by positivity : 0≤1/S))
    (mul_le_mul_of_nonneg_left ((hrest Z hsub).trans hmean2) hs.le)
  have heq : 1/S*1+S*(2/N)=3/S := by rw [←hs2]; field_simp; ring
  change (∫ t in Z, |u t| * d t) ≤ 2/S
  have hfinal : 3/S≤2*(2/S) := by
    rw [show 2*(2/S)=4/S by ring]; gcongr; norm_num
  exact (le_of_mul_le_mul_left ((hb.trans (hsum.trans_eq heq)).trans hfinal) (by norm_num : (0:ℝ)<2))

end Erdos725.Articulo2
