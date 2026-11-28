import Erdos725Articulo2.MediaPesoUnaFila

open Set MeasureTheory Erdos725.Articulo1
namespace Erdos725.Articulo2

theorem exponencial_arbolE {n : ℕ} (hn : 0<n) (a : ℕ) {t : ℝ} (ht : 0<t) :
    Real.exp (-t+(n:ℝ)*psiArbol a t)=Real.exp (-t)*t^n*Real.exp (-accionArbolE a n ((n:ℝ)/t)) := by
  have hN : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hscale : (n:ℝ)/t/(n:ℝ)=t⁻¹ := by field_simp
  have hsum : (∑' q : ℕ, (paseosArbol a (2*(q+1)) 0:ℝ)/(((q:ℝ)+1)*t^(q+1))) =
      ∑' q, terminoArbolE a n ((n:ℝ)/t) q := by
    apply tsum_congr; intro q
    dsimp [terminoArbolE]; rw [hscale,inv_pow]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [psiArbol,hsum,show -t+(n:ℝ)*(Real.log t-∑' q, terminoArbolE a n ((n:ℝ)/t) q)=
      (-t+(n:ℝ)*Real.log t)+(-accionArbolE a n ((n:ℝ)/t)) by dsimp [accionArbolE]; ring,
    Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log ht]

theorem integral_ponderada_arbolE {a n : ℕ} (hn : 0<n) (g : ℝ→ℝ) :
    (∫ t in Ici ((n:ℝ)/8), g t*Real.exp (-t+(n:ℝ)*psiArbol a t)) =
      (n.factorial:ℝ)*mediaGamma n (fun t => g t*pesoTruncadoE a n ((n:ℝ)/t)) := by
  let Z := Ici ((n:ℝ)/8)
  let F (t : ℝ) := g t*Real.exp (-t+(n:ℝ)*psiArbol a t)
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hfact : (n.factorial:ℝ)≠0 := by positivity
  have hsub : Z ⊆ Ioi (0:ℝ) := fun t ht => lt_of_lt_of_le (by positivity : 0<(n:ℝ)/8) ht
  have he : (∫ t in Ioi 0, Z.indicator F t) = ∫ t in Z,F t := by
    rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_left.mpr hsub]
  change (∫ t in Z,F t)=(n.factorial:ℝ)*(∫ t in Ioi 0,(g t*pesoTruncadoE a n ((n:ℝ)/t))*densidadGamma n t)
  rw [←he,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0<t := ht
  have hs : (n:ℝ)/t≤8 ↔ t∈Z := by
    change (n:ℝ)/t≤8 ↔ (n:ℝ)/8≤t
    rw [div_le_iff₀ ht',div_le_iff₀ (by norm_num : (0:ℝ)<8)]; constructor <;> intro h <;> linarith
  have h0 := div_nonneg hN.le ht'.le
  change Z.indicator F t=(n.factorial:ℝ)*(g t*pesoTruncadoE a n ((n:ℝ)/t)*densidadGamma n t)
  by_cases h : t∈Z
  · rw [Set.indicator_of_mem h,pesoTruncadoE,if_pos ⟨h0,hs.mpr h⟩]
    dsimp [F,densidadGamma]; rw [exponencial_arbolE hn a ht']; field_simp
  · rw [Set.indicator_of_notMem h,pesoTruncadoE,if_neg (fun q => h (hs.mp q.2))]
    ring

theorem peso_y_coeficiente_arbolE (a : ℕ) (ha : 2≤a) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, 128*a≤n →
      (Real.exp (-(8*(a:ℝ)))*(n.factorial:ℝ)/2 ≤ pesoUnaFila a n) ∧
      0<pesoUnaFila a n ∧ |(n:ℝ)^4*yUnaFila a n-1|≤C/(n:ℝ) := by
  let E := Real.exp (-(8*(a:ℝ)))
  let H := 2*(100+24*(a:ℝ))
  have he : 0<E := Real.exp_pos _
  have hh : 0≤H := by dsimp [H]; positivity
  refine ⟨H/(E/2),by positivity,?_⟩
  intro n hn
  have hn' : 0<n := by omega
  have hN : (0:ℝ)<n := by exact_mod_cast hn'
  have hf : (0:ℝ)<n.factorial := by positivity
  let w (t : ℝ) := pesoTruncadoE a n ((n:ℝ)/t)
  let m := mediaGamma n w
  let v := mediaGamma n (fun t => w t*((n:ℝ)/t)^4)
  obtain ⟨hm,hv⟩ := media_peso_una_filaE ha hn
  change E/2 ≤ m at hm
  change |v-m|≤H/(n:ℝ) at hv
  have hm0 : 0 < m := (show 0<E/2 by positivity).trans_le hm
  have hZ : pesoUnaFila a n=(n.factorial:ℝ)*m := by
    simpa only [pesoUnaFila,one_mul,m,w] using integral_ponderada_arbolE (a:=a) hn' (fun _ => 1)
  have hv' : (n:ℝ)^4*(∫ t in Ici ((n:ℝ)/8),t⁻¹^4*Real.exp (-t+(n:ℝ)*psiArbol a t))=(n.factorial:ℝ)*v := by
    rw [integral_ponderada_arbolE (a:=a) hn' (fun t => t⁻¹^4)]
    unfold v mediaGamma
    rw [mul_left_comm ((n:ℝ)^4) (n.factorial:ℝ)]
    apply congrArg ((n.factorial:ℝ)*·)
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp [w]
    ring
  have hZ0 : 0<pesoUnaFila a n := hZ.symm ▸ mul_pos hf hm0
  refine ⟨hZ ▸ (show E*(n.factorial:ℝ)/2≤(n.factorial:ℝ)*m by nlinarith [mul_le_mul_of_nonneg_left hm hf.le]),hZ0,?_⟩
  rw [yUnaFila,←mul_div_assoc,hv',hZ,mul_div_mul_left _ _ hf.ne',show v/m-1=(v-m)/m by field_simp]
  rw [abs_div,abs_of_pos hm0]
  exact (div_le_div₀ (by positivity) hv (by positivity : 0<E/2) hm).trans_eq (by ring)

end Erdos725.Articulo2
