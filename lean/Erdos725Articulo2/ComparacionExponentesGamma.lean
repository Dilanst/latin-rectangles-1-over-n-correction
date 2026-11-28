import Erdos725Articulo2.MasaVentanaFisica

open Set MeasureTheory Erdos725.Articulo1

namespace Erdos725.Articulo2

private theorem exponencial_lipschitz {A x y : ℝ} (hx : |x|≤A) (hy : |y|≤A) :
    |Real.exp x-Real.exp y| ≤ Real.exp A * |x-y| := by
  exact (convex_Icc (-A) A).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr ht.2)
    (abs_le.mp hy) (abs_le.mp hx)

private theorem log_lipschitz {a x y : ℝ} (ha : 0<a) (hx : a≤x) (hy : a≤y) :
    |Real.log x-Real.log y| ≤ 1/a*|x-y| := by
  exact (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (Real.hasDerivAt_log ((ha.trans_le ht).ne')).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ha.trans_le ht)),one_div]
      exact inv_anti₀ ha ht) hy hx

noncomputable def integralExponenteGamma (K : ℕ) (δ : ℝ) (X : ℝ→ℝ) : ℝ :=
  ∫ t in ventanaFisica K δ, Real.exp (X t)*densidadGamma K t

/-- Un error E|K/T−1| en el exponente cuesta E/√K después de integrar.
También se permite un error uniforme D. -/
theorem comparar_exponentes_gamma {δ : ℝ} (hd : 0<δ) :
    ∃ k0 : ℕ, ∀ K : ℕ, k0≤K → ∀ X Y : ℝ→ℝ, Measurable X → Measurable Y →
      ∀ A D E : ℝ, 0≤D → 0≤E →
      (∀ t∈ventanaFisica K δ, |X t|≤A ∧ |Y t|≤A ∧ |X t-Y t|≤D+E*|(K:ℝ)/t-1|) →
      0 < integralExponenteGamma K δ X ∧ 0 < integralExponenteGamma K δ Y ∧
      |Real.log (integralExponenteGamma K δ X) - Real.log (integralExponenteGamma K δ Y)| ≤
        (2*Real.exp (2*A))*(D+2*E/Real.sqrt K) := by
  obtain ⟨k,h⟩ := masa_y_desviacion_gamma hd
  refine ⟨k,?_⟩
  intro K hK X Y hmX hmY A D E hD hE hcomp
  let Z := ventanaFisica K δ
  let d := densidadGamma K
  let u (t : ℝ) := (K:ℝ)/t-1
  have hz := ventana_fisica_medible K δ
  have hsub : Z⊆Ioi 0 := fun _ hh => hh.1
  have hden (t : ℝ) (ht : 0<t) : 0≤d t := by dsimp [d,densidadGamma]; positivity
  have hid : IntegrableOn d Z := (densidad_fisica_integrable K).mono_set hsub
  have hmd : Measurable d := by change Measurable (fun t : ℝ => Real.exp (-t)*t^K/K.factorial); fun_prop
  have hmu : Measurable u := (measurable_const.div measurable_id).sub measurable_const
  obtain ⟨hmass,habs⟩ := h K hK
  have hupper : (∫ t in Z, d t)≤1 := by
    have hh := setIntegral_mono_set (densidad_fisica_integrable K)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hden t ht) hsub.eventuallyLE
    have h1 : (∫ t in Ioi 0, d t)=1 := by
      simpa [d,densidadGamma,mediaGamma,Nat.factorial_ne_zero] using momento_gamma K 0 (Nat.zero_le _)
    exact hh.trans_eq h1
  have hi_abs : IntegrableOn (fun t => |u t| * d t) Z := by
    apply (hid.const_mul δ).mono' (hmu.abs.mul hmd).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hz] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (hden _ ht.1))]
    exact mul_le_mul_of_nonneg_right ht.2 (hden _ ht.1)
  let P (F : ℝ→ℝ) (t : ℝ) := Real.exp (F t)*d t
  have heach (F : ℝ→ℝ) (hmF : Measurable F) (hF : ∀t∈Z, |F t|≤A) :
      IntegrableOn (P F) Z ∧ Real.exp (-A)/2 ≤ integralExponenteGamma K δ F := by
    have hi : IntegrableOn (P F) Z := by
      apply (hid.const_mul (Real.exp A)).mono' ((Real.measurable_exp.comp hmF).mul hmd).aestronglyMeasurable
      filter_upwards [ae_restrict_mem hz] with t ht
      change ‖Real.exp (F t)*d t‖≤Real.exp A*d t
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hden _ ht.1))]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hF _ ht)).2) (hden _ ht.1)
    have hh := setIntegral_mono_on (hid.const_mul (Real.exp (-A))) hi hz (fun t ht =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hF _ ht)).1) (hden _ ht.1))
    rw [integral_const_mul] at hh
    have hmass' : Real.exp (-A)/2≤Real.exp (-A)*(∫ t in Z, d t) := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hmass (Real.exp_pos (-A)).le
    exact ⟨hi,hmass'.trans hh⟩
  obtain ⟨hiX,hX⟩ := heach X hmX (fun t ht => (hcomp t ht).1)
  obtain ⟨hiY,hY⟩ := heach Y hmY (fun t ht => (hcomp t ht).2.1)
  have hpos : 0<Real.exp (-A)/2 := by positivity
  refine ⟨hpos.trans_le hX,hpos.trans_le hY,(log_lipschitz hpos hX hY).trans ?_⟩
  have hp (t : ℝ) (ht : t∈Z) :
      |P X t-P Y t|≤ (Real.exp A*D)*d t+(Real.exp A*E)*(|u t| * d t) := by
    dsimp only [P]
    rw [←sub_mul,abs_mul,abs_of_nonneg (hden _ ht.1)]
    obtain ⟨hx,hy,hxy⟩ := hcomp t ht
    exact (mul_le_mul_of_nonneg_right ((exponencial_lipschitz hx hy).trans
      (mul_le_mul_of_nonneg_left hxy (Real.exp_pos _).le)) (hden _ ht.1)).trans_eq (by dsimp [u]; ring)
  have hI : |integralExponenteGamma K δ X-integralExponenteGamma K δ Y| ≤
      Real.exp A*(D+2*E/Real.sqrt K) := by
    change |(∫ t in Z, P X t)-(∫ t in Z, P Y t)|≤_
    rw [←integral_sub hiX hiY]
    apply abs_integral_le_integral_abs.trans
    apply (setIntegral_mono_on (hiX.sub hiY).abs ((hid.const_mul (Real.exp A*D)).add
      (hi_abs.const_mul (Real.exp A*E))) hz hp).trans
    change (∫ t in Z, (Real.exp A*D)*d t+(Real.exp A*E)*(|u t| * d t))≤_
    rw [integral_add (hid.const_mul (Real.exp A*D)) (hi_abs.const_mul (Real.exp A*E)),
      integral_const_mul,integral_const_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hupper (by positivity))
      (mul_le_mul_of_nonneg_left habs (by positivity))).trans_eq (by ring)
  apply (mul_le_mul_of_nonneg_left hI (by positivity : 0≤1/(Real.exp (-A)/2))).trans_eq
  rw [Real.exp_neg,show 2*A=A+A by ring,Real.exp_add]
  field_simp

end Erdos725.Articulo2
