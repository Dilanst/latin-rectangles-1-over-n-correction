import Erdos725Articulo2.CotasModeloGammaB

open Set Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.CoefResidual Erdos725.Articulo1.Diagramas
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

noncomputable def logModeloGammaB {m n : ℕ} (R : Fin m→Equiv.Perm (Fin n)) : ℝ :=
  Real.log (integralExponenteGamma n ventanaResidualDos (fun t =>
    modeloGammaB n (Razon m n) (Eps (Centrada R)) ((n:ℝ)/t)))

/-- Comparación de las dos integrales logarítmicas a partir del error uniforme de dos lazos y del error
congelado de tres lazos. El factor |s−1| contribuye una potencia n⁻¹ᐟ² al integrar. -/
theorem comparacion_modelo_gamma_B {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ A : ℝ, 0≤A ∧ ∀ n m : ℕ, N≤n → (m:ℝ)≤c*n → ∀ R : Fin m→Equiv.Perm (Fin n),
    EsLatino R → EsBueno c R → ∀ d₂ d₃ L : ℝ, 0≤d₂ → 0≤d₃ → 0≤L →
    (∀ s : ℝ, |s-1|≤ventanaResidualDos → |(coefFisico (Normalizada R) s).re/n-
      polDosLazos n (Razon m n) (Eps (Centrada R)) s|≤d₂) →
    (∀ s : ℝ, |s-1|≤ventanaResidualDos → |segundoWickFisico (Normalizada R) s-
      (3*Razon m n/2+13*(Razon m n)^2/2+3*(Razon m n)^3)/(n:ℝ)^2|≤d₃+L*|s-1|) →
    |aproximacionFisicaGamma R-logModeloGammaB R|≤A*(d₂+d₃+2*L/Real.sqrt n) := by
  let M := 1/(1-c)
  let γ := 1-(2:ℝ)^(-(4:ℝ)⁻¹)
  have hM : 1≤M := (one_le_div (sub_pos.mpr hc)).mpr (by linarith)
  have hγ : 0<γ := lt_trans (by norm_num : (0:ℝ)<159/1000) brecha_codegrado_numerica
  have hg : γ≤1 := sub_le_self _ (Real.rpow_pos_of_pos (by norm_num) _).le
  obtain ⟨N,W,hW,hWick⟩ := cotas_ordenes_wick hM hγ hg
  obtain ⟨B,hB,hMod⟩ := cota_modelo_gamma_B M
  obtain ⟨N',hCmp⟩ := comparar_exponentes_gamma ventana_modelo_B.1
  let A := max (6*M+W+W) B
  refine ⟨max 1 (max N (max N' ⌈40/(1-c)^2⌉₊)),2*Real.exp (2*A),by positivity,?_⟩
  intro n m hn hmc R hR hgood d₂ d₃ L h₂ h₃ hL hDOS hTRES
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (show c*(n:ℝ)<n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have hsize : 40/(1-c)^2≤(n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈40/(1-c)^2⌉₊≤n by omega))
  obtain ⟨he,hgap,_⟩ := clase_de_bueno hc hsize hmc hR hgood
  let D := Normalizada R
  let b := Centrada R
  let G := bᵀ*b
  let g := Razon m n
  let e := Eps b
  have hgap' : ‖b‖≤1-γ := by simpa [b,γ] using hgap
  have hD := normalizada_biestocastica hR hmn
  have htr : G.trace=g := traza_gram hR hmn
  have hg0 : 0≤g := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hmn.le))
  have hgM : g≤M := (div_le_div_iff₀ (sub_pos.mpr (show (m:ℝ)<n by exact_mod_cast hmn)) (sub_pos.mpr hc)).mpr
    (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hc0.le])
  have heps : 0≤e ∧ e≤g := by
    simpa only [←htr] using potencias_gram_acotadas b (hgap'.trans (by linarith)) (j:=2) (by decide)
  let s (t : ℝ) := (n:ℝ)/t
  let X (t : ℝ) := exponenteFisicoDos D (s t)
  let Y (t : ℝ) := modeloGammaB n g e (s t)
  have hS : Measurable s := measurable_const.div measurable_id
  have hP : Measurable (fun x : ℝ => (coefFisico D x).re/n) := by
    simpa only [base_exceso_fisico (show 0<n by omega)] using base_wick_medible D
  have hG : Measurable (fun x : ℝ => exponenteGramDos G x) := by unfold exponenteGramDos; fun_prop
  have hX : Measurable X := ((hG.comp hS).add (hP.comp hS)).add ((segundo_wick_medible D).comp hS)
  have hY : Measurable Y := by dsimp only [Y,modeloGammaB,polDosLazos]; fun_prop
  have hpt (t : ℝ) (ht : t∈ventanaFisica n ventanaResidualDos) :
      |X t|≤A ∧ |Y t|≤A ∧ |X t-Y t|≤(d₂+d₃)+L*|(n:ℝ)/t-1| := by
    have hs : |s t-1|≤ventanaResidualDos := ht.2
    obtain ⟨hP',hQ⟩ := hWick n (by omega) D hD he hgap' _ hs
    have hG' := (cota_exponente_gram b hγ hg hgap' (htr.trans_le hgM) hs).1
    have hbX : |X t|≤6*M+W+W := (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans
      (add_le_add (add_le_add hG' (hP'.trans (div_le_self hW hn1))) (hQ.trans (div_le_self hW (one_le_pow₀ hn1)))))
    refine ⟨hbX.trans (le_max_left ..),(hMod n (by omega) g e _ (by rwa [abs_of_nonneg hg0])
      (by rw [abs_of_nonneg heps.1]; exact heps.2.trans hgM) hs).trans (le_max_right ..),?_⟩
    have hid : X t-Y t=((coefFisico D (s t)).re/n-polDosLazos n g e (s t))+
        (segundoWickFisico D (s t)-(3*g/2+13*g^2/2+3*g^3)/(n:ℝ)^2) := by
      change (exponenteGramDos G (s t)+_+_)-modeloGammaB n g e (s t)=_
      rw [exponenteGramDos,htr,modeloGammaB]; change ((_-1)/2*g+(_-1)/4*e+_+_)-_=_
      ring
    rw [hid]
    exact (abs_add_le ..).trans ((add_le_add (hDOS _ hs) (hTRES _ hs)).trans_eq (by dsimp [s]; ring))
  exact (hCmp n (by omega) X Y hX hY A (d₂+d₃) L (add_nonneg h₂ h₃) hL hpt).2.2

end Erdos725.Articulo2

