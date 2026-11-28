import Erdos725Articulo2.ReduccionGammaTraza
import Erdos725Articulo2.TrazaCubicaUniforme

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

/-- Ventana de la brecha del suceso bueno, de radio γ★/4. -/
noncomputable def ventanaResidualDos := (1-(2:ℝ)^(-(4:ℝ)⁻¹))/4

noncomputable def aproximacionFisicaGamma {m n : ℕ} (R : Fin m→Equiv.Perm (Fin n)) : ℝ :=
  Real.log (integralExponenteGamma n ventanaResidualDos (fun t => exponenteFisicoDos (Normalizada R) ((n:ℝ)/t)))

/-- Control en media absoluta restringida, a la escala n⁻⁵ᐟ² de la firma
congelada, tras sustituir la estática por la integral física explícita.
La traza cúbica se promedia con el resultado físico de F2. -/
theorem media_estatica_gamma_F2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ n0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n m : ℕ, n0 ≤ n → 1 ≤ m → (m:ℝ) ≤ c*n →
    mediaLat m n (fun R => if EsBueno c R then
      |calE (Normalizada R)-aproximacionFisicaGamma R| else 0) ≤ C/(n:ℝ)^((5:ℝ)/2) := by
  let M := 1/(1-c)
  let γ := 1-(2:ℝ)^(-(4:ℝ)⁻¹)
  have hM : 1≤M := (one_le_div (sub_pos.mpr hc)).mpr (by linarith)
  have hγ : 0<γ := lt_trans (by norm_num : (0:ℝ)<159/1000) brecha_codegrado_numerica
  have hg : γ≤1 := sub_le_self _ (Real.rpow_pos_of_pos (by norm_num) _).le
  obtain ⟨N,A,hA,hGamma⟩ := reduccion_gamma_traza_tres hM hγ hg
  obtain ⟨T,L,hL,hTr⟩ := traza_cubica_uniforme_F2 hc0 hc
  refine ⟨max 1 (max N (max T ⌈40/(1-c)^2⌉₊)),A+A*L,by positivity,?_⟩
  intro n m hn hm hmc
  have hN : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (show c*(n:ℝ)<n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have hsize : 40/(1-c)^2≤(n:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈40/(1-c)^2⌉₊≤n by omega))
  let tr (R : Fin m→Equiv.Perm (Fin n)) := (((Centrada R)ᵀ*Centrada R)^3).trace
  let a := A/(n:ℝ)^3
  let e := A/Real.sqrt n
  have he : 0≤e := by dsimp [e]; positivity
  have htr0 (R : Fin m→Equiv.Perm (Fin n)) : 0≤tr R := by
    obtain ⟨σ,X,Y,hXY,hX,hY,hσ,_⟩ := factorizacion_espectral_polar (Centrada R)
    dsimp only [tr]
    rw [traza_potencias_factores _ X Y σ hXY hX hY]
    exact sum_nonneg (fun i _ => pow_nonneg (hσ i).1 _)
  have hpoint (R : Rect m n) : (if EsBueno c R.val then
      |calE (Normalizada R.val)-aproximacionFisicaGamma R.val| else 0) ≤ a+e*tr R.val := by
    by_cases hgood : EsBueno c R.val
    · rw [if_pos hgood]
      have hR := (mem_filter.mp R.property).2
      obtain ⟨hentry,hgap,_⟩ := clase_de_bueno hc hsize hmc hR hgood
      have hgap' : ‖Normalizada R.val-U n‖≤1-γ := by simpa [γ] using hgap
      have h := (hGamma n (by omega) (Normalizada R.val) (normalizada_biestocastica hR hmn) hentry hgap').2
      exact h.trans_eq (by change A/(n:ℝ)^3+A*tr R.val/Real.sqrt n=a+e*tr R.val; dsimp only [a,e]; ring)
    · rw [if_neg hgood]; exact add_nonneg (div_nonneg hA (by positivity)) (mul_nonneg he (htr0 _))
  have hh := mediaRect_monoF2 hpoint
  rw [mediaRect_sumaF2,mediaRect_constF2 hmn.le,mediaRect_escalarF2] at hh
  have htm := (le_abs_self _).trans (hTr n m (by omega) hm hmc)
  rw [media_subtipo] at htm ⊢
  apply hh.trans
  have hpow : (n:ℝ)^((5:ℝ)/2)=(n:ℝ)^2*Real.sqrt n := by
    rw [show (5:ℝ)/2=(2:ℝ)+1/2 by norm_num,Real.rpow_add hn0,←Real.sqrt_eq_rpow,Real.rpow_two]
  have hcmp : (n:ℝ)^((5:ℝ)/2)≤(n:ℝ)^3 := by
    rw [←Real.rpow_natCast _ 3]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  apply (add_le_add (div_le_div_of_nonneg_left hA (Real.rpow_pos_of_pos hn0 _) hcmp)
    (mul_le_mul_of_nonneg_left htm he)).trans_eq
  rw [hpow]; dsimp only [e]; ring

end Erdos725.Articulo2
