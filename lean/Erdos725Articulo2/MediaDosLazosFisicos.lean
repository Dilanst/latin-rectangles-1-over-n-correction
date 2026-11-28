import Erdos725Articulo2.DosLazosUniformes
import Erdos725Articulo2.MediaCubosFueraDiagonal
import Erdos725Articulo2.MediaEstaticaGammaF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas Erdos725.Articulo1.CoefResidual
open Erdos725.Articulo1.VarianzaFila
open scoped Matrix.Norms.L2Operator
open private razon_le from Erdos725Articulo1.Entrada

namespace Erdos725.Articulo2

theorem media_error_diagramas_dos {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ n0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n m : ℕ, n0≤n → 1 ≤ m → (m:ℝ)≤c*n →
      mediaLat m n (fun R => errorDiagramasDos (Centrada R))≤C/(n:ℝ)^((5:ℝ)/2) := by
  obtain ⟨N,T,hT,htr⟩ := traza_cubica_uniforme_F2 hc0 hc
  let Q := 2*c^4/(1-c)^4+18/(1-c)^8
  let P := 10/(1-c)^6
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hP : 0≤P := by dsimp [P]; positivity
  refine ⟨max N 1,T+(Q+1)+2*P,by positivity,?_⟩
  intro n m hn hm hmc
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (show c*(n:ℝ)<n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have hd : 0<(n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hmn)
  have hl : (1-c)*n ≤ (n:ℝ)-m := by linarith
  let e (R : Rect m n) := Eps (Centrada R.val)
  let t (R : Rect m n) := ((B (Centrada R.val))^3).trace
  let f (R : Rect m n) := cubosFueraDiagonal (B (Centrada R.val))
  let f' (R : Rect m n) := cubosFueraDiagonal (B (Centrada R.val)ᵀ)
  have h4 := segundo_epsilon_uniforme hm hmn c hc hmc
  rw [media_subtipo] at h4
  change mediaRect (fun R => (e R)^2)≤Q/(n:ℝ)^2 at h4
  have hpt (R : Rect m n) : e R≤(n:ℝ)*(e R)^2+1/n := by
    apply (mul_le_mul_iff_of_pos_right hn0).mp
    have he := sq_nonneg ((n:ℝ)*e R-1)
    field_simp
    nlinarith only [he,sq_nonneg ((n:ℝ)*e R)]
  have he := mediaRect_monoF2 hpt
  rw [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le] at he
  have he' : mediaRect e≤(Q+1)/n := by
    apply he.trans ((add_le_add (mul_le_mul_of_nonneg_left h4 hn0.le) le_rfl).trans_eq _)
    field_simp
  have ht := (le_abs_self _).trans (htr n m (by omega) hm hmc)
  rw [media_subtipo] at ht
  change mediaRect t≤T/(n:ℝ)^2 at ht
  have hf := media_cubos_fuera_diagonal hm hmn
  simp only [media_subtipo] at hf
  have hblock : 10*(n:ℝ)^3*Real.sqrt n/((n:ℝ)-m)^6≤P/(n:ℝ)^((5:ℝ)/2) := by
    have hpow : (n:ℝ)^((5:ℝ)/2)=(n:ℝ)^2*Real.sqrt n := by
      rw [show (5:ℝ)/2=(2:ℝ)+1/2 by norm_num,Real.rpow_add hn0,←Real.sqrt_eq_rpow,Real.rpow_two]
    have hden : 0<(1-c)*(n:ℝ) := mul_pos (sub_pos.mpr hc) hn0
    apply (div_le_div_of_nonneg_left (by positivity) (pow_pos hden 6) (pow_le_pow_left₀ hden.le hl 6)).trans_eq
    rw [hpow,mul_pow]; dsimp only [P]
    have hs := Real.sq_sqrt hn0.le
    field_simp
    rw [hs]
  have hfb : mediaRect f≤P/(n:ℝ)^((5:ℝ)/2) := hf.2.trans hblock
  have hfb' : mediaRect f'≤P/(n:ℝ)^((5:ℝ)/2) := by
    apply (le_of_eq _).trans (hf.1.trans hblock); simp [mediaRect,f',B]
  have hcmp : (n:ℝ)^((5:ℝ)/2)≤(n:ℝ)^3 := by
    rw [←Real.rpow_natCast _ 3]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  rw [media_subtipo]
  change mediaRect (fun R => t R/n+e R/(n:ℝ)^2+f R+f' R)≤_
  simp_rw [div_eq_inv_mul]
  rw [mediaRect_sumaF2,mediaRect_sumaF2,mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_escalarF2]
  apply (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
    (mul_le_mul_of_nonneg_left he' (by positivity))) hfb) hfb').trans
  have hr : (n:ℝ)⁻¹*(T/(n:ℝ)^2)+((n:ℝ)^2)⁻¹*((Q+1)/n)=(T+(Q+1))/(n:ℝ)^3 := by ring
  rw [hr]
  have hfinal (z : ℝ) : (T+(Q+1))/z+P/z+P/z=z⁻¹*(T+(Q+1)+2*P) := by ring
  rw [show (2:ℝ)⁻¹*5=5/2 by norm_num]
  exact (add_le_add (add_le_add (div_le_div_of_nonneg_left (show 0≤T+(Q+1) by positivity)
    (Real.rpow_pos_of_pos hn0 _) hcmp) le_rfl) le_rfl).trans_eq (hfinal _)

/-- Lema de dos lazos sobre la clase física. Un mismo mayorante domina el
resto para todos los s de la ventana y tiene media O(n⁻⁵ᐟ²). -/
theorem media_dos_lazos_fisicos {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ n0 : ℕ, ∃ A C : ℝ, 0≤A ∧ 0≤C ∧ ∀ n m : ℕ, n0≤n → 1 ≤ m → (m:ℝ)≤c*n →
      (∀ R : Fin m→Equiv.Perm (Fin n), EsLatino R → EsBueno c R → ∀ s : ℝ, |s-1|≤ventanaResidualDos →
        |(coefFisico (Normalizada R) s).re/n-polDosLazos n (Razon m n) (Eps (Centrada R)) s|≤
          A*errorDiagramasDos (Centrada R)) ∧
      mediaLat m n (fun R => A*errorDiagramasDos (Centrada R))≤C/(n:ℝ)^((5:ℝ)/2) := by
  let γ := 1-(2:ℝ)^(-(4:ℝ)⁻¹)
  let H := 2/γ
  have hγ : 0<γ := lt_trans (by norm_num : (0:ℝ)<159/1000) brecha_codegrado_numerica
  have hg : γ≤1 := sub_le_self _ (Real.rpow_pos_of_pos (by norm_num) _).le
  have hH : 0≤H := by dsimp [H]; positivity
  obtain ⟨A,hA,hmat⟩ := dos_lazos_uniformes (le_max_left 1 (c/(1-c))) hH
  obtain ⟨N,C,hC,hmean⟩ := media_error_diagramas_dos hc0 hc
  refine ⟨max N (max 1 ⌈40/(1-c)^2⌉₊),A,A*C,hA,mul_nonneg hA hC,?_⟩
  intro n m hn hm hmc
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (show c*(n:ℝ)<n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have hsize : 40/(1-c)^2≤(n:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈40/(1-c)^2⌉₊≤n by omega))
  refine ⟨?_,?_⟩
  · intro R hR hgood s hs
    obtain ⟨_,hgap,_⟩ := clase_de_bueno hc hsize hmc hR hgood
    have hgap' : ‖Centrada R‖≤1-γ := by simpa [γ] using hgap
    change |s-1|≤γ/4 at hs
    have hsp := abs_le.mp hs
    have hs0 : 0<s := by linarith
    have has : |s|≤1+γ/4 := by rw [abs_of_pos hs0]; linarith
    let r := ‖s • Centrada R‖
    have h0 : 0≤r := norm_nonneg _
    have hr' : r≤1-γ/2 := by
      dsimp only [r]; rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul has hgap' (norm_nonneg _) (by linarith)).trans (by nlinarith only [hγ,sq_nonneg γ])
    have hr : r<1 := by linarith
    have hd : 0<1-r^2 := by nlinarith only [mul_pos (sub_pos.mpr hr) (show 0<1+r by linarith)]
    have hG : Gamma (s • Centrada R)≤H := by
      change (1-r^2)⁻¹≤2/γ
      rw [←one_div,div_le_div_iff₀ hd hγ]
      nlinarith only [hr',mul_nonneg h0 (sub_nonneg.mpr hr.le)]
    have hw : r/(1-r)≤H := by
      change r/(1-r)≤2/γ
      rw [div_le_div_iff₀ (sub_pos.mpr hr) hγ]
      nlinarith only [hr',mul_le_mul_of_nonneg_right hr.le hγ.le]
    exact hmat hR hmn ((razon_le hc hmc hmn).trans (le_max_right ..)) s
      (has.trans (by linarith)) hr hG hw
  · have he := hmean n m (by omega) hm hmc
    rw [media_subtipo] at he ⊢
    change mediaRect (fun R : Rect m n => A*errorDiagramasDos (Centrada R.val))≤_
    rw [mediaRect_escalarF2]
    exact (mul_le_mul_of_nonneg_left he hA).trans_eq (by ring)

end Erdos725.Articulo2
