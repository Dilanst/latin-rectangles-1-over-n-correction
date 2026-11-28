import Erdos725Articulo2.MediaErrorEntradaTres
import Erdos725Articulo2.PerturbacionClaseDos
import Erdos725Articulo2.SegundoBloqueWick
import Erdos725Articulo2.MediaEstaticaGammaF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas Erdos725.Articulo1.CoefResidual
open Erdos725.Articulo1.VarianzaFila
open scoped Matrix.Norms.L2Operator
open private razon_le from Erdos725Articulo1.Entrada

namespace Erdos725.Articulo2

private theorem cotas_nucleo_principal {m n : ℕ} {R : Fin m→Equiv.Perm (Fin n)}
    (hmn : m<n) {M s : ℝ} (hM : 1≤M) (hg : Razon m n≤M) (hs : |s|≤2)
    (i j : Fin n⊕Fin n) : |nucleoPrincipal (Centrada R) s (-(s^2)*Razon m n/n) i j|≤4*M/n := by
  let g := Razon m n
  have hn : 0<(n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hmn)
  have hg0 : 0≤g := div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (by exact_mod_cast hmn)).le
  have hM0 : 0≤M := by linarith
  have hs2 : s^2≤4 := by simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans_eq (by norm_num)
  have hd : |-(s^2)*g/n|≤4*M/n := by
    rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonneg hg0,abs_of_nonneg hn.le]
    exact div_le_div_of_nonneg_right (mul_le_mul hs2 hg hg0 (by norm_num)) hn.le
  have hb (i j : Fin n) : |s*Centrada R i j|≤4*M/n := by
    have hentry : |Centrada R i j|≤M/n := by
      rw [centrada_entrada hmn]; split_ifs
      · rw [abs_div,abs_neg,abs_one,abs_of_nonneg hn.le]; exact div_le_div_of_nonneg_right hM hn.le
      · rw [abs_of_nonneg (div_nonneg hg0 hn.le)]; exact div_le_div_of_nonneg_right hg hn.le
    rw [abs_mul]; apply (mul_le_mul hs hentry (abs_nonneg _) (by norm_num)).trans
    rw [←mul_div_assoc]; gcongr; norm_num
  cases i <;> cases j <;>
    simp only [nucleoPrincipal,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      diagonal_apply,smul_apply,smul_eq_mul,transpose_apply] <;>
    first | exact hb _ _ | split_ifs <;> first | exact hd | simpa only [abs_zero] using (show 0≤4*M/n by positivity)

private theorem reemplazo_funcional {c : ℝ} (hc0 : 0<c) (hc : c<1)
    (F : ∀ n : ℕ, ((Fin n⊕Fin n)→(Fin n⊕Fin n)→ℝ)→ℝ)
    (hF : ∀ a : ℝ, 1≤a → ∃ k : ℝ, 0≤k ∧ ∀ {m n : ℕ}, 0<n →
      ∀ (V W : Rect m n→(Fin n⊕Fin n)→(Fin n⊕Fin n)→ℝ) {δ : ℝ}, 0≤δ →
      (∀ R i j, |V R i j|≤a/n) → (∀ R i j, |W R i j|≤a/n) →
      (∀ i j, mediaRect (fun R => |V R i j-W R i j|)≤(a/n)*δ) →
      mediaRect (fun R => |F n (V R)-F n (W R)|)≤k*δ/(n:ℝ)^2) :
    ∃ n0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n m : ℕ, n0≤n → 1 ≤ m → (m:ℝ)≤c*n →
      ∀ s : Rect m n→ℝ, (∀ R, |s R-1|≤ventanaResidualDos) →
      mediaRect (fun R => if EsBueno c R.val then
        |F n (covFisica (Normalizada R.val) (s R))-
          F n (nucleoPrincipal (Centrada R.val) (s R) (-(s R)^2*Razon m n/n))|
        else 0)≤C/(n:ℝ)^((5:ℝ)/2) := by
  let M := 1/(1-c)
  let γ := 1-(2:ℝ)^(-(4:ℝ)⁻¹)
  let H := 2/γ
  have hM : 1≤M := (one_le_div (sub_pos.mpr hc)).mpr (by linarith)
  have hM0 : 0≤M := by linarith
  have hγ : 0<γ := lt_trans (by norm_num : (0:ℝ)<159/1000) brecha_codegrado_numerica
  have hγ1 : γ≤1 := sub_le_self _ (Real.rpow_pos_of_pos (by norm_num) _).le
  have hH : 0≤H := by dsimp [H]; positivity
  obtain ⟨D,hD,hentry⟩ := media_error_entrada_tres hM hH
  let a := 1+4*M+12*M/γ
  have hfrac : 0≤12*M/γ := by positivity
  have ha : 1≤a := by dsimp [a]; linarith
  have ha0 : 0≤a := by linarith
  obtain ⟨k,hk,hfun⟩ := hF a ha
  refine ⟨max 1 ⌈40/(1-c)^2⌉₊,k*D,by positivity,?_⟩
  intro n m hn hm hmc s hs
  have hn' : 0<n := by omega
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn'
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (show c*(n:ℝ)<n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have hg : Razon m n≤M := (razon_le hc hmc hmn).trans (div_le_div_of_nonneg_right hc.le (sub_pos.mpr hc).le)
  have hratio : (n:ℝ)≤M*((n:ℝ)-m) := by dsimp only [M]; rw [one_div,←div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hc)]; linarith
  have hsize : 40/(1-c)^2≤(n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈40/(1-c)^2⌉₊≤n by omega))
  let g := Razon m n
  let B₀ (R : Rect m n) := nucleoPrincipal (Centrada R.val) (s R) (-(s R)^2*g/n)
  let K₀ (R : Rect m n) := covFisica (Normalizada R.val) (s R)
  let V (R : Rect m n) := if EsBueno c R.val then K₀ R else 0
  let W (R : Rect m n) := if EsBueno c R.val then B₀ R else 0
  have hswin (R : Rect m n) : |s R|≤1+γ/4 := by
    have hh := abs_le.mp (hs R)
    change -(γ/4)≤s R-1 ∧ s R-1≤γ/4 at hh
    rw [abs_of_pos (by linarith : 0<s R)]; linarith
  have hs2 (R : Rect m n) : |s R|≤2 := (hswin R).trans (by linarith)
  have hclass (R : Rect m n) (hgood : EsBueno c R.val) :
      ‖s R • Centrada R.val‖ < 1 ∧ Gamma (s R • Centrada R.val)≤H ∧ ∀ i j, |K₀ R i j|≤a/n := by
    have hR := (mem_filter.mp R.property).2
    obtain ⟨he,hgap,_⟩ := clase_de_bueno hc hsize hmc hR hgood
    have hgap' : ‖Centrada R.val‖≤1-γ := by simpa [γ] using hgap
    let r := ‖s R • Centrada R.val‖
    have h0 : 0≤r := norm_nonneg _
    have hr' : r≤1-γ/2 := by
      dsimp only [r]; rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul (hswin R) hgap' (norm_nonneg _) (by linarith)).trans (by nlinarith only [hγ,sq_nonneg γ])
    have hr : r<1 := by linarith
    have hd : 0<1-r^2 := by nlinarith only [mul_pos (sub_pos.mpr hr) (show 0<1+r by linarith)]
    refine ⟨hr,?_,?_⟩
    · change (1-r^2)⁻¹≤2/γ
      rw [←one_div,div_le_div_iff₀ hd hγ]
      nlinarith only [hr',mul_nonneg h0 (sub_nonneg.mpr hr.le)]
    · have hrad : 1*|s R|≤Propagador.radio γ := by
        rw [one_mul]; apply (hswin R).trans; dsimp [Propagador.radio]; nlinarith only [hγ,sq_nonneg γ]
      have hmay := mayorada_propagador_escalado hn' (normalizada_biestocastica hR hmn) hM hγ he hγ1 hgap'
        (by norm_num : (0:ℝ)≤1) hrad
      have hev := evalua_propagador_escalado (Centrada R.val) (s R) (le_refl 1) hmay
      intro i j
      exact ((hev i j).cota (hmay i j) (le_refl 1)).trans (div_le_div_of_nonneg_right (by dsimp [a]; linarith) hn0.le)
  have hV (R : Rect m n) (i j) : |V R i j|≤a/n := by
    dsimp only [V]; split_ifs with h
    · exact (hclass R h).2.2 i j
    · simpa only [zero_apply,abs_zero] using div_nonneg ha0 hn0.le
  have hW (R : Rect m n) (i j) : |W R i j|≤a/n := by
    dsimp only [W]; split_ifs with h
    · exact (cotas_nucleo_principal hmn hM hg (hs2 R) i j).trans (div_le_div_of_nonneg_right (by dsimp [a]; linarith) hn0.le)
    · simpa only [zero_apply,abs_zero] using div_nonneg ha0 hn0.le
  have hδ : 0≤D/Real.sqrt n := by positivity
  have hE (i j) : mediaRect (fun R => |V R i j-W R i j|)≤(a/n)*(D/Real.sqrt n) := by
    have hp (R : Rect m n) : |V R i j-W R i j|≤presupuestoEntradaTres (Centrada R.val) H g i j := by
      dsimp only [V,W]; split_ifs with h
      · obtain ⟨hr,hH,_⟩ := hclass R h
        exact error_entrada_tres_lazos (mem_filter.mp R.property).2 hmn (hs2 R) hr hH i j
      · simp only [sub_self,abs_zero]
        cases i <;> cases j <;> dsimp [presupuestoEntradaTres,presupuestoMismoLado,presupuestoCruce] <;>
          first | positivity | apply add_nonneg (by split_ifs <;> positivity) (mul_nonneg (by positivity)
            (add_nonneg (diagonal_gram_dos_no_negativa _ _) (diagonal_gram_dos_no_negativa _ _)))
    have he := (mediaRect_monoF2 hp).trans (hentry hm hmn hratio hg i j)
    apply he.trans
    calc
      _ = (1/n)*(D/Real.sqrt n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha hn0.le) hδ
  have h := hfun hn' V W hδ hV hW hE
  have hid (R : Rect m n) : |F n (V R)-F n (W R)|=
      if EsBueno c R.val then |F n (K₀ R)-F n (B₀ R)| else 0 := by
    dsimp only [V,W]; split_ifs <;> simp
  simp_rw [hid] at h
  apply h.trans_eq
  rw [show (5:ℝ)/2=(2:ℝ)+1/2 by norm_num,Real.rpow_add hn0,←Real.sqrt_eq_rpow,Real.rpow_two]
  ring

/-- Cota media, uniforme en cualquier elección de s por rectángulo, para el
reemplazo de la clase física entera por la clase del bloque principal. -/
theorem reemplazo_clase_dos_fisica {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ n0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n m : ℕ, n0≤n → 1 ≤ m → (m:ℝ)≤c*n →
      ∀ s : Rect m n→ℝ, (∀ R, |s R-1|≤ventanaResidualDos) →
      mediaRect (fun R => if EsBueno c R.val then
        |claseWickFisica (covFisica (Normalizada R.val) (s R)) 2-
          claseWickFisica (nucleoPrincipal (Centrada R.val) (s R) (-(s R)^2*Razon m n/n)) 2|
        else 0)≤C/(n:ℝ)^((5:ℝ)/2) := by
  apply reemplazo_funcional hc0 hc (fun _ v => claseWickFisica v 2)
  intro a ha
  refine ⟨48*(96*a^2*(2*a)^2)^2,by positivity,?_⟩
  intro m n hn V W δ hδ hV hW hD
  have hcard : Fintype.card (Fin n⊕Fin n)=2*n := by simp; omega
  exact (perturbacion_clase_dos hn hcard V W ha hδ hV hW hD).trans_eq (by ring)

/-- La corrección conectada completa del logaritmo cambia en O(n⁻⁵ᐟ²) en
media, incluso cuando cada rectángulo elige un punto distinto de la ventana. -/
theorem reemplazo_segundo_wick_fisico {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ n0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n m : ℕ, n0≤n → 1 ≤ m → (m:ℝ)≤c*n →
      ∀ s : Rect m n→ℝ, (∀ R, |s R-1|≤ventanaResidualDos) →
      mediaRect (fun R => if EsBueno c R.val then
        |segundoWickFisico (Normalizada R.val) (s R)-
          segundoBloqueWick (nucleoPrincipal (Centrada R.val) (s R) (-(s R)^2*Razon m n/n))|
        else 0)≤C/(n:ℝ)^((5:ℝ)/2) := by
  apply reemplazo_funcional hc0 hc (fun _ v => segundoBloqueWick v)
  intro a ha
  obtain ⟨k,hk,h⟩ := perturbacion_segundo_bloque ha
  refine ⟨k,hk,?_⟩
  intro m n hn V W δ hδ hV hW hD
  exact h hn (by simp; omega) V W hδ hV hW hD

end Erdos725.Articulo2
