import Erdos725Articulo2.MediaModeloGammaB
import Erdos725Articulo2.RestoEscalarMedioB
import Erdos725Articulo2.E2Estatica

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.CoefResidual Erdos725.Articulo1.VarianzaFila

open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

/-- Desarrollo de una integral en tres parámetros escalares, independiente del rectángulo. -/
def ExpansionEscalarGammaB : Prop :=
  ∀ M : ℝ, 1≤M → ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, N≤n → ∀ g e : ℝ, 0≤g → g≤M → 0≤e → e≤M →
    |Real.log (integralExponenteGamma n ventanaResidualDos (fun t => modeloGammaB n g e ((n:ℝ)/t))) -
      ((-g/6-g^2/3)/n+(g^2/4-g^3/2)/(n:ℝ)^2-e/(2*n:ℝ))| ≤
      C*(1/(n:ℝ)^3+e/(n:ℝ)^2+e^2/(n:ℝ)+(1/(n:ℝ)+e)/(n:ℝ)^((3:ℝ)/2))

/-- Del desarrollo escalar y las contracciones de tres lazos se obtiene el error estático físico absoluto. -/
theorem estatica_desde_modelo_gamma_B (hTres : TresLazosVentanaB polTresLazos) (hSc : ExpansionEscalarGammaB) :
    HipEstaticaSegundo := by
  intro c hc0 hc
  let M := 1/(1-c)
  let Q := 2*c^4/(1-c)^4+18/(1-c)^8
  have hM : 1≤M := (one_le_div (sub_pos.mpr hc)).mpr (by linarith)
  have hQ : 0≤Q := by dsimp [Q]; positivity
  obtain ⟨N,K,hK,hGamma⟩ := media_modelo_gamma_B hTres hc0 hc
  obtain ⟨N',A,hA,hEsc⟩ := hSc (max M (M^3)) (hM.trans (le_max_left ..))
  refine ⟨max 1 (max N N'),K+A*(3*Q+4),by positivity,?_⟩
  intro n m hn hm hmc
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (show c*(n:ℝ)<n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have hd : 0<(n:ℝ)-m := sub_pos.mpr (by exact_mod_cast hmn)
  have ht1 : (m:ℝ)/n<1 := (div_lt_one hn0).mpr (by exact_mod_cast hmn)
  let g := Razon m n
  let τ := (m:ℝ)/n
  have hg0 : 0≤g := div_nonneg (Nat.cast_nonneg _) hd.le
  have hgM : g≤M := (div_le_div_iff₀ hd (sub_pos.mpr hc)).mpr (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hc0.le])
  have hgr : gg τ=g := by dsimp only [τ,gg,g,Razon]; field_simp [hn0.ne',hd.ne']
  have hf : f0 τ= -g/6-g^2/3 := by rw [←hgr]; dsimp only [f0,gg]; field_simp [(sub_pos.mpr ht1).ne']; ring
  let e (R : Fin m→Equiv.Perm (Fin n)) := Eps (Centrada R)
  let T (R : Fin m→Equiv.Perm (Fin n)) := (-g/6-g^2/3)/n+(g^2/4-g^3/2)/(n:ℝ)^2-e R/(2*n)
  let err (R : Rect m n) := 1/(n:ℝ)^3+e R.val/(n:ℝ)^2+(e R.val)^2/(n:ℝ)+(1/(n:ℝ)+e R.val)/(n:ℝ)^((3:ℝ)/2)
  have hpt (R : Rect m n) : (if EsBueno c R.val then |logModeloGammaB R.val-T R.val| else 0)≤A*err R := by
    have hR := (mem_filter.mp R.property).2
    have h0 : 0≤e R.val := (pow_nonneg (norm_nonneg (Centrada R.val)) 4).trans (norma_cuarta_le_traza _)
    by_cases hgood : EsBueno c R.val
    · rw [if_pos hgood]
      have he : e R.val≤M^3 := traza_cuadrada_cota_global hc hmc hmn hR
      exact hEsc n (by omega) g (e R.val) hg0 (hgM.trans (le_max_left ..)) h0 (he.trans (le_max_right ..))
    · rw [if_neg hgood]
      dsimp only [err]; positivity
  have hmed := mediaRect_monoF2 hpt
  rw [mediaRect_escalarF2] at hmed
  have hS := resto_escalar_medio_B hm hmn hc hmc
  have hh : mediaLat m n (fun R => if EsBueno c R then |logModeloGammaB R-T R| else 0)≤
      A*(3*Q+4)/(n:ℝ)^((5:ℝ)/2) := by
    rw [media_subtipo]; exact hmed.trans ((mul_le_mul_of_nonneg_left hS hA).trans_eq (by dsimp [Q]; ring))
  have hfin := (triangular_media_buena_B (fun R => calE (Normalizada R)) logModeloGammaB T).trans
    ((add_le_add (hGamma n m (by omega) hm hmc) hh).trans_eq (by ring : _=(K+A*(3*Q+4))/(n:ℝ)^((5:ℝ)/2)))
  change mediaLat m n (fun R => if EsBueno c R then |calE (Normalizada R)-f0 τ/n-
    ((gg τ)^2/4-(gg τ)^3/2)/(n:ℝ)^2+e R/(2*n)| else 0)≤_
  rw [hgr,hf]
  convert hfin using 3
  split_ifs
  · congr 1; dsimp only [T]; ring
  · rfl

theorem media_eDos_desde_modelo_gamma_B (hTres : TresLazosVentanaB polTresLazos) (hSc : ExpansionEscalarGammaB) :
    HipMediaEDos := media_eDos_de_estatica (estatica_desde_modelo_gamma_B hTres hSc)

end Erdos725.Articulo2

