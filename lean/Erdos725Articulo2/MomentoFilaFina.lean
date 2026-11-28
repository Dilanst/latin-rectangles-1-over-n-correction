import Erdos725Articulo2.VarianzaEspectral
import Erdos725Articulo2.EnergiaSexta
import Erdos725Articulo2.FilaLogCentrada

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

private theorem resto_cuadrado {y e t a N K q : ℝ} (hn : 0<N) (_hK : 0 ≤ K)
    (_he : 0 ≤ e) (_ht : 0 ≤ t) (h3 : t^2  ≤  e^3) (h : |y-a-e/4|  ≤  K*(t+e/N+1/N^2)) :
    (y-(a+q/4))^2  ≤  (e-q)^2 + (6*K^2)*(e^3+(e/N)^2+1/N^4) := by
  let u := y-a-e/4
  have h1 : u^2  ≤  (K*(t+e/N+1/N^2))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : (t+e/N+1/N^2)^2  ≤  3*(t^2+(e/N)^2+(1/N^2)^2) := by
    nlinarith only [sq_nonneg (t-e/N),sq_nonneg (t-1/N^2),sq_nonneg (e/N-1/N^2)]
  rw [mul_pow] at h1
  have h3' : (1/N^2)^2 = 1/N^4 := by field_simp
  have hh := h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg K))
  rw [h3'] at hh
  have hj := mul_le_mul_of_nonneg_left h3 (sq_nonneg K)
  have hh' : (y-(a+q/4))^2  ≤  2*u^2+(e-q)^2 := by
    dsimp only [u]; nlinarith only [sq_nonneg ((y-a-e/4)-(e-q)/4),sq_nonneg (e-q)]
  nlinarith only [hh,hh',hj]

theorem segundo_log_fila_buena (hV : VarEpsilonFisica) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1  ≤  m → (m:ℝ) ≤ c*n →
      let e := fun R : Fin m → Equiv.Perm (Fin n) => (((Centrada R)ᵀ*Centrada R)^2).trace
      let a := f0 ((m:ℝ)/n)/n+mediaLat m n e/4
      mediaLat m n (fun R => if EsBueno c R then (Yfila R-a)^2 else 0)  ≤  C/((n:ℝ)^2*Real.sqrt n) := by
  obtain ⟨NV,V,hV0,hv⟩ := hV c hc0 hc
  obtain ⟨NK,K,hK,hrow⟩ := cota_log_fila_fina hc0 hc
  let H := 4*(c/(1-c))^6+3328/(1-c)^12
  let D := 2*c^4/(1-c)^4+18/(1-c)^8
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let U := 6*K^2
  have hU : 0 ≤ U := by dsimp [U]; positivity
  refine ⟨max 1 (max NV (max NK ⌈40/(1-c)^2⌉₊)),V+U*(H+D+1),by positivity,?_⟩
  intro n m hN hm hmc e a
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have hmn : m<n := by exact_mod_cast (hmc.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0] : c*n<(n:ℝ)))
  have hsize : 40/(1-c)^2  ≤  (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈40/(1-c)^2⌉₊ ≤ n by omega))
  let q := mediaLat m n e
  have hpt (R) (hR : R ∈ Lat m n) : (if EsBueno c R then (Yfila R-a)^2 else 0)  ≤ 
      (e R-q)^2 + U*((e R)^3+(1/(n:ℝ)^2)*(e R)^2+1/(n:ℝ)^4) := by
    have he : 0 ≤ e R := ((gram_semidefinida (Centrada R)).pow 2).trace_nonneg
    by_cases hg : EsBueno c R
    · rw [if_pos hg]
      obtain ⟨_,hρ,_⟩ := clase_de_bueno hc hsize hmc (mem_filter.mp hR).2 hg
      have ht := tres_cuadrado_le_epsilon_cubo (Centrada R) (hρ.trans_lt (by linarith [brecha_codegrado_numerica]))
      have hh := resto_cuadrado (q:=q) hn0 (show 0 ≤ K by linarith) he
        (((gram_semidefinida (Centrada R)).pow 3).trace_nonneg) ht (hrow n m (by omega) hm hmc R hR hg)
      convert hh using 1; ring
    · rw [if_neg hg]; positivity
  have hs := FilaLineal.media_mono hpt
  simp only [FilaLineal.media_sumar,FilaLineal.media_multiplicar,FilaLineal.media_constante hmn.le] at hs
  have he3 : mediaLat m n (fun R => (e R)^3)  ≤  H/(n:ℝ)^3 := tercero_epsilon_F2 hm hmn hc hmc
  have he2 : mediaLat m n (fun R => (e R)^2)  ≤  D/(n:ℝ)^2 := segundo_epsilon_uniforme hm hmn c hc hmc
  have hvar := hv n m (by omega) hm hmc
  change mediaLat m n (fun R => (e R-q)^2)  ≤  V/((n:ℝ)^2*Real.sqrt n) at hvar
  have hroot : Real.sqrt (n:ℝ)  ≤  n := Real.sqrt_le_iff.mpr ⟨hn0.le,by nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn)]⟩
  let den := (n:ℝ)^2*Real.sqrt n
  have hd : 0<den := mul_pos (sq_pos_of_pos hn0) (Real.sqrt_pos.mpr hn0)
  have hd3 : den  ≤  (n:ℝ)^3 := by dsimp [den]; nlinarith only [mul_le_mul_of_nonneg_left hroot (sq_nonneg (n:ℝ))]
  have h34 : (n:ℝ)^3  ≤  (n:ℝ)^4 := pow_le_pow_right₀ hn (by decide)
  have h4 : 1/(n:ℝ)^2*(D/(n:ℝ)^2) = D/(n:ℝ)^4 := by ring
  apply hs.trans
  calc
    _  ≤  V/den+U*(H/(n:ℝ)^3+(1/(n:ℝ)^2)*(D/(n:ℝ)^2)+1/(n:ℝ)^4) := by gcongr
    _  ≤  V/den+U*(H/den+D/den+1/den) := by rw [h4]; gcongr <;> exact hd3.trans h34
    _ = _ := by ring

end Erdos725.Articulo2
