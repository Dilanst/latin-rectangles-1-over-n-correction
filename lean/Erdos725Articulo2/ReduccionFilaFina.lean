import Erdos725Articulo2.LogMediaRestringida
import Erdos725Articulo2.MomentoFilaFina
import Erdos725Articulo2.BPorMedias

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

open private base_f0 from Erdos725Articulo2.MediaFilaCuarto

private theorem log_cerca_uno {x u : ℝ} (h : |x-1|  ≤  u) (hu : u  ≤  1/2) : |Real.log x|  ≤  2*u := by
  have hx : 0<x := by linarith [(abs_le.mp h).1]
  have hx' : 1/2  ≤  x := by linarith [(abs_le.mp h).1]
  have hh := Real.one_sub_inv_le_log_of_pos hx
  have hu' : 0  ≤  u := (abs_nonneg _).trans h
  have hh' : -2*u  ≤  1-x⁻¹ := by
    have hn : 1/x ≤ 1+2*u := (div_le_iff₀ hx).mpr (by
      nlinarith only [(abs_le.mp h).1,mul_nonneg hu' (show 0 ≤ 2*x-1 by linarith)])
    rw [← one_div]; linarith
  exact abs_le.mpr ⟨by linarith only [hh',hh],by linarith [(abs_le.mp h).2,Real.log_le_sub_one_of_pos hx]⟩

private theorem limite_cola_fila {a : ℝ} (ha : 0<a) (K p : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N  ≤  n → K*(n:ℝ)^p*(n:ℝ)^2*Real.exp (-a*n)  ≤  1/((n:ℝ)^2*Real.sqrt n) := by
  obtain ⟨N,hN⟩ := cola_polinomio_exponencial ha K (p+3)
  refine ⟨max N 1,?_⟩
  intro n hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : (0:ℝ)<n := by linarith
  have hle := hN n (by omega)
  rw [Real.rpow_add hp,show (n:ℝ)^(3:ℝ)=(n:ℝ)^3 by exact Real.rpow_natCast _ _] at hle
  have hs : Real.sqrt (n:ℝ)  ≤  n := Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h)]⟩
  apply le_trans _ (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hs (sq_nonneg (n:ℝ))))
  apply (le_div_iff₀ (by positivity)).mpr
  have h' := (le_div_iff₀ (sq_pos_of_pos hp)).mp hle
  linarith only [h']

set_option maxHeartbeats 850000 in
theorem reduccion_exponencial_de_varianza (hV : VarEpsilonFisica) : ReduccionExponencialSegunda := by
  intro c hc0 hc
  obtain ⟨NK,K,hK,hrow⟩ := cota_log_fila_fina hc0 hc
  obtain ⟨NV,V,hV0,hvar⟩ := segundo_log_fila_buena hV hc0 hc
  let M := 1/(1-c)
  have hM : 0<M := one_div_pos.mpr (sub_pos.mpr hc)
  let F := 1/(1-c)^2
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let A := F+1+3*K+M^3
  have hK0 : 0 ≤ K := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let J := Real.exp (2*A)+2+2*A
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let U := J*(A^2)+(Real.exp M+1)*Real.exp A
  have hU : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨NT,tail⟩ := limite_cola_fila (by dsimp [radioBueno]; have := sub_pos.mpr hc; positivity : 0<2*(radioBueno c)^2) U (M/2)
  let C := J*V+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨NP,hP⟩ := exists_nat_ge (2*C)
  refine ⟨max NV (max NK (max NT (max NP (max 1 ⌈40/(1-c)^2⌉₊)))),2*C,by positivity,?_⟩
  intro n m hN hm hmc
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : (0:ℝ)<n := by linarith
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hp] : c*n<(n:ℝ))
  have hsize : 40/(1-c)^2  ≤  (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈40/(1-c)^2⌉₊ ≤ n by omega))
  let x := (m:ℝ)/n
  let e := fun R : Fin m → Equiv.Perm (Fin n) => (((Centrada R)ᵀ*Centrada R)^2).trace
  let q := mediaLat m n e
  let a := f0 x/n+q/4
  let P := (n:ℝ)^2*Real.exp (-2*(radioBueno c)^2*n)
  let den := (n:ℝ)^2*Real.sqrt n
  have hden : 0<den := by dsimp [den]; positivity
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hxc : x ≤ c := (div_le_iff₀ hp).mpr hmc
  have hf : |f0 x/n|  ≤  F := by
    have hneg : f0 x  ≤  0 := by unfold f0; apply div_nonpos_of_nonpos_of_nonneg <;> first | positivity | nlinarith [mul_nonneg hx0 (show 0 ≤ 1+x by positivity)]
    rw [abs_div,abs_of_pos hp,abs_of_nonpos hneg]
    exact (div_le_div_of_nonneg_right (base_f0 hx0 hxc hc) hp.le).trans (div_le_self hF h)
  have he0 (R) : 0 ≤ e R := ((gram_semidefinida (Centrada R)).pow 2).trace_nonneg
  have hq0 : 0 ≤ q := by dsimp [q,mediaLat]; exact div_nonneg (sum_nonneg fun R _ => he0 R) (Nat.cast_nonneg _)
  have hq : q  ≤  M^3 := (FilaLineal.media_mono fun R hR => traza_cuadrada_cota_global hc hmc hmn (mem_filter.mp hR).2).trans_eq
    (FilaLineal.media_constante hmn.le _)
  have ha : |a|  ≤  A := (abs_add_le ..).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ q/4)]; dsimp [A]; linarith)
  have hg (R) (hR : R ∈ Lat m n) (hb : EsBueno c R) : |Yfila R|  ≤  A := by
    obtain ⟨_,hρ,he⟩ := clase_de_bueno hc hsize hmc (mem_filter.mp hR).2 hb
    have ht := (traza_cuatro_le_tres (Centrada R) (hρ.trans_lt (by linarith [brecha_codegrado_numerica]))).2.2
    have hr := hrow n m (by omega) hm hmc R hR hb
    change |Yfila R-f0 x/n-e R/4|  ≤  _ at hr
    have h1 : e R  ≤  1/2 := he
    have hv := div_le_self (he0 R) h
    have hn2 := one_le_pow₀ (n:=2) h
    have hi : 1/(n:ℝ)^2  ≤  1 := (div_le_one (by positivity)).mpr hn2
    have hsum : (((Centrada R)ᵀ*Centrada R)^3).trace + e R/n+1/(n:ℝ)^2  ≤  3 := by change _  ≤  e R at ht; linarith
    have hrr := hr.trans (mul_le_mul_of_nonneg_left hsum hK0)
    dsimp [A]; exact abs_le.mpr ⟨by linarith [(abs_le.mp hrr).1,(abs_le.mp hf).1,he0 R,show 0 ≤ M^3 by positivity],
      by linarith [(abs_le.mp hrr).2,(abs_le.mp hf).2,show 0 ≤ M^3 by positivity]⟩
  let B := Real.exp M*(n:ℝ)^(M/2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb (R) (hR : R ∈ Lat m n) (_ : ¬ EsBueno c R) : Real.exp (Yfila R)  ≤  B := by
    dsimp only [B]; rw [Real.rpow_def_of_pos hp,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hb := Yfila_le_bregman bregman hc hmc hmn (mem_filter.mp hR).2
    change _  ≤  M*(1+Real.log n/2) at hb
    linarith
  have hh := exp_media_restringida (n:=n) (m:=m) hmn.le Yfila (EsBueno c) hA hB hg hb
    (hvar n m (by omega) hm hmc) (prob_no_bueno hc hsize hm hmc)
  let t := promedioBueno (m:=m) (n:=n) c Yfila
  let z := mediaLat m n (fun R => Real.exp (Yfila R-t))
  change |z-1|  ≤  J*(V/den+a^2*P)+(B+1)*Real.exp A*P at hh
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hpow : 1 ≤ (n:ℝ)^(M/2) := Real.one_le_rpow h (by positivity)
  have ha2 : a^2 ≤ A^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have htail : U*(n:ℝ)^(M/2)*P  ≤  1/den := by simpa only [P,den,mul_assoc,neg_mul] using tail n (by omega)
  have haux : J*a^2+(B+1)*Real.exp A  ≤  U*(n:ℝ)^(M/2) := by
    dsimp only [U,B]
    have h1 := mul_le_mul_of_nonneg_left ha2 hJ
    have h2 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ J*A^2+Real.exp A by positivity)
    nlinarith only [h1,h2]
  have hu : |z-1|  ≤  C/den := hh.trans (by
    dsimp only [C]; rw [add_div,mul_div_assoc]; linarith only [htail,mul_le_mul_of_nonneg_right haux hP0])
  have hcden : C/den  ≤  1/2 := by
    apply (div_le_iff₀ hden).mpr
    have hpn : 2*C  ≤  n := hP.trans (by exact_mod_cast (show NP  ≤  n by omega))
    have hss : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.mpr h
    dsimp only [den]
    have h2 : (n:ℝ)  ≤  (n:ℝ)^2 := by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr h)]
    nlinarith only [hpn,h2,mul_le_mul_of_nonneg_left hss (sq_nonneg (n:ℝ))]
  have hlog := log_cerca_uno hu hcden
  have heq : z = Real.exp (-t)*mediaLat m n (fun R => Real.exp (Yfila R)) := by
    dsimp only [z]; simp only [sub_eq_add_neg,Real.exp_add,mul_comm _ (Real.exp (-t)),FilaLineal.media_multiplicar]
  have hzp : 0 < z := by linarith [(abs_le.mp hu).1]
  have hymu : 0 < mediaLat m n (fun R => Real.exp (Yfila R)) := by
    rw [heq] at hzp
    exact pos_of_mul_pos_right hzp (Real.exp_pos _).le
  have ht : t = promedioBueno (m:=m) (n:=n) c Wfila +
      promedioBueno (m:=m) (n:=n) c (fun R => calE (Normalizada R)) := by
    dsimp only [t,promedioBueno,mediaLat]; rw [← add_div,← sum_add_distrib]; congr 1
    apply sum_congr rfl; intro R hR
    by_cases hb : EsBueno c R
    · simp only [if_pos hb]; exact Yfila_eq_W_calE (mem_filter.mp hR).2 hmn
    · simp only [if_neg hb,add_zero]
  rw [heq,Real.log_mul (Real.exp_pos _).ne' hymu.ne',Real.log_exp,ht] at hlog
  rw [show (n:ℝ)^((5:ℝ)/2) = den by dsimp only [den]; rw [show (5:ℝ)/2=2+1/2 by norm_num,
    Real.rpow_add hp,Real.rpow_two,← Real.sqrt_eq_rpow]]
  convert hlog using 1
  · congr 1; ring
  · dsimp only [den]; ring

end Erdos725.Articulo2
