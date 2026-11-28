import Erdos725Articulo2.TrazaCuartaMedia
import Erdos725Articulo2.MediaEpsilonFinaF2
import Erdos725Articulo2.TrazaCincoF2
import Erdos725Articulo2.ReduccionFilaFina

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

open private limite_cola_fila from Erdos725Articulo2.ReduccionFilaFina

private theorem error_espectral_media (hV : VarEpsilonFisica) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ) ≤ c*n →
      let s (r : ℕ) := fun R : Fin m → Equiv.Perm (Fin n) => (((Centrada R)ᵀ*Centrada R)^r).trace
      |promedioBueno (m:=m) (n:=n) c Wfila - mediaLat m n (s 2)/4 - mediaLat m n (s 3)/6|  ≤ 
        C/((n:ℝ)^2*Real.sqrt n) := by
  obtain ⟨NV,V,hV0,hv⟩ := media_traza_cuarta_buena_F2 hV hc0 hc
  let M := 1/(1-c)
  have hM : 0<M := one_div_pos.mpr (sub_pos.mpr hc)
  let s0 := (2:ℝ)^(-(4:ℝ)⁻¹)
  have hs : s0<1 := by dsimp [s0]; linarith [brecha_codegrado_numerica]
  have hs0 : 0<s0 := by positivity
  let Γ := 1/(8*(1-s0^2))
  have hss : 0<1-s0^2 := by nlinarith only [mul_pos (sub_pos.mpr hs) (by positivity : 0<1+s0)]
  have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity
  let J := M^3/4+M^5/6
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  obtain ⟨NT,hT⟩ := limite_cola_fila (by dsimp [radioBueno]; have := sub_pos.mpr hc; positivity : 0<2*(radioBueno c)^2) J 0
  refine ⟨max NV (max NT (max 1 ⌈40/(1-c)^2⌉₊)),Γ*V+1,by positivity,?_⟩
  intro n m hN hm hmc s
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0] : c*n<(n:ℝ))
  have hsize : 40/(1-c)^2  ≤  (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈40/(1-c)^2⌉₊ ≤ n by omega))
  let e (R : Fin m → Equiv.Perm (Fin n)) := (if EsBueno c R then Wfila R else 0)-(1/4)*(s 2 R)-(1/6)*(s 3 R)
  let P (R : Fin m → Equiv.Perm (Fin n)) : ℝ := if EsBueno c R then 0 else 1
  let t (R : Fin m → Equiv.Perm (Fin n)) : ℝ := if EsBueno c R then s 4 R else 0
  have hpt (R) (hR : R ∈ Lat m n) : |e R|  ≤  Γ*t R+J*P R := by
    have hlat := (mem_filter.mp hR).2
    by_cases hg : EsBueno c R
    · have hr : ‖Centrada R‖  ≤  s0 := (clase_de_bueno hc hsize hmc hlat hg).2.1
      obtain ⟨h0,h1⟩ := desarrollo_W_por_espectro R (hr.trans_lt hs)
      have h4 : 0 ≤ s 4 R := ((gram_semidefinida (Centrada R)).pow 4).trace_nonneg
      simp only [e,t,P,if_pos hg,mul_zero,add_zero]
      rw [show Wfila R-(1/4)*(s 2 R)-(1/6)*(s 3 R) = Wfila R-s 2 R/4-s 3 R/6 by ring,abs_of_nonneg h0]
      apply h1.trans
      dsimp only [Γ]; rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left h4 (by positivity)
        (by linarith only [pow_le_pow_left₀ (norm_nonneg _) hr 2])
    · have hr := norma_centrada_le_razon hlat hmn
      have hgM : Razon m n  ≤  M := by
        apply (div_le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hmn)) (sub_pos.mpr hc)).mpr
        have hh := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ n by exact_mod_cast hmn.le) (sub_nonneg.mpr hc.le)
        nlinarith
      have h2 : s 2 R  ≤  M^3 := traza_cuadrada_cota_global hc hmc hmn hlat
      have he0 : 0 ≤ s 2 R := ((gram_semidefinida (Centrada R)).pow 2).trace_nonneg
      have ht0 : 0 ≤ s 3 R := ((gram_semidefinida (Centrada R)).pow 3).trace_nonneg
      have h3 : s 3 R  ≤  M^5 := (traza_cubica_global_F2 _).trans ((mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) (hr.trans hgM) 2) h2 he0 (sq_nonneg _)).trans_eq (by ring))
      simp only [e,t,P,if_neg hg,mul_zero,zero_add,mul_one,J]
      exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ M^3 by positivity,show 0 ≤ M^5 by positivity]⟩
  have hh : |mediaLat m n e|  ≤  mediaLat m n (fun R => |e R|) := by
    simp only [mediaLat,abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  have hu := hh.trans (FilaLineal.media_mono hpt)
  simp only [e,FilaLineal.media_restar,FilaLineal.media_multiplicar,FilaLineal.media_sumar] at hu
  have hP := mul_le_mul_of_nonneg_left (prob_no_bueno hc hsize hm hmc) hJ
  have htail := hT n (by omega)
  simp only [Real.rpow_zero,mul_one] at htail
  have hsmall : J*mediaLat m n P  ≤  1/((n:ℝ)^2*Real.sqrt n) := hP.trans (by simpa only [neg_mul,mul_assoc] using htail)
  have hv' : mediaLat m n t  ≤  _ := hv n m (by omega) hm hmc
  change |promedioBueno c Wfila - (1/4)*mediaLat m n (s 2)-(1/6)*mediaLat m n (s 3)|  ≤  _ at hu
  rw [show mediaLat m n (s 2)/4=(1/4)*mediaLat m n (s 2) by ring,
    show mediaLat m n (s 3)/6=(1/6)*mediaLat m n (s 3) by ring]
  apply hu.trans
  exact (add_le_add (mul_le_mul_of_nonneg_left hv' hΓ) hsmall).trans_eq (by ring)

theorem media_espectral_de_momentos (hR : HipR0) (hV : VarEpsilonFisica) (hT : MediaTrazaCubicaCinco) :
    MediaEspectralSegunda := by
  intro c hc0 hc
  obtain ⟨NA,A,hA,ha⟩ := error_espectral_media hV hc0 hc
  obtain ⟨NE,E,hE,he⟩ := media_epsilon_fina_F2 hR hc0 hc
  obtain ⟨NT,T,hT0,ht⟩ := hT c hc0 hc
  refine ⟨max NA (max NE NT),A+E/4+T/6,by positivity,?_⟩
  intro n m hN hm hmc
  have hn : (0:ℝ)<n := by
    by_contra! hh
    have h0 : n=0 := by exact_mod_cast (le_antisymm hh (Nat.cast_nonneg _))
    simp [h0] at hmc; omega
  let x := (m:ℝ)/n
  let g := gg x
  have hxc : x ≤ c := (div_le_iff₀ hn).mpr hmc
  have hx : 0<1-x := by linarith
  have hgr : Razon m n = g := by
    dsimp only [Razon,g,gg,x]; field_simp
  have hpoly : -(x*(1-5*x+5*x^2)/(1-x)^3)/4+5*g^3/6 = wDos x := by
    dsimp [g,wDos,gg]; field_simp [hx.ne']; ring
  let s (r : ℕ) := mediaLat m n (fun R => (((Centrada R)ᵀ*Centrada R)^r).trace)
  let W := promedioBueno (m:=m) (n:=n) c Wfila
  let d := (n:ℝ)^2*Real.sqrt n
  have hp : (n:ℝ)^((5:ℝ)/2) = d := by
    rw [show (5:ℝ)/2=2+1/2 by norm_num,Real.rpow_add hn,Real.rpow_two,← Real.sqrt_eq_rpow]
  have h1 : |W-s 2/4-s 3/6|  ≤  A/d := ha n m (by omega) hm hmc
  have h2 := he n m (by omega) hm hmc
  have h3 := ht n m (by omega) hm hmc
  change |s 2-2*(Razon m n)^2/n+x*(1-5*x+5*x^2)/((1-x)^3*(n:ℝ)^2)|  ≤  E/d at h2
  change |s 3-5*(Razon m n)^3/(n:ℝ)^2|  ≤  _ at h3
  rw [hgr] at h2; rw [hgr,hp] at h3
  rw [hp]
  change |W-g^2/(2*n)-wDos x/(n:ℝ)^2|  ≤  _
  rw [← hpoly]
  let u := W-s 2/4-s 3/6
  let v := s 2-2*g^2/n+x*(1-5*x+5*x^2)/((1-x)^3*(n:ℝ)^2)
  let z := s 3-5*g^3/(n:ℝ)^2
  have hsum : W-g^2/(2*n)-(-(x*(1-5*x+5*x^2)/(1-x)^3)/4+5*g^3/6)/(n:ℝ)^2 =
      u+v/4+z/6 := by dsimp only [u,v,z]; field_simp [hx.ne',hn.ne']; ring
  rw [hsum]
  apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
  rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<6)]
  exact (add_le_add (add_le_add h1 (div_le_div_of_nonneg_right h2 (by norm_num))) (div_le_div_of_nonneg_right h3 (by norm_num))).trans_eq (by ring)

theorem b_de_momentos_fisicos (hR : HipR0) (hE : HipMediaEDos) (hV : VarEpsilonFisica)
    (hT : MomentoCiclicoPrincipal) : TeoremaB :=
  B_de_dos_medias hE (media_espectral_de_momentos hR hV (traza_cinco_del_momentoF2 hT))
    (reduccion_exponencial_de_varianza hV)

end Erdos725.Articulo2
