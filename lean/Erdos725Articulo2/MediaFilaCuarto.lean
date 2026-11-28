import Erdos725Articulo2.TrazaCubicaUniforme
import Erdos725Articulo2.RestoEspectral
import Erdos725Articulo1.ResultadosFinales

open Finset Matrix Erdos725.Articulo1
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

/- Las estimaciones exteriores y de la exponencial retoman FilaLineal y ErrorFilaLineal de I. -/
private theorem base_f0 {t c : ℝ} (ht : 0 ≤ t) (htc : t ≤ c) (hc : c < 1) :
    -f0 t ≤ 1/(1-c)^2 := by
  have ht1 : 0 < 1-t := by linarith
  have hc1 : 0 < 1-c := by linarith
  have hsq : (1-c)^2 ≤ (1-t)^2 := pow_le_pow_left₀ hc1.le (by linarith) 2
  have ht' : t*(1+t) ≤ 2 := by nlinarith [mul_nonneg ht ht1.le]
  unfold f0
  rw [neg_mul, neg_div, neg_neg]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg (1-c)), sq_nonneg (1-t)]

private theorem error_exterior {m n : ℕ} {σ : Fin m → Equiv.Perm (Fin n)} (hB : HipBregman)
    {c : ℝ} (hc : c < 1) (hmN : (m:ℝ) ≤ c*n) (hm : m<n) (hσ : EsLatino σ) :
    let M := 1/(1-c)
    let T := 1/(1-c)^2
    let e := (((Centrada σ)ᵀ*Centrada σ)^2).trace
    |Real.exp (Yfila σ-f0 ((m:ℝ)/n)/n)-1-e/4| ≤
      (Real.exp (M+T)+1+M^3/4)*(n:ℝ)^(M/2) := by
  let M := 1/(1-c)
  let T := 1/(1-c)^2
  let e := (((Centrada σ)ᵀ*Centrada σ)^2).trace
  have hM : 0 < M := one_div_pos.mpr (sub_pos.mpr hc)
  have hT : 0 ≤ T := one_div_nonneg.mpr (sq_nonneg _)
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hE : e ≤ M^3 := traza_cuadrada_cota_global hc hmN hm hσ
  have he : 0 ≤ e := (by positivity : 0 ≤ ‖Centrada σ‖^4).trans (norma_cuarta_le_traza _)
  have hf := base_f0 (by positivity : 0 ≤ (m:ℝ)/n) ((div_le_iff₀ hn0).mpr hmN) hc
  have hf' : -(f0 ((m:ℝ)/n)/n) ≤ T := by
    rw [← neg_div]
    exact (div_le_div_of_nonneg_right hf hn0.le).trans (div_le_self hT hn)
  have hp : Real.exp (Yfila σ-f0 ((m:ℝ)/n)/n) ≤ Real.exp (M+T)*(n:ℝ)^(M/2) := by
    rw [Real.rpow_def_of_pos hn0,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [Yfila_le_bregman hB hc hmN hm hσ])
  have hpow : 1 ≤ (n:ℝ)^(M/2) := Real.one_le_rpow hn (by positivity)
  change _ ≤ (Real.exp (M+T)+1+M^3/4)*(n:ℝ)^(M/2)
  change |Real.exp _ -1-e/4| ≤ _
  have hadd := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 1+M^3/4 by positivity)
  have hpp := mul_nonneg (Real.exp_pos (M+T)).le (zero_le_one.trans hpow)
  have hp0 := Real.exp_pos (Yfila σ-f0 ((m:ℝ)/n)/n)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem exp_lipschitz {x y k : ℝ} (hx : x ≤ k) (hy : y ≤ k) :
    |Real.exp x - Real.exp y| ≤ Real.exp k * |x-y| := by
  have paso (a b : ℝ) (hab : a ≤ b) (hb : b ≤ k) : Real.exp b - Real.exp a ≤ Real.exp k*(b-a) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
    rw [← Real.exp_add, add_sub_cancel] at h
    exact (by linarith : Real.exp b - Real.exp a ≤ Real.exp b*(b-a)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr hab))
  rcases le_total x y with hh | hh
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hh)), abs_of_nonpos (sub_nonpos.mpr hh)]
    simpa only [neg_sub] using paso x y hh hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hh)), abs_of_nonneg (sub_nonneg.mpr hh)]
    exact paso y x hh hx



private theorem exp_con_traza {N η e t K : ℝ} (hn : 1≤N) (he : 0≤e) (he1 : e≤1/2)
    (ht : 0≤t) (ht1 : t≤1) (hK : 1≤K) (hh : |η-e/4|≤K*(t+e/N+1/N^2)) :
    |Real.exp η-1-e/4| ≤ (2*K*Real.exp (1+3*K)+1)*(t+e^2+1/N^2) := by
  have hn0 : 0<N := by linarith
  have hN1 : 1/N^2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hn)
  have hη : η ≤ 1+3*K := by
    have u := (le_abs_self (η-e/4)).trans hh
    have h := mul_le_mul_of_nonneg_left (show t+e/N+1/N^2≤3 by linarith [div_le_self he hn]) (by linarith : 0≤K)
    linarith
  have hlin : e/N ≤ e^2+1/N^2 := by
    field_simp
    nlinarith [sq_nonneg (e*N-1),mul_nonneg he hn0.le]
  have hsum : t+e/N+1/N^2 ≤ 2*(t+e^2+1/N^2) := by linarith [sq_nonneg e]
  have htay := Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg (by positivity)]; linarith : |e/4|≤1)
  have hlip := exp_lipschitz hη (by linarith : e/4≤1+3*K)
  have hpoint : |Real.exp η-1-e/4| ≤ |Real.exp η-Real.exp (e/4)|+|Real.exp (e/4)-1-e/4| := by
    simpa only [sub_add_eq_sub_sub] using
      (abs_sub_le (Real.exp η) (Real.exp (e/4)) (1+e/4))
  calc
    _ ≤ _ := hpoint
    _ ≤ Real.exp (1+3*K)*(K*(2*(t+e^2+1/N^2)))+(e/4)^2 := by
      exact add_le_add (hlip.trans (mul_le_mul_of_nonneg_left
        (hh.trans (mul_le_mul_of_nonneg_left hsum (by linarith))) (Real.exp_pos _).le)) htay
    _ ≤ _ := by nlinarith [sq_nonneg e,show 0≤1/N^2 by positivity]

theorem traza_cuatro_le_tres {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ‖A‖<1) :
    let B := Aᵀ*A
    0 ≤ (B^3).trace ∧ (B^4).trace ≤ (B^3).trace ∧ (B^3).trace ≤ (B^2).trace := by
  let H := (gram_semidefinida A).isHermitian
  let x := H.eigenvalues
  have hnorm : ‖A‖^2<1 := by nlinarith [mul_pos (sub_pos.mpr h) (by positivity : 0<1+‖A‖)]
  have hlt (i) : x i<1 := (espectro_gram A i).2.trans_lt hnorm
  have ht (p : ℕ) : ((Aᵀ*A)^p).trace=∑ i,x i^p := by
    simpa only [pow_zero,mul_one,one_mul] using traza_potencias_resolvente H hlt p 0
  dsimp only
  rw [ht,ht,ht]
  exact ⟨sum_nonneg fun i _ => pow_nonneg (espectro_gram A i).1 _, sum_le_sum fun i _ =>
    pow_le_pow_of_le_one (espectro_gram A i).1 (hlt i).le (by decide), sum_le_sum fun i _ =>
    pow_le_pow_of_le_one (espectro_gram A i).1 (hlt i).le (by decide)⟩

private theorem media_resto_cuarto {m n : ℕ} (hm : m≤n)
    {e t F : (Fin m → Equiv.Perm (Fin n)) → ℝ}
    (G : (Fin m → Equiv.Perm (Fin n)) → Prop) [DecidablePred G] {K J D T P : ℝ}
    (hK : 0≤K) (hJ : 0≤J) (ht : ∀ R ∈ Lat m n, 0≤t R)
    (hg : ∀ R ∈ Lat m n, G R → |F R-1-e R/4| ≤ K*(t R+(e R)^2+1/(n:ℝ)^2))
    (hb : ∀ R ∈ Lat m n, ¬ G R → |F R-1-e R/4| ≤ J)
    (hE : mediaLat m n (fun R => (e R)^2) ≤ D/(n:ℝ)^2)
    (hT : mediaLat m n t ≤ T/(n:ℝ)^2) (hP : mediaLat m n (fun R => if G R then 0 else 1) ≤ P) :
    |mediaLat m n F-1-mediaLat m n e/4| ≤ K*(T+D+1)/(n:ℝ)^2+J*P := by
  let a := fun R => F R-1-(1/4)*e R
  have hpoint (R) (hR : R∈Lat m n) : |a R| ≤ K*(t R+(e R)^2+1/(n:ℝ)^2)+J*(if G R then 0 else 1) := by
    by_cases hh : G R
    · simpa [a,hh,div_eq_mul_inv,mul_comm] using hg R hR hh
    · rw [if_neg hh,mul_one]
      have hh' : |a R| ≤ J := by simpa [a,div_eq_mul_inv,mul_comm] using hb R hR hh
      exact hh'.trans (le_add_of_nonneg_left (by have := ht R hR; positivity))
  have hmean : |mediaLat m n a| ≤ mediaLat m n (fun R => |a R|) := by
    simp only [mediaLat,abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  have hproject := hmean.trans (FilaLineal.media_mono hpoint)
  simp only [a,FilaLineal.media_restar,FilaLineal.media_constante hm,FilaLineal.media_multiplicar,
    FilaLineal.media_sumar] at hproject
  rw [show mediaLat m n e/4=(1/4)*mediaLat m n e by ring]
  apply hproject.trans
  calc
    _ ≤ K*(T/(n:ℝ)^2+D/(n:ℝ)^2+1/(n:ℝ)^2)+J*P :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hT hE) le_rfl) hK)
        (mul_le_mul_of_nonneg_left hP hJ)
    _ = _ := by ring

/-- En la ley uniforme, la primera corrección exponencial tiene resto O(n⁻²)
una vez conocida la cota cúbica [fila.tex:10–35]. -/
theorem media_exp_cuarto_F2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ) ≤ c*n →
      |mediaLat m n (fun R => Real.exp (Yfila R-f0 ((m:ℝ)/n)/n))-1-
        mediaLat m n (fun R => (((Centrada R)ᵀ*Centrada R)^2).trace)/4| ≤ C/(n:ℝ)^2 := by
  let M := 1/(1-c)
  let s := (2:ℝ)^(-(4:ℝ)⁻¹)
  let g := c/(1-c)
  let A := CoefResidual.majC3 s g (g^2+2*g^3/(1-c))
  let J := Real.exp (M+1/(1-c)^2)+1+M^3/4
  let D := 2*c^4/(1-c)^4+18/(1-c)^8
  have hc1 := sub_pos.mpr hc
  have hM : 1≤M := (le_div_iff₀ hc1).mpr (by linarith)
  have hs : s<1 := by dsimp [s]; linarith [brecha_codegrado_numerica]
  have hs0 : 0<s := by positivity
  let Γ := 1/(1-s^2)
  have hs2 : 0<1-s^2 := by nlinarith [mul_pos (sub_pos.mpr hs) (by positivity : 0<1+s)]
  have hΓ : 0≤Γ := (one_div_pos.mpr hs2).le
  obtain ⟨nL,CE,hCE⟩ := factorizacion_fila lestrella hM (sub_pos.mpr hs) (by linarith : 1-s≤1)
  let K := 2+Γ+|A|+|CE|
  have hK : 1≤K := by dsimp [K]; linarith [abs_nonneg A,abs_nonneg CE]
  let U := 2*K*Real.exp (1+3*K)+1
  have hU : 0≤U := by dsimp [U]; positivity
  have hJ : 0≤J := by dsimp [J]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  obtain ⟨n3,T,hT,cub⟩ := traza_cubica_uniforme_F2 hc0 hc
  obtain ⟨nT,tail⟩ := cola_polinomio_exponencial
    (by dsimp [radioBueno]; positivity : 0<2*(radioBueno c)^2) J (M/2+2)
  refine ⟨max 1 (max n3 (max nL (max nT ⌈40/(1-c)^2⌉₊))),U*(T+D+1)+1,by positivity,?_⟩
  intro n m hN hm hmc
  have hn : 1≤n := by omega
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos hc1 hn0] : c*n < (n:ℝ))
  have hsize : 40/(1-c)^2 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈40/(1-c)^2⌉₊≤n by omega))
  let e := fun R : Fin m → Equiv.Perm (Fin n) => (((Centrada R)ᵀ*Centrada R)^2).trace
  let t := fun R : Fin m → Equiv.Perm (Fin n) => (((Centrada R)ᵀ*Centrada R)^3).trace
  let F := fun R : Fin m → Equiv.Perm (Fin n) => Real.exp (Yfila R-f0 ((m:ℝ)/n)/n)
  have ht0 (R) : 0≤t R := ((gram_semidefinida (Centrada R)).pow 3).trace_nonneg
  have hgood (R) (hR : R∈Lat m n) (hb : EsBueno c R) : |F R-1-e R/4|≤U*(t R+(e R)^2+1/(n:ℝ)^2) := by
    have hlat := (mem_filter.mp hR).2
    obtain ⟨_,hρ,he1⟩ := clase_de_bueno hc hsize hmc hlat hb
    have hρ' : ‖Centrada R‖≤s := hρ
    have ht : 1/(1-(m:ℝ)/n) ≤ M := one_div_le_one_div_of_le hc1 (by linarith [(div_le_iff₀ hn0).mpr hmc])
    obtain ⟨r,hy,hr⟩ := hCE n m (by omega) hmn R hlat ht (by linarith)
    have he0 : 0≤e R := ((gram_semidefinida (Centrada R)).pow 2).trace_nonneg
    have he' : e R≤1/2 := he1
    have hcoef := CoefResidual.cota_coeficiente hlat hmn (hρ'.trans_lt hs)
    have hconst := CoefResidual.cota_uniforme_C3 hmn hc hmc hs hρ'
    have hf : |fe (Normalizada R)-f0 ((m:ℝ)/n)| ≤ A*e R := hcoef.trans (mul_le_mul_of_nonneg_right hconst he0)
    obtain ⟨_,h4,h3⟩ := traza_cuatro_le_tres (Centrada R) (hρ'.trans_lt hs)
    obtain ⟨hz,hu⟩ := desarrollo_W_por_espectro R (hρ'.trans_lt hs)
    have hsρ := pow_le_pow_left₀ (norm_nonneg _) hρ' 2
    have h33 : 0≤t R := ht0 R
    have hW : |Wfila R-e R/4| ≤ (1+Γ)*t R := by
      rw [abs_of_nonneg (by dsimp [e,t] at *; linarith : 0≤Wfila R-e R/4)]
      have hfrac : ((((Centrada R)ᵀ*Centrada R)^4).trace)/(8*(1-‖Centrada R‖^2)) ≤ t R/(1-s^2) :=
        div_le_div₀ h33 h4 hs2 (by linarith)
      dsimp only [e,t,Γ] at *
      have newbound := hu.trans hfrac
      simp only [div_eq_mul_inv] at newbound ⊢
      nlinarith only [newbound,h33]
    apply exp_con_traza hn1 he0 he' h33 (h3.trans (he'.trans (by norm_num))) hK
    have hη : Yfila R-f0 ((m:ℝ)/n)/n-e R/4 =
        Wfila R-e R/4+(fe (Normalizada R)-f0 ((m:ℝ)/n))/n+r := by rw [hy]; ring
    rw [hη]
    apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
    rw [abs_div,abs_of_pos hn0]
    have hb' := add_le_add (add_le_add hW (div_le_div_of_nonneg_right hf hn0.le)) hr
    apply hb'.trans
    have hKt : 1+Γ≤K := by dsimp [K]; linarith [abs_nonneg A,abs_nonneg CE]
    have hKa : A≤K := by dsimp [K]; linarith [le_abs_self A,abs_nonneg CE]
    have hKr : CE≤K := by dsimp [K]; linarith [le_abs_self CE,abs_nonneg A]
    calc
      _ ≤ K*t R+K*e R/n+K/(n:ℝ)^2 := by gcongr
      _ = _ := by ring
  have hJp : 0 ≤ J*(n:ℝ)^(M/2) := by positivity
  have hbad (R) (hR : R∈Lat m n) (_ : ¬ EsBueno c R) : |F R-1-e R/4| ≤ J*(n:ℝ)^(M/2) :=
    error_exterior bregman hc hmc hmn (mem_filter.mp hR).2
  have hcub := (le_abs_self _).trans (cub n m (by omega) hm hmc)
  have hb := media_resto_cuarto hmn.le (EsBueno c) hU hJp (fun R _ => ht0 R) hgood hbad
    (segundo_epsilon_uniforme hm hmn c hc hmc) hcub (prob_no_bueno hc hsize hm hmc)
  have hsmall : (J*(n:ℝ)^(M/2))*((n:ℝ)^2*Real.exp (-2*(radioBueno c)^2*n)) ≤ 1/(n:ℝ)^2 := by
    have hh := tail n (by omega)
    rw [Real.rpow_add hn0] at hh
    norm_num only [Real.rpow_two] at hh
    convert hh using 1
    ring_nf
  exact hb.trans ((add_le_add le_rfl hsmall).trans_eq (by ring))

end Erdos725.Articulo2
