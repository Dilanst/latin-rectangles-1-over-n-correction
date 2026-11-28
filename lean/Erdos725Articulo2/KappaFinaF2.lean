import Erdos725Articulo2.MediasBloquesGreenF2
import Erdos725Articulo2.VarianzaAncho

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2


private theorem suma_cotas_kappa {n d s M A B E J D Q Z T : ℝ}
    (hn0 : 0<n) (hd : 0<d) (hs0 : 0<s) (hs1 : 1≤s) (hs2 : s^2=n) (hsn : s≤n)
    (hA : 0≤A) (hM0 : 0≤M) (hB : 0≤B) (hZ0 : 0≤Z) (hdN : n≤M*d)
    (h : E ≤ A/n^2+2/(n*d)+J+(n/d^2)*D+(2*s/d)*Q+(2/(n*d))*(Z+2)+2*T)
    (hJ : J≤B/(n*s)) (hD : D≤B/s) (hQ : Q≤B/n) (hZ : Z≤s) (hmT : T≤1/n^2) :
    E ≤ (A+2*M+B+M^2*B+2*M*B+6*M+2)/(n*s) := by
  have hi : 1/d ≤ M/n := (div_le_div_iff₀ hd hn0).mpr (by linarith)
  have hE : 1/n^2 ≤ 1/(n*s) := one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hsn hn0.le])
  let u := 1/(n*s)
  have hterm1 : A/n^2 ≤ A*u := by dsimp [u]; simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hE hA
  have hterm2 : 2/(n*d) ≤ (2*M)*u := calc
    _ = (2/n)*(1/d) := by ring_nf
    _ ≤ (2/n)*(M/n) := by gcongr
    _ = (2*M)*(1/n^2) := by ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)
  have htermD : (n/d^2)*D ≤ (M^2*B)*u := calc
    _ ≤ n*(1/d)^2*(B/s) := by rw [_root_.one_div_pow,show n*(1/d^2)=n/d^2 by ring_nf]; gcongr
    _ ≤ n*(M/n)^2*(B/s) := by gcongr
    _ = _ := by dsimp [u]; field_simp
  have htermQ : (2*s/d)*Q ≤ (2*M*B)*u := calc
    _ ≤ (2*s)*(1/d)*(B/n) := by rw [show (2*s)*(1/d)=2*s/d by ring_nf]; gcongr
    _ ≤ (2*s)*(M/n)*(B/n) := by gcongr
    _ = _ := by dsimp [u]; field_simp; rw [← hs2]; ring_nf
  have htermZ : (2/(n*d))*(Z+2) ≤ (6*M)*u := calc
    _ = (2/n)*(1/d)*(Z+2) := by ring_nf
    _ ≤ (2/n)*(M/n)*(3*s) := mul_le_mul (by gcongr) (by linarith)
      (by positivity) (by positivity)
    _ = _ := by dsimp [u]; field_simp; rw [← hs2]; ring_nf
  have htermT : 2*T ≤ 2*u := by linarith [hmT.trans hE]
  have hJ' : J ≤ B*u := by dsimp [u]; simpa only [div_eq_mul_inv,one_mul] using hJ
  change _ ≤ (A+2*M+B+M^2*B+2*M*B+6*M+2)/(n*s)
  rw [div_eq_mul_inv]
  rw [← one_div (n*s)]
  change E ≤ (A+2*M+B+M^2*B+2*M*B+6*M+2)*u
  linarith only [h,hJ',hterm1,hterm2,htermD,htermQ,htermZ,htermT]

set_option maxHeartbeats 650000 in
/-- La covarianza de los dos indicadores de la fila repuesta conserva el coeficiente −τ²/n. -/
theorem media_kappa_fina_F2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
      ∀ (r : Fin (m+1)) (i j : Fin n), i≠j →
      |mediaRect (fun R : Rect (m+1) n => kappa R r i j)+(((m:ℝ)+1)/n)^2/n| ≤ C/((n:ℝ)*Real.sqrt n) := by
  let M := 1/(1-c)
  have hM : 1 ≤ M := (le_div_iff₀ (sub_pos.mpr hc)).mpr (by linarith)
  have hM0 : 0≤M := zero_le_one.trans hM
  obtain ⟨hr0,hr⟩ := radioWard_rangoF2
  obtain ⟨N₁,A,hA,hGreen⟩ := kappa_suma_greenF2 hR0 hM (sub_pos.mpr hr) (by linarith)
  obtain ⟨N₂,B,hB,hblocks⟩ := medias_bloques_greenF2 hc0 hc
  obtain ⟨N₃,h₃⟩ := exists_nat_ge (40/(1-c)^2)
  obtain ⟨N₄,h₄⟩ := exists_nat_ge (3*M)
  have ha : 0 < 2*(radioBueno c)^2 := by dsimp [radioBueno]; have hp := sub_pos.mpr hc; positivity
  obtain ⟨N₅,h₅⟩ := cola_polinomio_exponencial ha 1 2
  refine ⟨N₁+N₂+N₃+N₄+N₅+2,A+2*M+B+M^2*B+2*M*B+6*M+2,by positivity,?_⟩
  intro n m hn hm hmc r i j hij
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  let s := Real.sqrt (n:ℝ)
  have hs1 : 1≤s := Real.one_le_sqrt.mpr hn1
  have hs0 : 0<s := by linarith
  have hs2 : s^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hsn : s ≤ n := by nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hs1)]
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hmn : m+1<n := by exact_mod_cast hmc.trans_lt hcn
  have hm' : m<n := by omega
  let d := (n:ℝ)-m
  let τ := ((m:ℝ)+1)/n
  have ht0 : 0≤τ := by dsimp [τ]; positivity
  have ht1 : τ≤1 := (div_le_one hn0).mpr (by exact_mod_cast hmn.le)
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hm')
  have hdN : (n:ℝ) ≤ M*d := by dsimp [M,d]; rw [one_div,← div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hc)]; linarith
  have hd3 : 3 ≤ n-m := by
    have hh := h₄.trans (show (N₄:ℝ)≤n by exact_mod_cast (show N₄≤n by omega))
    have h : (3:ℝ)≤d := by nlinarith [show 0<M by linarith]
    dsimp only [d] at h
    rw [← Nat.cast_sub hm'.le] at h
    exact_mod_cast h
  have hsize := h₃.trans (show (N₃:ℝ)≤n by exact_mod_cast (show N₃≤n by omega))
  let I (R : Rect (m+1) n) := indicadorBuenoF2 c R
  let T (R : Rect (m+1) n) : ℝ := if EsBueno c R.val then 0 else 1
  let x (R : Rect (m+1) n) := ancho R r i j/d
  let z (R : Rect (m+1) n) := Zbar R i j
  let b (R : Rect (m+1) n) := Centrada (borrar r R)
  let J (R : Rect (m+1) n) := I R*|CoefResidual.Izq (b R) i j|
  let D (R : Rect (m+1) n) := I R*normaFrobKappaF2 (CoefResidual.Der (b R))
  let Q (R : Rect (m+1) n) := I R*normaFrobKappaF2 (CoefResidual.Q (b R))
  have hpoint (R : Rect (m+1) n) : |kappa R r i j+τ^2/n| ≤
      (A/(n:ℝ)^2+2/(n*d)) + J R + (n/d^2)*D R + (2*s/d)*Q R +
      (2/(n*d))*(|z R|+2) + 2*T R := by
    obtain ⟨hw0,hwd⟩ := ancho_rango R r i j hm'.le
    have hx0 : 0≤x R := div_nonneg hw0 hd.le
    have hx1 : x R≤1 := (div_le_one hd).mpr hwd
    by_cases hb : EsBueno c R.val
    · obtain ⟨hcl,_,_,_⟩ := control_green_borradoF2 hc hsize hm' hmc R hb r
      let g := sumaGreenFilaF2 (borrar r R) i j/d^2
      have hkg : |kappa R r i j+g| ≤ A/(n:ℝ)^2 := hGreen n m (by omega) hm' R r hcl i j hij
      have hgx := green_kappa_por_bloquesF2 R r hij (sub_pos.mpr hr) hd3 hcl
      change |g-(x R)^2/n| ≤ 2/(n*d)+|CoefResidual.Izq (b R) i j|+
        (n/d^2)*normaFrobKappaF2 (CoefResidual.Der (b R))+
        (2*s/d)*normaFrobKappaF2 (CoefResidual.Q (b R)) at hgx
      have hdev := ancho_firmado_F2 R r hij hmn
      change |ancho R r i j-d*τ+z R| ≤ 2 at hdev
      have hdx : |x R-τ| ≤ (|z R|+2)/d := by
        rw [show x R-τ=(ancho R r i j-d*τ)/d by dsimp [x]; field_simp,abs_div,abs_of_pos hd]
        apply div_le_div_of_nonneg_right _ hd.le
        have hh := abs_sub (ancho R r i j-d*τ+z R) (z R)
        rw [add_sub_cancel_right] at hh
        linarith
      have hsq : |(x R)^2/n-τ^2/n| ≤ (2/(n*d))*(|z R|+2) := by
        rw [← sub_div,show (x R)^2-τ^2=(x R-τ)*(x R+τ) by ring_nf,abs_div,abs_mul,
          abs_of_pos hn0,abs_of_nonneg (add_nonneg hx0 ht0)]
        exact (div_le_div_of_nonneg_right (mul_le_mul hdx (show x R+τ≤2 by linarith) (by positivity)
          (by positivity)) hn0.le).trans_eq (by ring_nf)
      simp only [J,D,Q,I,indicadorBuenoF2,hb,if_true,one_mul,T,mul_zero,add_zero]
      have ha := abs_sub (kappa R r i j+g) (g-(x R)^2/n)
      have hb' := abs_sub (kappa R r i j+(x R)^2/n) ((x R)^2/n-τ^2/n)
      rw [show kappa R r i j+g-(g-(x R)^2/n)=kappa R r i j+(x R)^2/n by ring_nf] at ha
      rw [show kappa R r i j+(x R)^2/n-((x R)^2/n-τ^2/n)=kappa R r i j+τ^2/n by ring_nf] at hb'
      linarith only [ha,hb',hkg,hgx,hsq]
    · simp only [J,D,Q,I,indicadorBuenoF2,hb,if_false,zero_mul,T,mul_one,mul_zero,add_zero]
      have hk := rango_kappa R r hij
      have ht : τ^2/(n:ℝ) ≤ 1 := (div_le_one hn0).mpr ((pow_le_one₀ ht0 ht1).trans hn1)
      have ht' : 0 ≤ τ^2/(n:ℝ) := by positivity
      have hp : 0 ≤ A/(n:ℝ)^2+2/(n*d)+(2/(n*d))*(|z R|+2) := by positivity
      exact (abs_add_le ..).trans (by rw [abs_of_nonneg ht']; linarith)
  have h := (abs_mediaRect_leF2 _).trans (mediaRect_monoF2 hpoint)
  simp only [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le] at h
  obtain ⟨hJ,hD,hQ⟩ := hblocks n m (by omega) hm hmc r i j hij
  change mediaRect J ≤ B/(n*s) at hJ
  change mediaRect D ≤ B/s at hD
  change mediaRect Q ≤ B/n at hQ
  have hZ : mediaRect (fun R => |z R|) ≤ s := by
    have hh := cuadrado_mediaRect_F2 (fun R => |z R|) hmn.le
    simp only [sq_abs] at hh
    have hnn : 0 ≤ mediaRect (fun R => |z R|) := by unfold mediaRect; positivity
    apply (sq_le_sq₀ hnn hs0.le).mp
    rw [hs2]
    exact hh.trans (segundo_Zbar_F2 i j hij hm hmn)
  have hT := prob_no_bueno hc hsize (show 1 ≤ m+1 by omega) (by exact_mod_cast hmc)
  rw [media_subtipo] at hT
  have hmT : mediaRect T ≤ 1/(n:ℝ)^2 := hT.trans (by simpa only [Real.rpow_two,one_mul,neg_mul] using h₅ n (by omega))
  exact suma_cotas_kappa hn0 hd hs0 hs1 hs2 hsn hA hM0 hB (by unfold mediaRect; positivity) hdN h hJ hD hQ hZ hmT

end Erdos725.Articulo2
