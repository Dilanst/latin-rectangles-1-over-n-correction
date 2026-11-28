import Erdos725Articulo2.MomentoSexto
import Mathlib.Analysis.MeanInequalities

open Finset Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2

private theorem sexta_traslada (x d : ℝ) : (x-d)^6 ≤ 64*(x^6+d^6) := by
  let a := max |x| |d|
  have ha : 0≤a := (abs_nonneg x).trans (le_max_left ..)
  have hh : |x-d| ≤ 2*a := (abs_sub x d).trans (by dsimp [a]; linarith [le_max_left |x| |d|,le_max_right |x| |d|])
  have h := pow_le_pow_left₀ (abs_nonneg _) hh 6
  rw [Even.pow_abs (by decide : Even 6),mul_pow] at h
  have ham : a^6 ≤ x^6+d^6 := by
    rcases le_total |x| |d| with h | h
    · dsimp [a]; rw [max_eq_right h,Even.pow_abs (by decide : Even 6)]
      linarith [show 0≤x^6 by positivity]
    · dsimp [a]; rw [max_eq_left h,Even.pow_abs (by decide : Even 6)]
      linarith [show 0≤d^6 by positivity]
  norm_num at h
  linarith

theorem sexto_trasladado_codigo_F2 {m n : ℕ} (i j : Fin n) (hij : i ≠ j) (hm : 1 ≤ m) (hn : m<n) :
    mediaLat m n (fun R => ((Codigo R i j : ℝ)-(m:ℝ)^2/n)^6) ≤ 832*(n:ℝ)^3 := by
  have hN : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hM : 1≤(m:ℝ) := by exact_mod_cast hm
  have hMN : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1≤n by omega)
  let a := (m:ℝ)*((m:ℝ)-1)/((n:ℝ)-1)
  let d := (m:ℝ)*((n:ℝ)-m)/(n*((n:ℝ)-1))
  have hd : 0≤d := div_nonneg (by positivity [show 0≤(n:ℝ)-m by linarith]) (by positivity [sub_pos.mpr hN])
  have hd1 : d≤1 := by
    apply (div_le_one (mul_pos (by linarith) (sub_pos.mpr hN))).mpr
    calc
      _ ≤ ((n:ℝ)-1)*n := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      _ = _ := mul_comm _ _
  have hd6 := pow_le_pow_left₀ hd hd1 6
  have ht : a+d = (m:ℝ)^2/n := by dsimp [a,d]; field_simp [(sub_pos.mpr hN).ne']; ring
  let z := fun R : Fin m → Equiv.Perm (Fin n) => (Codigo R i j:ℝ)-a
  have hpt (R : Fin m → Equiv.Perm (Fin n)) :
      ((Codigo R i j : ℝ)-(m:ℝ)^2/n)^6 ≤ 64*(z R)^6+64 := by
    rw [← ht,← sub_sub]
    exact (sexta_traslada _ _).trans (by dsimp [z]; nlinarith)
  have hh : mediaLat m n (fun R => ((Codigo R i j:ℝ)-(m:ℝ)^2/n)^6) ≤
      mediaLat m n (fun R => 64*(z R)^6+64) := by
    unfold mediaLat; gcongr; exact hpt _
  have hid : mediaLat m n (fun R => 64*(z R)^6+64) =
      64*mediaLat m n (fun R => (z R)^6)+64 := by
    rw [media_subtipo,media_subtipo]
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [show (Lat m n).card=L m n by rfl]
    have hl : (L m n:ℝ) ≠ 0 := by exact_mod_cast (L_pos _ _ hn.le).ne'
    field_simp
  rw [hid] at hh
  have hz : mediaLat m n (fun R => (z R)^6) ≤ 12*(n:ℝ)^3 := sexto_codigo_uniforme i j hij hm hn
  have hpow := pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) hN.le 3
  linarith

theorem tercero_energia_F2 {m n : ℕ} (hm : 1 ≤ m) (hn : m<n) :
    mediaLat m n (fun R => (Energia R)^3) ≤ 832*(n:ℝ)^9 := by
  let I : Finset (Σ _ : Fin n, Fin n) := univ.sigma (fun i => univ.erase i)
  let Z := fun (j : Σ _ : Fin n, Fin n) (R : Fin m → Equiv.Perm (Fin n)) =>
    (Codigo R j.1 j.2 : ℝ) - (m:ℝ)^2/n
  have hcard : (I.card:ℝ) ≤ (n:ℝ)^2 := by
    have h : I.card ≤ n*n := by simpa using card_le_univ I
    exact_mod_cast (show I.card≤n^2 by simpa [sq] using h)
  have hp (R : Fin m → Equiv.Perm (Fin n)) :
      (Energia R)^3 ≤ ((I.card:ℝ)^2) * (∑ j ∈ I, (Z j R)^6) := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg I (f:=fun j => (Z j R)^2) (p:=3)
      (by norm_num) (fun j _ => sq_nonneg _)
    norm_num [← pow_mul] at h
    change (∑ i, ∑ j ∈ univ.erase i, _)^3 ≤ _
    simpa only [I,sum_sigma,Z] using h
  have h1 : mediaLat m n (fun R => (Energia R)^3) ≤
      mediaLat m n (fun R => (I.card:ℝ)^2*∑ j ∈ I, (Z j R)^6) := by
    unfold mediaLat; gcongr; exact hp _
  have hsum : mediaLat m n (fun R => (I.card:ℝ)^2*∑ j ∈ I, (Z j R)^6) =
      (I.card:ℝ)^2*∑ j ∈ I, mediaLat m n (fun R => (Z j R)^6) := by
    unfold mediaLat; rw [← mul_sum, sum_comm]; simp only [sum_div,mul_div_assoc]
  have h2 : (∑ j ∈ I, mediaLat m n (fun R => (Z j R)^6)) ≤ (I.card:ℝ)*(832*(n:ℝ)^3) :=
    (sum_le_sum fun j hj => sexto_trasladado_codigo_F2 j.1 j.2 (ne_of_mem_erase (mem_sigma.mp hj).2).symm hm hn).trans_eq
      (by simp only [sum_const,nsmul_eq_mul]; rfl)
  rw [hsum] at h1
  calc
    _ ≤ _ := h1
    _ ≤ (I.card:ℝ)^2*((I.card:ℝ)*(832*(n:ℝ)^3)) := by gcongr
    _ ≤ ((n:ℝ)^2)^2*((n:ℝ)^2*(832*(n:ℝ)^3)) := by gcongr
    _ = _ := by ring


/-- Tercer momento de ε bajo la ley completa, con cota uniforme O(n⁻³). -/
theorem tercero_epsilon_F2 {m n : ℕ} (hm : 1 ≤ m) (hn : m<n) {c : ℝ} (hc : c<1) (hmc : (m:ℝ)≤c*n) :
    mediaLat m n (fun R => (((Centrada R)ᵀ*Centrada R)^2).trace^3) ≤
      (4*(c/(1-c))^6+3328/(1-c)^12)/(n:ℝ)^3 := by
  let d := (n:ℝ)-m
  let g := (m:ℝ)/d
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hn)
  have hc1 := sub_pos.mpr hc
  have hdn : (1-c)*(n:ℝ)≤d := by dsimp [d]; linarith
  have hg0 : 0≤g := div_nonneg (Nat.cast_nonneg _) hd.le
  have hg : g≤c/(1-c) := (div_le_div_iff₀ hd hc1).mpr (by dsimp only [d] at *; linarith)
  have point (R : ↥(Lat m n)) : (((Centrada R.val)ᵀ*Centrada R.val)^2).trace^3 ≤
      4*g^6/(n:ℝ)^3+(4/d^12)*(Energia R.val)^3 := by
    rw [traza_gram_cuadrado (mem_filter.mp R.property).2 hn]
    change (g^2/n+Energia R.val/d^4)^3 ≤ _
    let u := g^2/n
    let v := Energia R.val/d^4
    have hu : 0≤u := by dsimp [u]; positivity
    have hv : 0≤v := div_nonneg (by unfold Energia; positivity) (by positivity)
    have hh : (u+v)^3 ≤ 4*(u^3+v^3) := by
      nlinarith only [mul_nonneg (add_nonneg hu hv) (sq_nonneg (u-v))]
    exact hh.trans_eq (by dsimp only [u,v]; field_simp)
  rw [media_subtipo]
  have h1 := div_le_div_of_nonneg_right (sum_le_sum (s:=Finset.univ) fun (R:↥(Lat m n)) _ => point R) (Nat.cast_nonneg (α:=ℝ) (L m n))
  have hL : (L m n:ℝ) ≠ 0 := by exact_mod_cast (L_pos _ _ hn.le).ne'
  have hid : (∑ R : ↥(Lat m n), (4*g^6/(n:ℝ)^3+(4/d^12)*(Energia R.val)^3))/(L m n:ℝ)=
      4*g^6/(n:ℝ)^3+(4/d^12)*mediaLat m n (fun R => (Energia R)^3) := by
    rw [media_subtipo,sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
      show #(Lat m n)=L m n by rfl,← mul_sum]
    field_simp
  apply h1.trans; rw [hid]
  calc
    _ ≤ 4*(c/(1-c))^6/(n:ℝ)^3 + (4/((1-c)*n)^12)*(832*(n:ℝ)^9) := by
      gcongr
      · unfold mediaLat Energia; positivity
      · exact tercero_energia_F2 hm hn
    _ = _ := by field_simp; ring

end Erdos725.Articulo2
