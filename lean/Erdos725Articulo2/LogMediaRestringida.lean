import Erdos725Articulo1.ErrorFilaLineal

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

private theorem taylor_exp_compacto {z A : ℝ} (hz : |z| ≤ A) :
    |Real.exp z-1-z| ≤ (Real.exp A+2+A)*z^2 := by
  have hA := (abs_nonneg z).trans hz
  by_cases h : |z| ≤ 1
  · have ht := Real.abs_exp_sub_one_sub_id_le h
    try rw [sq_abs] at ht
    apply ht.trans
    nlinarith only [sq_nonneg z,mul_nonneg (Real.exp_pos A).le (sq_nonneg z),mul_nonneg hA (sq_nonneg z)]
  · have h1 : 1 ≤ z^2 := by
      have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) (le_of_lt (lt_of_not_ge h)) 2
      simpa only [one_pow,sq_abs] using hh
    have ht : |Real.exp z-1-z| ≤ Real.exp A+1+A := by
      apply ((abs_sub ..).trans (add_le_add (abs_sub ..) le_rfl)).trans
      rw [abs_of_pos (Real.exp_pos _),abs_one]
      linarith [Real.exp_le_exp.mpr ((le_abs_self z).trans hz)]
    exact ht.trans (by nlinarith [mul_nonneg (show 0 ≤ Real.exp A+2+A by positivity) (sub_nonneg.mpr h1)])

private theorem abs_mediaLat {m n : ℕ} (f : (Fin m → Equiv.Perm (Fin n)) → ℝ) :
    |mediaLat m n f| ≤ mediaLat m n (fun R => |f R|) := by
  simp only [mediaLat,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- La varianza centrada minimiza la media del cuadrado en la ley de los prefijos. -/
theorem minimo_cuadratico_lat {m n : ℕ} (hm : m ≤ n) (y : (Fin m → Equiv.Perm (Fin n)) → ℝ) (a : ℝ) :
    mediaLat m n (fun R => (y R-mediaLat m n y)^2) ≤ mediaLat m n (fun R => (y R-a)^2) := by
  have hh (s : ℝ) (R) : (y R-s)^2 = (y R)^2 - (2*s)*y R+s^2 := by ring
  simp only [hh,FilaLineal.media_sumar,FilaLineal.media_restar,FilaLineal.media_multiplicar,
    FilaLineal.media_constante hm]
  nlinarith only [sq_nonneg (mediaLat m n y-a)]

/-- Exponenciar una variable acotada sobre G; el coste excepcional conserva su peso verdadero. -/
theorem exp_media_restringida {m n : ℕ} (hm : m ≤ n)
    (y : (Fin m → Equiv.Perm (Fin n)) → ℝ) (G : (Fin m → Equiv.Perm (Fin n)) → Prop) [DecidablePred G]
    {A B a V P : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hg : ∀ R ∈ Lat m n, G R → |y R| ≤ A)
    (hb : ∀ R ∈ Lat m n, ¬ G R → Real.exp (y R) ≤ B)
    (hv : mediaLat m n (fun R => if G R then (y R-a)^2 else 0) ≤ V)
    (hp : mediaLat m n (fun R => if G R then 0 else 1) ≤ P) :
    let z := fun R => if G R then y R else 0
    let t := mediaLat m n z
    |mediaLat m n (fun R => Real.exp (y R-t))-1| ≤
      (Real.exp (2*A)+2+2*A)*(V+a^2*P)+ (B+1)*Real.exp A*P := by
  intro z t
  let K := Real.exp (2*A)+2+2*A
  let I := fun R => if G R then (0:ℝ) else 1
  have hK : 0≤K := by dsimp [K]; positivity
  have hz (R) (hR : R ∈ Lat m n) : |z R| ≤ A := by dsimp [z]; split <;> simp_all
  have ht : |t| ≤ A := (abs_mediaLat z).trans ((FilaLineal.media_mono hz).trans_eq (FilaLineal.media_constante hm A))
  have hsq : mediaLat m n (fun R => (z R-t)^2) ≤ V+a^2*P := by
    apply (minimo_cuadratico_lat hm z a).trans
    have hid (R) : (z R-a)^2 = (if G R then (y R-a)^2 else 0)+a^2*I R := by
      dsimp only [z,I]; split <;> simp_all
    simp only [hid,FilaLineal.media_sumar,FilaLineal.media_multiplicar]
    exact add_le_add hv (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
  have hpt (R) (hR : R ∈ Lat m n) :
      |Real.exp (y R-t)-1-(z R-t)| ≤ K*(z R-t)^2+((B+1)*Real.exp A)*I R := by
    have hdiff := taylor_exp_compacto ((abs_sub (z R) t).trans (by linarith [hz R hR,ht] : _ ≤ 2*A))
    by_cases h : G R
    · simpa only [I,z,if_pos h,mul_zero,add_zero] using hdiff
    · have hgap : |Real.exp (y R-t)-Real.exp (z R-t)| ≤ (B+1)*Real.exp A := by
        simp only [z,if_neg h,zero_sub]
        have ht' : Real.exp (-t) ≤ Real.exp A := Real.exp_le_exp.mpr ((neg_le_abs t).trans ht)
        have hr : |Real.exp (y R)-1| ≤ B+1 := (abs_sub ..).trans (by rw [abs_of_pos (Real.exp_pos _),abs_one]; linarith [hb R hR h])
        calc
          _ = |Real.exp (y R)-1| * Real.exp (-t) := by rw [Real.exp_sub,div_eq_mul_inv,← Real.exp_neg,← sub_one_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
          _ ≤ _ := mul_le_mul hr ht' (Real.exp_pos _).le (by linarith)
      rw [show Real.exp (y R-t)-1-(z R-t) = (Real.exp (z R-t)-1-(z R-t))+
        (Real.exp (y R-t)-Real.exp (z R-t)) by ring]
      simpa only [I,if_neg h,mul_one] using (abs_add_le ..).trans (add_le_add hdiff hgap)
  have hmu := (abs_mediaLat _).trans (FilaLineal.media_mono hpt)
  simp only [FilaLineal.media_restar,FilaLineal.media_constante hm,FilaLineal.media_sumar,
    FilaLineal.media_multiplicar] at hmu
  change |_-1-(t-t)| ≤ K*mediaLat m n (fun R => (z R-t)^2)+((B+1)*Real.exp A)*mediaLat m n I at hmu
  rw [sub_self,sub_zero] at hmu
  exact hmu.trans (add_le_add (mul_le_mul_of_nonneg_left hsq hK)
    (mul_le_mul_of_nonneg_left hp (by positivity)))

end Erdos725.Articulo2
