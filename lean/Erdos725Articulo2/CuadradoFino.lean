import Erdos725Articulo2.Fidelidad
import Erdos725Articulo2.Leyes

open Erdos725.Articulo1

namespace Erdos725.Articulo2

private theorem base_positiva {n : ℕ} (hn : 2 ≤ n) : 0 < 1 - 1/(n:ℝ) := by
  have h : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans h)).mpr h)

private theorem factorial_positivo (n : ℕ) : 0 < (n.factorial:ℝ) := by
  exact_mod_cast Nat.factorial_pos n

private theorem log_choose {k n : ℕ} (hk : k ≤ n) :
    Real.log (n.choose k : ℝ) = Real.log (n.factorial:ℝ) -
      Real.log (k.factorial:ℝ) - Real.log ((n-k).factorial:ℝ) := by
  have h : (n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ)=n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hχ : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  rw [← h, Real.log_mul (mul_pos hχ (factorial_positivo k)).ne' (factorial_positivo _).ne',
    Real.log_mul hχ.ne' (factorial_positivo k).ne']
  ring

private theorem log_Rprima {k n : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    Real.log (Rprima k n) =
      2*n*(Real.log (n.factorial:ℝ) - Real.log ((n-k).factorial:ℝ)) +
      Real.log (((n-k)*n).factorial:ℝ) + k*Real.log (n.factorial:ℝ) -
      Real.log ((n^2).factorial:ℝ) +
      ((k:ℝ)*((n:ℝ)-1)/2)*Real.log (1-1/(n:ℝ)) := by
  have hF := factorial_positivo
  have hd : (0:ℝ) < n.descFactorial k := by exact_mod_cast (Nat.descFactorial_pos.mpr hk)
  have hid : ((n-k).factorial:ℝ)*(n.descFactorial k:ℝ) = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have hlog : Real.log (n.descFactorial k : ℝ) =
      Real.log (n.factorial:ℝ)-Real.log ((n-k).factorial:ℝ) := by
    rw [← hid,Real.log_mul (hF _).ne' hd.ne']
    ring
  unfold Rprima
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (base_positiva hn) _).ne',
    Real.log_div (by positivity) (hF _).ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (hF _).ne', Real.log_pow, Real.log_pow,
    Real.log_rpow (base_positiva hn), hlog]
  push_cast
  ring

/-- Última normalización rectangular [cuadrado.tex, 54–57]. -/
theorem Rprima_penultima {n : ℕ} (hn : 2 ≤ n) :
    Rprima (n-1) n = (n.factorial:ℝ)^(3*n) / ((n^2).factorial:ℝ) *
      (1-1/(n:ℝ))^(((n:ℝ)-1)^2/2) := by
  have hF := factorial_positivo
  have hp := base_positiva hn
  have h1 : 1 ≤ n := by omega
  apply Real.log_injOn_pos (Rprima_pos _ _ (Nat.sub_le ..) hn)
    (mul_pos (div_pos (pow_pos (hF n) _) (hF _)) (Real.rpow_pos_of_pos hp _))
  rw [log_Rprima hn (Nat.sub_le ..), show n-(n-1)=1 by omega, one_mul,
    Nat.factorial_one, Nat.cast_one, Real.log_one, sub_zero,
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hp _).ne',
    Real.log_div (by positivity) (hF _).ne', Real.log_pow, Real.log_rpow hp,Nat.cast_sub h1]
  push_cast
  ring

private theorem log_corte {j n : ℕ} (hn : 2 ≤ n) (hj : j ≤ n) :
    Real.log (Rprima (n-j) n) + Real.log (Rprima j n) - Real.log (Rprima (n-1) n) =
      2*n*Real.log (n.choose j : ℝ) - Real.log ((n^2).choose (j*n) : ℝ) +
      ((n:ℝ)-1)/2 * Real.log (1-1/(n:ℝ)) := by
  have hprod : j*n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_right n hj
  have hcomp : n^2-j*n=(n-j)*n := by rw [Nat.sub_mul,pow_two]
  rw [log_Rprima hn (Nat.sub_le ..),log_Rprima hn hj,log_Rprima hn (Nat.sub_le ..),
    show n-(n-j)=j by omega,show n-(n-1)=1 by omega,one_mul,Nat.factorial_one,Nat.cast_one,
    Real.log_one,log_choose hj, log_choose hprod,hcomp,Nat.cast_sub hj,
    Nat.cast_sub (show 1 ≤ n by omega)]
  push_cast
  ring

/-- La identidad de las dos mitades rectangulares [cuadrado.tex, 44–48]. -/
theorem Rprima_corte {j n : ℕ} (hn : 2 ≤ n) (hj : j ≤ n) :
    Rprima (n-j) n * Rprima j n / Rprima (n-1) n =
      (n.choose j:ℝ)^(2*n) / ((n^2).choose (j*n):ℝ) *
        (1-1/(n:ℝ))^(((n:ℝ)-1)/2) := by
  have hP (k : ℕ) (hk : k ≤ n) := Rprima_pos k n hk hn
  have hp := base_positiva hn
  have hχ : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  have hprod : j*n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_right n hj
  have hχ' : (0:ℝ) < (n^2).choose (j*n) := by exact_mod_cast Nat.choose_pos hprod
  apply Real.log_injOn_pos (div_pos (mul_pos (hP _ (Nat.sub_le ..)) (hP _ hj)) (hP _ (Nat.sub_le ..)))
    (mul_pos (div_pos (pow_pos hχ _) hχ') (Real.rpow_pos_of_pos hp _))
  rw [Real.log_div (mul_pos (hP _ (Nat.sub_le ..)) (hP _ hj)).ne' (hP _ (Nat.sub_le ..)).ne',
    Real.log_mul (hP _ (Nat.sub_le ..)).ne' (hP _ hj).ne',log_corte hn hj,
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hp _).ne',
    Real.log_div (by positivity) hχ'.ne',Real.log_pow,Real.log_rpow hp]
  push_cast
  ring

noncomputable def corcheteCuadrado (n : ℕ) : ℝ :=
  1/(12*((n:ℝ)-1)) - ((n:ℝ)-1)/2 * Real.log (1-1/(n:ℝ)) - 1/2

/-- Descomposición exacta del residuo para todo corte interior [cuadrado.tex, 49–60]. -/
theorem residuoCuadrado_descomposicion {j n : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    residuoCuadrado n = Real.log (Q (n-j) j n) + residuoRectangular (n-j) n +
      residuoRectangular j n - deltaCM n j / (densidadCM n j*(n:ℝ)^2) + corcheteCuadrado n := by
  have hn : 2 ≤ n := by omega
  have hp := base_positiva hn
  have hL (k : ℕ) (hk : k ≤ n) : (0:ℝ) < L k n := by exact_mod_cast L_pos k n hk
  have hs : (0:ℝ) < numeroSoportes j n := by exact_mod_cast numeroSoportes_pos hjn.le
  have hχ : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hjn.le
  have hprod : j*n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_right n hjn.le
  have hχ' : (0:ℝ) < (n^2).choose (j*n) := by exact_mod_cast Nat.choose_pos hprod
  have h1 : 1 ≤ n := by omega
  have hN : (n:ℝ)-1 ≠ 0 := (sub_pos.mpr (show (1:ℝ)<n by exact_mod_cast hn)).ne'
  have hF : Real.log (factorCM n j) = 2*n*Real.log (n.choose j:ℝ) -
      Real.log ((n^2).choose (j*n):ℝ) + ((n:ℝ)-1)*Real.log (1-1/(n:ℝ)) := by
    rw [factorCM,Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) hχ'.ne',
      Real.log_pow,Real.log_pow,Nat.cast_sub h1]
    push_cast
    ring
  have hR := log_corte hn hjn.le
  rw [identidades_corte.2.2 j n hjn.le, Real.log_div (mul_pos (hL _ le_rfl) hs).ne'
      (mul_pos (hL _ (Nat.sub_le ..)) (hL _ hjn.le)).ne',
    Real.log_mul (hL _ le_rfl).ne' hs.ne',Real.log_mul (hL _ (Nat.sub_le ..)).ne' (hL _ hjn.le).ne',
    deltaCM_normalizado hj0 hjn,Real.log_div hs.ne' (factorCM_pos hn hjn.le).ne',hF]
  unfold residuoCuadrado residuoRectangular corcheteCuadrado
  rw [Nat.cast_sub hjn.le]
  have hfrac : ((n:ℝ)-j)/(12*((n:ℝ)-1)) + j/(12*((n:ℝ)-1)) - 1/12 =
      1/(12*((n:ℝ)-1)) := by field_simp [hN]; ring
  linarith only [hR,hfrac]

end Erdos725.Articulo2
