import Erdos725Articulo2.CuadradoFino

open Finset

namespace Erdos725.Articulo2

/-- Corchete del corte, incluido el coeficiente cúbico [cuadrado.tex:54]. -/
theorem corchete_cuarto {n : ℕ} (hn : 2 ≤ n) :
    |corcheteCuadrado n + 1/(6*(n:ℝ))-1/(24*(n:ℝ)^3)| ≤ 2/(n:ℝ)^4 := by
  let N := (n:ℝ)
  let t := 1/N
  have hN : 2≤N := by dsimp [N]; exact_mod_cast hn
  have hp : 0<N := by linarith
  have ht : 0<t := one_div_pos.mpr hp
  have h2 : t≤1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have h1 : 0<1-t := by linarith
  let E := Real.log (1-t)+t+t^2/2+t^3/3+t^4/4
  have h := Real.abs_log_sub_add_sum_range_le (x:=t) (by rw [abs_of_nonneg ht.le]; linarith) 4
  norm_num [sum_range_succ,abs_of_nonneg ht.le] at h
  have hE : |E| ≤ 2*t^5 := by
    have hu : t^5/(1-t)≤2*t^5 := (div_le_iff₀ h1).mpr (by
      nlinarith [mul_nonneg (pow_nonneg ht.le 5) (show 0≤1-2*t by linarith)])
    convert h.trans hu using 2
    dsimp [E]; ring
  have he : |(N-1)/2*E| ≤ t^4 := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0≤(N-1)/2)]
    calc
      _ ≤ N/2*(2*t^5) := mul_le_mul (by linarith) hE (abs_nonneg _) (by positivity)
      _ = _ := by dsimp [t]; field_simp
  have hw : |1/(12*(1-t))-1/8| ≤ 1 := by
    have hu : 1/(12*(1-t))≤1/6 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hl : 0≤1/(12*(1-t)) := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hN1 : N-1≠0 := by linarith
  have hid : corcheteCuadrado n+1/(6*N)-1/(24*N^3)=
      t^4*(1/(12*(1-t))-1/8) - (N-1)/2*E := by
    change 1/(12*(N-1))-(N-1)/2*Real.log (1-t)-1/2+1/(6*N)-1/(24*N^3)=_
    dsimp only [E,t]
    field_simp [hN1,hp.ne']; ring
  change |corcheteCuadrado n+1/(6*N)-1/(24*N^3)|≤2/N^4
  rw [hid]
  apply (abs_sub ..).trans
  rw [abs_mul (t^4), abs_of_nonneg (pow_nonneg ht.le 4)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hw (pow_nonneg ht.le 4)) he).trans_eq (by dsimp [t]; ring)

end Erdos725.Articulo2
