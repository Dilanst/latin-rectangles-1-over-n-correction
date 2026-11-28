import Erdos725Articulo2.ModeloGammaB

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.CoefResidual Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

/-- Promedio de los restos del desarrollo escalar gamma usando el segundo momento físico de ε. -/
theorem resto_escalar_medio_B {m n : ℕ} (hm : 1 ≤ m) (hmn : m<n) {c : ℝ} (hc : c<1) (hmc : (m:ℝ)≤c*n) :
    let e (R : Rect m n) := Eps (Centrada R.val)
    let Q := 2*c^4/(1-c)^4+18/(1-c)^8
    mediaRect (fun R => 1/(n:ℝ)^3+e R/(n:ℝ)^2+(e R)^2/(n:ℝ)+(1/(n:ℝ)+e R)/(n:ℝ)^((3:ℝ)/2)) ≤
      (3*Q+4)/(n:ℝ)^((5:ℝ)/2) := by
  let e (R : Rect m n) := Eps (Centrada R.val)
  let Q := 2*c^4/(1-c)^4+18/(1-c)^8
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have h4 := segundo_epsilon_uniforme hm hmn c hc hmc
  rw [media_subtipo] at h4
  change mediaRect (fun R => (e R)^2)≤Q/(n:ℝ)^2 at h4
  have hpt (R : Rect m n) : e R≤(n:ℝ)*(e R)^2+1/n := by
    apply (mul_le_mul_iff_of_pos_right hn0).mp
    have he := sq_nonneg ((n:ℝ)*e R-1)
    field_simp
    nlinarith only [he,sq_nonneg ((n:ℝ)*e R)]
  have he := mediaRect_monoF2 hpt
  rw [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le] at he
  have he' : mediaRect e≤(Q+1)/n := by
    apply he.trans ((add_le_add (mul_le_mul_of_nonneg_left h4 hn0.le) le_rfl).trans_eq _)
    field_simp
  let v := (n:ℝ)^((3:ℝ)/2)
  let w := (n:ℝ)^((5:ℝ)/2)
  have hv : 0<v := Real.rpow_pos_of_pos hn0 _
  have hw : 0<w := Real.rpow_pos_of_pos hn0 _
  have hpow : w=(n:ℝ)*v := by dsimp [w,v]; rw [show (5:ℝ)/2=1+3/2 by norm_num,Real.rpow_add hn0,Real.rpow_one]
  have hcmp : w≤(n:ℝ)^3 := by
    dsimp [w]; rw [←Real.rpow_natCast _ 3]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  let N := (n:ℝ)
  change mediaRect (fun R => 1/N^3+e R/N^2+(e R)^2/N+(1/N+e R)/v) ≤ (3*Q+4)/w
  have heq (R : Rect m n) : 1/N^3+e R/N^2+(e R)^2/N+(1/N+e R)/v=
      (1/N^3+1/N/v)+((N^2)⁻¹+v⁻¹)*e R+N⁻¹*(e R)^2 := by ring
  simp_rw [heq]
  rw [mediaRect_sumaF2,mediaRect_sumaF2,mediaRect_constF2 hmn.le,mediaRect_escalarF2,mediaRect_escalarF2]
  have hh := add_le_add (add_le_add (le_refl (1/N^3+1/N/v))
    (mul_le_mul_of_nonneg_left he' (by change 0≤((n:ℝ)^2)⁻¹+v⁻¹; positivity))) (mul_le_mul_of_nonneg_left h4 (by dsimp [N]; positivity : 0≤N⁻¹))
  apply hh.trans
  have hk : 1/N^3+1/N/v+((N^2)⁻¹+v⁻¹)*((Q+1)/N)+N⁻¹*(Q/N^2)=(2*Q+2)/N^3+(Q+2)/w := by rw [hpow]; dsimp only [N]; ring
  rw [hk]
  exact (add_le_add (div_le_div_of_nonneg_left (by positivity) hw hcmp) le_rfl).trans_eq (by ring)

end Erdos725.Articulo2

