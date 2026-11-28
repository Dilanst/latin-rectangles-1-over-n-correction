import Erdos725Articulo2.DescomposicionKappaF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

noncomputable def normaFrobKappaF2 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ s, ∑ t, (Y s t)^2)

private theorem cauchy_abs {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (F H : Finset (Fin n)) (i : Fin n) :
    |∑ s ∈ F, ∑ t ∈ H,Y s t| ≤ (n:ℝ)*normaFrobKappaF2 Y ∧
    |∑ t ∈ H, Y i t| ≤ Real.sqrt n * normaFrobKappaF2 Y := by
  have hq : (normaFrobKappaF2 Y)^2=∑ s, ∑ t,(Y s t)^2 := Real.sq_sqrt (by positivity)
  have hz : 0 ≤ normaFrobKappaF2 Y := Real.sqrt_nonneg _
  obtain ⟨ha,hb⟩ := verdes_cauchyF2 Y F H i
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rwa [sq_abs,mul_pow,hq]
  · apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rwa [sq_abs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),hq]

theorem green_kappa_por_bloquesF2 {m n : ℕ} (R : Rect (m+1) n) (r : Fin (m+1))
    {i j : Fin n} (hij : i≠j) {M₀ γ : ℝ} (hγ : 0<γ) (hd3 : 3≤n-m)
    (hcl : MascaraRegularClase (Residual (borrar r R)) (n-m) M₀ γ) :
    let S := borrar r R
    let b := Centrada S
    let d := (n:ℝ)-m
    let w := ancho R r i j
    |sumaGreenFilaF2 S i j/d^2-(w/d)^2/n| ≤ 2/(n*d)+|CoefResidual.Izq b i j|+
      (n/d^2)*normaFrobKappaF2 (CoefResidual.Der b)+(2*Real.sqrt n/d)*normaFrobKappaF2 (CoefResidual.Q b) := by
  intro S b d w
  let x := w/d
  let a := (escalaGreenF2 (n-m))⁻¹
  let F := libres S i j
  let H := libres S j i
  let J := CoefResidual.Izq b i j
  let D := ∑ s ∈ F,∑ t ∈ H, CoefResidual.Der b s t
  let Q := CoefResidual.Q b
  let P := ∑ t ∈ H, Q i t
  let L := ∑ s ∈ F, Q j s
  have hm : m<n := by omega
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hd : 3 ≤ d := by dsimp only [d]; rw [← Nat.cast_sub hm.le]; exact_mod_cast hd3
  have hd0 : 0<d := by linarith
  have hdm : 0<d-1 := by linarith
  have hscale : a=(d-2)/(d-1) := by
    dsimp only [a,d]; rw [escalaGreen_cocienteF2 hd3,Nat.cast_sub hm.le,inv_div]
  have ha : 0≤a := hscale ▸ div_nonneg (by linarith) hdm.le
  have ha1 : a≤1 := hscale ▸ (div_le_one hdm).mpr (by linarith)
  have haf : |a-1| ≤ 2/d := by
    rw [abs_of_nonpos (sub_nonpos.mpr ha1),hscale]
    apply (le_div_iff₀ hd0).mpr
    field_simp
    linarith
  obtain ⟨hw0,hw⟩ := ancho_rango R r i j hm.le
  change 0≤w at hw0
  change w≤d at hw
  have hx : 0≤x := div_nonneg hw0 hd0.le
  have hx1 : x≤1 := (div_le_one hd0).mpr hw
  have hx2 : x^2≤1 := pow_le_one₀ hx hx1
  have hD := (cauchy_abs (CoefResidual.Der b) F H i).1
  have hP := (cauchy_abs Q F H i).2
  have hL := (cauchy_abs Q H F j).2
  have heq : sumaGreenFilaF2 S i j/d^2-x^2/n =
      (a-1)*x^2/n + a*x^2*J + (a/d^2)*D - (a*x/d)*P - (a*x/d)*L := by
    rw [descompone_green_kappaF2 R r hij hγ hd3 hcl]
    change a*(w^2*(1/(n:ℝ)+J)+D-w*P-w*L)/d^2-x^2/n=_
    dsimp only [x]; ring_nf
  have h0 : |(a-1)*x^2/n| ≤ 2/(n*d) := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg x),abs_of_pos hn]
    exact (div_le_div_of_nonneg_right (mul_le_mul haf hx2 (sq_nonneg _) (by positivity)) hn.le).trans_eq (by ring_nf)
  have h1 : |a*x^2*J| ≤ |J| := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤a*x^2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ ha1 (sq_nonneg _) hx2)
  have h2 : |(a/d^2)*D| ≤ (n/d^2)*normaFrobKappaF2 (CoefResidual.Der b) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤a/d^2)]
    exact (mul_le_mul (div_le_div_of_nonneg_right ha1 (sq_nonneg _)) hD (abs_nonneg _) (by positivity)).trans_eq (by ring_nf)
  have hh (p : ℝ) (hp : |p|≤Real.sqrt n*normaFrobKappaF2 Q) :
      |(a*x/d)*p| ≤ (Real.sqrt n/d)*normaFrobKappaF2 Q := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤a*x/d)]
    exact (mul_le_mul (div_le_div_of_nonneg_right (mul_le_one₀ ha1 hx hx1) hd0.le) hp
      (abs_nonneg _) (by positivity)).trans_eq (by ring_nf)
  change |sumaGreenFilaF2 S i j/d^2-x^2/n| ≤ _
  rw [heq]
  linarith only [abs_sub ((a-1)*x^2/n+a*x^2*J+(a/d^2)*D-(a*x/d)*P) ((a*x/d)*L),
    abs_sub ((a-1)*x^2/n+a*x^2*J+(a/d^2)*D) ((a*x/d)*P),
    abs_add_le ((a-1)*x^2/n+a*x^2*J) ((a/d^2)*D),abs_add_le ((a-1)*x^2/n) (a*x^2*J),
    h0,h1,h2,hh P hP,hh L hL,show (2*Real.sqrt n/d)*normaFrobKappaF2 Q =
     2*((Real.sqrt n/d)*normaFrobKappaF2 Q) by ring_nf]

end Erdos725.Articulo2
