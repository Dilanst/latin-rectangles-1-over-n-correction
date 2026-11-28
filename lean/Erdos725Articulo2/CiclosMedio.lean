import Erdos725Articulo2.RecurrenciaCiclos

open Finset

namespace Erdos725.Articulo2

private theorem paso_escala {a b C D E X Y p q : ℝ} (h : a*E = b*D+C)
    (hq : Y*D=q) (hp : X*C=p) (hv : Y=b*X) : (a*Y)*E = b*(q+p) := by
  calc
    _ = Y*(a*E) := by ring
    _ = b*(Y*D) + Y*C := by rw [h]; ring
    _ = _ := by rw [hq,hv,mul_assoc,hp]; ring

private theorem desescalar_cota {a b A B u v C s : ℝ} (hs : 0 < s) (ha : s*a=A) (hb : s*b=B)
    (H : |u*A-v*B| ≤ C*B) : |u*a-v*b| ≤ C*b := by
  apply (mul_le_mul_iff_of_pos_left hs).mp
  calc
    _ = |s*(u*a-v*b)| := by rw [abs_mul,abs_of_pos hs]
    _ = |u*A-v*B| := by rw [← ha,← hb]; congr 1; ring
    _ ≤ C*B := H
    _ = _ := by rw [← hb]; ring

set_option maxHeartbeats 2000000 in
/-- Seis pasos de la recurrencia lineal con peso 1/2. Los extremos de las
cuatro desigualdades resultantes son polinomios con coeficientes no negativos. -/
private theorem seis_pasos_ciclos {x a b c d e f g h : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h2 : (2*(x+4))*c = (2*(x+3))*b+a)
    (h3 : (2*(x+5))*d = (2*(x+4))*c+b)
    (h4 : (2*(x+6))*e = (2*(x+5))*d+c)
    (h5 : (2*(x+7))*f = (2*(x+6))*e+d)
    (h6 : (2*(x+8))*g = (2*(x+7))*f+e)
    (h7 : (2*(x+9))*h = (2*(x+8))*g+f)
    : |4*(x+9)^4*f - (4*(x+9)^4+4*(x+9)^3+3*(x+9)^2)*h| ≤ 16*h ∧
      |2*(x+9)^2*e - (2*(x+9)^2+3*(x+9))*h| ≤ 12*h := by
  let d1 := (1:ℝ)
  let p1 := b
  let p2 := 2*(x+3)*b+a
  let d2 := 2*(x+4)*d1
  have hP1 : d1*b=p1 := one_mul _
  have hP2 : d2*c=p2 := by simpa only [d2,d1,mul_one] using h2
  let d3 := (2*(x+5))*d2
  let p3 := (2*(x+4))*(p2+p1)
  have hP3 : d3*d=p3 := paso_escala h3 hP2 hP1 rfl
  let d4 := (2*(x+6))*d3
  let p4 := (2*(x+5))*(p3+p2)
  have hP4 : d4*e=p4 := paso_escala h4 hP3 hP2 rfl
  let d5 := (2*(x+7))*d4
  let p5 := (2*(x+6))*(p4+p3)
  have hP5 : d5*f=p5 := paso_escala h5 hP4 hP3 rfl
  let d6 := (2*(x+8))*d5
  let p6 := (2*(x+7))*(p5+p4)
  have hP6 : d6*g=p6 := paso_escala h6 hP5 hP4 rfl
  let d7 := (2*(x+9))*d6
  let p7 := (2*(x+8))*(p6+p5)
  have hP7 : d7*h=p7 := paso_escala h7 hP6 hP5 rfl
  have hscale : 0 < d7 := by dsimp [d7,d6,d5,d4,d3,d2,d1]; positivity
  have hf : d7*f = 2*(x+9)*(2*(x+8)*p5) := by rw [← hP5]; dsimp only [d7,d6]; ring
  have he : d7*e = 2*(x+9)*(2*(x+8)*(2*(x+7)*p4)) := by
    rw [← hP4]; dsimp only [d7,d6,d5]; ring
  constructor
  · apply desescalar_cota hscale hf hP7
    apply abs_le.mpr
    dsimp only [p7,p6,p5,p4,p3,p2,p1]
    constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
  · apply desescalar_cota hscale he hP7
    apply abs_le.mpr
    dsimp only [p7,p6,p5,p4,p3,p2,p1]
    constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

/-- Estimaciones de dos y tres ciclos con peso 1/2 [apoyo.tex, 75–79].
La constante de ambas cotas es uno para n ≥ 9. -/
theorem media_ciclos_medio_cotas {n : ℕ} (hn : 9 ≤ n) :
    |mediaCiclos n 2 (1/2) - (1+1/(n:ℝ)+3/(4*(n:ℝ)^2))/4| ≤ 1/(n:ℝ)^4 ∧
    |mediaCiclos n 3 (1/2) - (1+3/(2*(n:ℝ)))/6| ≤ 1/(n:ℝ)^2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+9 := ⟨n-9,by omega⟩
  let G (k : ℕ) := masaCiclosNormalizada (m+k) (1/2)
  let N := (m:ℝ)+9
  have hN : 0 < N := by dsimp [N]; positivity
  have hg (k : ℕ) (hk : 2 ≤ k) : 0 < G k := masaCiclos_pos (by omega) (by norm_num)
  have hr (k : ℕ) (hk : 3 ≤ k) : (2*((m:ℝ)+(k+1:ℕ)))*G (k+1) =
      (2*((m:ℝ)+k))*G k + G (k-1) := by
    have h := recurrencia_masa_ciclos (n := m+k) (by omega) (w := 1/2) (by norm_num)
    rw [show m+k-1=m+(k-1) by omega, Nat.add_assoc] at h
    push_cast at h ⊢
    dsimp [G]
    linear_combination 2*h
  have hc := seis_pasos_ciclos (x := (m:ℝ)) (Nat.cast_nonneg _) (hg 2 (by decide)).le (hg 3 (by decide)).le
    (hr 3 (by decide)) (hr 4 (by decide)) (hr 5 (by decide)) (hr 6 (by decide))
    (hr 7 (by decide)) (hr 8 (by decide))
  have h9 := hg 9 (by decide)
  have he2 : mediaCiclos (m+9) 2 (1/2) = ((1:ℝ)/4)*G 7/G 9 := by
    rw [media_ciclos_marcados (by decide : 2 ≤ 2) (by omega)]
    norm_num [G,show m+9-2=m+7 by omega]
  have he3 : mediaCiclos (m+9) 3 (1/2) = ((1:ℝ)/6)*G 6/G 9 := by
    rw [media_ciclos_marcados (by decide : 2 ≤ 3) (by omega)]
    norm_num [G,show m+9-3=m+6 by omega]
  rw [he2, he3]
  push_cast
  change |(1/4)*G 7/G 9-(1+1/N+3/(4*N^2))/4| ≤ 1/N^4 ∧
    |(1/6)*G 6/G 9-(1+3/(2*N))/6| ≤ 1/N^2
  constructor
  · have hval : (1/4)*G 7/G 9-(1+1/N+3/(4*N^2))/4 =
        (4*N^4*G 7-(4*N^4+4*N^3+3*N^2)*G 9)/(16*N^4*G 9) := by field_simp; ring
    rw [hval, abs_div, abs_of_pos (by positivity : 0 < 16*N^4*G 9)]
    calc
      _ ≤ (16*G 9)/(16*N^4*G 9) := div_le_div_of_nonneg_right hc.1 (by positivity)
      _ = _ := by field_simp
  · have hval : (1/6)*G 6/G 9-(1+3/(2*N))/6 =
        (2*N^2*G 6-(2*N^2+3*N)*G 9)/(12*N^2*G 9) := by field_simp; ring
    rw [hval, abs_div, abs_of_pos (by positivity : 0 < 12*N^2*G 9)]
    calc
      _ ≤ (12*G 9)/(12*N^2*G 9) := div_le_div_of_nonneg_right hc.2 (by positivity)
      _ = _ := by field_simp

/-- Las cuatro cotas de la hipótesis de ciclos del teorema D. -/
theorem momentos_ciclos_21 : HipCiclos21 := by
  obtain ⟨N₂,C₂,h₂,hC₂⟩ := media_ciclos_uno_error_cuarto (by decide : 2 ≤ 2)
  obtain ⟨N₃,C₃,h₃,hC₃⟩ := media_ciclos_uno_error_cuarto (by decide : 2 ≤ 3)
  refine ⟨max 9 (max N₂ N₃), max 1 (max C₂ C₃), by positivity, ?_⟩
  intro n hn
  have hmed := media_ciclos_medio_cotas (n := n) (by omega)
  have h₂' := hC₂ n (by omega)
  have h₃' := hC₃ n (by omega)
  norm_num only [Nat.cast_ofNat] at h₂' h₃'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := lt_of_lt_of_le zero_lt_one hn1
  have he : C₃/(n:ℝ)^4 ≤ C₃/(n:ℝ)^2 := div_le_div_of_nonneg_left h₃ (by positivity)
    (pow_le_pow_right₀ hn1 (by decide : 2 ≤ 4))
  refine ⟨h₂'.trans ?_,(h₃'.trans he).trans ?_,hmed.1.trans ?_,hmed.2.trans ?_⟩ <;>
    apply div_le_div_of_nonneg_right _ (by positivity)
  · exact (le_max_left C₂ C₃).trans (le_max_right ..)
  · exact (le_max_right C₂ C₃).trans (le_max_right ..)
  · exact le_max_left .. 
  · exact le_max_left ..

end Erdos725.Articulo2

