import Erdos725Articulo2.PesoIntegral

namespace Erdos725.Articulo2

set_option maxHeartbeats 4000000 in
/-- Cotas del cociente de las integrales auxiliares en nueve índices consecutivos.
Las dos condiciones iniciales y el término de borde se conservan simbólicos. -/
private theorem cotas_pesos_recurrencia {x u : ℝ} (I : ℕ → ℝ) (hx : 0 ≤ x) (hu : 0 < u)
    (hi : ∀ k, 0 ≤ I k) (hr : ∀ k : ℕ, I (k+2) = (x+(k+2 : ℕ))*I (k+1)+I k+u) :
    let N := x+9
    let z (k : ℕ) := (x+k)*I (k-1) + u
    |N^8*z 5 - (N^4+6*N^3+21*N^2+42*N)*z 9| ≤ 400*z 9 ∧
    |N^8*z 3 - (N^2+15*N)*z 9| ≤ 400*z 9 := by
  have hi0 := hi 0
  have hi1 := hi 1
  dsimp only
  norm_num only [Nat.reduceSub, Nat.cast_ofNat]
  rw [show I 8 = _ from hr 6]
  rw [show I 7 = _ from hr 5]
  rw [show I 6 = _ from hr 4]
  rw [show I 5 = _ from hr 3]
  rw [show I 4 = _ from hr 2]
  rw [show I 3 = _ from hr 1]
  rw [show I 2 = _ from hr 0]
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
  constructor <;> apply abs_le.mpr <;> constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

/-- Las dos expansiones del lema del peso [apoyo.tex, 34–45] para la integral
física, con un umbral y una constante absolutos. -/
theorem estimaciones_pesos_21 : HipPesos21 := by
  refine ⟨9,400,by norm_num,?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n=m+9 := ⟨n-9,by omega⟩
  let N := (m:ℝ)+9
  let u := Real.exp (-2)
  let I (k : ℕ) := integralAuxPeso (m+k)
  let z (k : ℕ) := ((m:ℝ)+k)*I (k-1)+u
  have hu : 0 < u := Real.exp_pos _
  have hN : 0 < N := by dsimp [N]; positivity
  have hI (k : ℕ) : 0 ≤ I k := integralAuxPeso_no_neg _
  have hz9 : 0 < z 9 := add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (hI _)) hu
  have hrec (k : ℕ) : I (k+2) = ((m:ℝ)+(k+2 : ℕ))*I (k+1)+I k+u := by
    dsimp [I,u]
    rw [← Nat.add_assoc m k 2, integralAuxPeso_recurrencia]
    push_cast
    ring_nf
  have hc := cotas_pesos_recurrencia I (Nat.cast_nonneg m) hu hI hrec
  change |N^8*z 5-(N^4+6*N^3+21*N^2+42*N)*z 9| ≤ 400*z 9 ∧
      |N^8*z 3-(N^2+15*N)*z 9| ≤ 400*z 9 at hc
  have hp (k : ℕ) : pesoCiclos (m+(k+2)) = u*z (k+2) := by
    rw [← Nat.add_assoc, pesoCiclos_de_integralAux]
    dsimp [z,I,u]
    push_cast
    ring_nf
  have hy2 : yCiclos (m+9) 2 = z 5/z 9 := by
    unfold yCiclos
    rw [show m+9-2*2=m+5 by omega, show pesoCiclos (m+5) = _ from hp 3,
      show pesoCiclos (m+9) = _ from hp 7, mul_div_mul_left _ _ hu.ne']
  have hy3 : yCiclos (m+9) 3 = z 3/z 9 := by
    unfold yCiclos
    rw [show m+9-2*3=m+3 by omega, show pesoCiclos (m+3) = _ from hp 1,
      show pesoCiclos (m+9) = _ from hp 7, mul_div_mul_left _ _ hu.ne']
  rw [hy2,hy3]
  push_cast
  change |N^4*(z 5/z 9) - (1+6/N+21/N^2+42/N^3)| ≤ 400/N^4 ∧
    |N^6*(z 3/z 9) - (1+15/N)| ≤ 400/N^2
  constructor
  · have hval : N^4*(z 5/z 9) - (1+6/N+21/N^2+42/N^3) =
       (N^8*z 5-(N^4+6*N^3+21*N^2+42*N)*z 9)/(N^4*z 9) := by field_simp
    rw [hval,abs_div,abs_of_pos (by positivity : 0 < N^4*z 9)]
    calc
      _ ≤ (400*z 9)/(N^4*z 9) := div_le_div_of_nonneg_right hc.1 (by positivity)
      _ = _ := by field_simp
  · have hval : N^6*(z 3/z 9) - (1+15/N) = (N^8*z 3-(N^2+15*N)*z 9)/(N^2*z 9) := by
      field_simp
    rw [hval,abs_div,abs_of_pos (by positivity : 0 < N^2*z 9)]
    calc
      _ ≤ (400*z 9)/(N^2*z 9) := div_le_div_of_nonneg_right hc.2 (by positivity)
      _ = _ := by field_simp

end Erdos725.Articulo2

