import Erdos725Articulo2.CorcheteCov22F2
import Erdos725Articulo2.NucleosCov22F2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

private theorem dos_pesos {i j k l : Fin n} (hij : i≠j) (hkl : k≠l) (hm : 1 ≤ m) (hs : m+1<n)
    {D : ℝ} (hD : 0 ≤ D)
    (hk : ∀ r : Fin (m+1), let K := fun a b e g => covFibraF2 (borrar (n:=n) r) (cambioParF2 r a b) (cambioParF2 r e g)
      let t := ((m:ℝ)+1)/n
      mediaRect (fun R => (K i j k l R-0)^2) ≤ D/n ∧
      mediaRect (fun R => (K i j i j R-2*t*(1-t))^2) ≤ D/n) :
    let x := fun R : Rect (m+1) n => Zbar R i j
    let y := fun R : Rect (m+1) n => Zbar R k l
    let d := deltaCodigoF2 (m:=m) i j
    let e := deltaCodigoF2 (m:=m) k l
    let q := fun R => y R^2-mediaRect (fun T => y T^2)
    let A := (160+2*Real.sqrt D)*Real.sqrt n
    |mediaParReposicion (fun R T => (x R*y R)*(d R T*e R T))| ≤ A ∧
    |mediaParReposicion (fun R T => q R*(d R T)^2)| ≤ A := by
  intro x y d e q A
  let t := ((m:ℝ)+1)/n
  have hq : mediaRect q=0 := by
    dsimp only [q,mediaRect]
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
      show #(Lat (m+1) n)=L (m+1) n by rfl]
    have hl : (L (m+1) n:ℝ)≠0 := by exact_mod_cast (L_pos _ _ hs.le).ne'
    field_simp
    ring
  constructor
  · apply media_filas_acota_cov22F2
    intro r
    let K := covFibraF2 (borrar (n:=n) r) (cambioParF2 r i j) (cambioParF2 r k l)
    have h1 := peso_cuadratico_cov22F2 r hij hkl hij hkl hm hs 0
    simp only [sub_zero] at h1
    have h2 := producto_kernel_cov22F2 (fun R => x R*y R) K (by omega) hD (producto_Zbar_segundo_covF2 hij hkl hs) (hk r).1
    simp only [zero_mul,sub_zero] at h2
    obtain ⟨a,b⟩ := abs_le.mp h1
    obtain ⟨e',f⟩ := abs_le.mp h2
    dsimp only [A]
    apply abs_le.mpr; constructor <;> linarith only [a,b,e',f]
  · apply media_filas_acota_cov22F2
    intro r
    let K := covFibraF2 (borrar (n:=n) r) (cambioParF2 r i j) (cambioParF2 r i j)
    have h1 := peso_cuadratico_cov22F2 r hij hij hkl hkl hm hs (mediaRect (fun T => y T^2))
    simp only [←sq] at h1
    have h2 := producto_kernel_cov22F2 q K (by omega) hD (varianza_cuadrado_covF2 hkl hs) (hk r).2
    rw [hq,mul_zero,sub_zero] at h2
    obtain ⟨a,b⟩ := abs_le.mp h1
    obtain ⟨e',f⟩ := abs_le.mp h2
    dsimp only [A]
    apply abs_le.mpr; constructor <;> linarith only [a,b,e',f]

/-- Covarianza de los cuadrados de los codegrados centrados de dos pares disjuntos. -/
theorem cov22_Zbar_F2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
      ∀ i j k l : Fin n, i≠j → k≠l → i≠k → i≠l → j≠k → j≠l →
      let x := fun R : Rect (m+1) n => Zbar R i j
      let y := fun R : Rect (m+1) n => Zbar R k l
      |mediaRect (fun R => (y R^2-mediaRect (fun T => y T^2))*x R^2)| ≤ C*n*Real.sqrt n := by
  obtain ⟨N,D,hD,h⟩ := nucleos_cov22_F2 hc0 hc
  obtain ⟨Q,E,hE,hx⟩ := error_xi_cov22_F2 hR0 hc0 hc
  let A := 160+2*Real.sqrt D
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨N+Q+2,24+3*A+2*E,by positivity,?_⟩
  intro n m hn hm hmc i j k l hij hkl hik hil hjk hjl x y
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hs : m+1<n := by exact_mod_cast hmc.trans_lt hcn
  let d := deltaCodigoF2 (m:=m) i j
  let e := deltaCodigoF2 (m:=m) k l
  let v := fun R => y R^2
  let q := fun R => v R-mediaRect v
  let W := mediaRect (fun R => q R*(x R)^2)
  have hh := identidad_cov_cuadrados_F2 i j k l hij hm (by omega : m<n)
  change mediaParReposicion (fun R T => (x R^2-x T^2)*(v R-v T))/2 = 2*lambda m n*W+
    2*mediaRect (fun R => q R*x R*xi R i j)-mediaParReposicion (fun R T => q R*(d R T)^2) at hh
  obtain ⟨hp,ht⟩ := dos_pesos hij hkl hm hs hD (fun r => h n m (by omega) hm hmc r i j k l hij hkl hik hil hjk hjl)
  have hb := corchete_aproximado_cov22F2 hij hkl hm hs
  have hn1 : (1:ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by norm_num; exact_mod_cast (show 1 ≤ n by omega))
  have he := (hx n m (by omega) hm hmc i j k l hij hkl).trans (le_mul_of_one_le_right hE hn1)
  obtain ⟨a,b⟩ := abs_le.mp hb
  obtain ⟨p,u⟩ := abs_le.mp hp
  obtain ⟨v',w⟩ := abs_le.mp ht
  obtain ⟨e',f⟩ := abs_le.mp he
  have hz : |2*lambda m n*W| ≤ (24+3*A+2*E)*Real.sqrt n := by
    apply abs_le.mpr; constructor <;> linarith only [a,b,p,u,v',w,e',f,hh]
  have hM : (m:ℝ)+1 ≤ n := by exact_mod_cast hs.le
  have hM0 : 0<(m:ℝ)+1 := by positivity
  have hM1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hd : 0<(n:ℝ)-m := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hn' : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hg : 0<lambda m n := div_pos (by linarith) (mul_pos hM0 hd)
  have hh1 : 1 ≤ (n:ℝ)*(2*lambda m n) := by
    unfold lambda
    rw [←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (mul_pos hM0 hd)]
    have prod := mul_le_mul hM (show (n:ℝ)-m ≤ (n:ℝ)-1 by linarith) hd.le (Nat.cast_nonneg _)
    nlinarith only [prod,mul_pos hn0 (sub_pos.mpr hn')]
  rw [abs_mul,abs_of_pos (mul_pos (by norm_num) hg)] at hz
  change |W| ≤ _
  calc
    _ ≤ ((n:ℝ)*(2*lambda m n))*|W| := by simpa using mul_le_mul_of_nonneg_right hh1 (abs_nonneg W)
    _ = n*((2*lambda m n)*|W|) := mul_assoc .. 
    _ ≤ n*((24+3*A+2*E)*Real.sqrt n) := mul_le_mul_of_nonneg_left hz hn0.le
    _ = _ := by ring

end Erdos725.Articulo2
