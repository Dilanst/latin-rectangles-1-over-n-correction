import Erdos725Articulo2.TrazasF2
import Erdos725Articulo2.TercerMomentoF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

/-- El centrado físico del menor y el centrado de regresión del rectángulo original distan a lo sumo dos. -/
theorem salto_centrado_borradoF2 (r : Fin (m+1)) (R : Rect (m+1) n) {i j : Fin n}
    (hij : i≠j) (hmn : m+1<n) :
    |codigoCentradoF2 (borrar r R) i j - Zbar R i j| ≤ 2 := by
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h1 : (0:ℝ)<n-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hm : (m:ℝ) ≤ n-1 := by
    have hx : (m:ℝ)+1 ≤ n := by exact_mod_cast hmn.le
    linarith
  let t := centro m n - (m:ℝ)^2/n
  have ht : t = ((m:ℝ)/((n:ℝ)-1)) * (1+(m:ℝ)/n) := by dsimp [t,centro]; field_simp; ring
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht2 : t ≤ 2 := by
    rw [ht]
    have hL : (m:ℝ)/((n:ℝ)-1) ≤ 1 := (div_le_one h1).mpr hm
    have hR : (m:ℝ)/n ≤ 1 := (div_le_one hn).mpr (by linarith)
    nlinarith [mul_le_mul hL (show 1+(m:ℝ)/n ≤ 2 by linarith) (by positivity) (by norm_num)]
  have hD := diferencia_codigo (mem_filter.mp R.property).2 r hij
  change (Codigo R.val i j : ℝ) - Codigo (borrar r R) i j = _ at hD
  have hχ (a b : Fin n) : 0 ≤ chi R.val r a b ∧ chi R.val r a b ≤ 1 := by
    unfold chi; split <;> norm_num
  dsimp only [codigoCentradoF2,Zbar]
  dsimp only [t] at ht0 ht2
  exact abs_le.mpr ⟨by linarith [(hχ i j).2,(hχ j i).2],by linarith [(hχ i j).1,(hχ j i).1]⟩

theorem segundo_codigo_borradoF2 (r : Fin (m+1)) {i j : Fin n} (hij : i≠j)
    (hm : 1 ≤ m) (hmn : m+1 < n) :
    mediaRect (fun R => (codigoCentradoF2 (borrar r R) i j)^2) ≤ 2*(n:ℝ)+8 := by
  have h (R : Rect (m+1) n) := pow_le_pow_left₀ (abs_nonneg _) (salto_centrado_borradoF2 r R hij hmn) 2
  simp only [sq_abs] at h
  have he (R : Rect (m+1) n) : (codigoCentradoF2 (borrar r R) i j)^2 ≤ 2*(Zbar R i j)^2+8 := by
    nlinarith [h R,sq_nonneg (codigoCentradoF2 (borrar r R) i j-2*Zbar R i j)]
  have hμ := mediaRect_monoF2 he
  simp only [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le] at hμ
  linarith [segundo_Zbar_F2 i j hij hm hmn]

private theorem salto_producto (A B C a b c : ℝ)
    (ha : |A-a|≤2) (hb : |B-b|≤2) (hc : |C-c|≤2) :
    |A*B*C-a*b*c| ≤ 9*(a^2+b^2+c^2)+30 := by
  have hA : |A|≤|a|+2 := by linarith [abs_sub_le A a 0,show |A-0|=|A| by simp,show |a-0|=|a| by simp]
  have hB : |B|≤|b|+2 := by linarith [abs_sub_le B b 0,show |B-0|=|B| by simp,show |b-0|=|b| by simp]
  rw [show A*B*C-a*b*c = A*B*(C-c)+A*(B-b)*c+(A-a)*b*c by ring]
  calc
    _ ≤ |A*B*(C-c)|+|A*(B-b)*c|+|(A-a)*b*c| := (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ (|a|+2)*(|b|+2)*2 + (|a|+2)*2*|c| + 2*|b| * |c| := by
      simp only [abs_mul]
      gcongr
    _ ≤ _ := by
      nlinarith [sq_nonneg (|a|-|b|),sq_nonneg (|b|-|c|),sq_nonneg (|a|-|c|),
        sq_nonneg (|a|-1),sq_nonneg (|b|-1),sq_nonneg (|c|-1),sq_abs a,sq_abs b,sq_abs c]

/-- Tercer momento del menor bajo la ley inducida al borrar una fila [momentos_d.tex, 21–25]. -/
theorem tercer_momento_borradoF2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
    ∀ (r : Fin (m+1)) (i j k : Fin n), i≠j → j≠k → i≠k →
      |mediaRect (fun R => productoCiclicoF2 (borrar r R) i j k)| ≤ C*n := by
  obtain ⟨N,C,hC,h⟩ := tercer_momento_Zbar_F2 hc0 hc
  refine ⟨N,C+57,by positivity,?_⟩
  intro n m hn hm hmn r i j k hij hjk hik
  have hn0 : 0 < (n:ℝ) := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hc0.le hh,Nat.cast_nonneg (α:=ℝ) m]
  have hs : m+1 < n := by
    have hcn : c*(n:ℝ) < n := by simpa using mul_lt_mul_of_pos_right hc hn0
    exact_mod_cast hmn.trans_lt hcn
  let W := fun R : Rect (m+1) n => productoCiclicoF2 (borrar r R) i j k
  let Z := fun R : Rect (m+1) n => Zbar R i j*Zbar R j k*Zbar R k i
  have hz := h n m hn hm hmn i j k hij hjk hik
  have hpt (R : Rect (m+1) n) : |W R-Z R| ≤ 9*((Zbar R i j)^2+(Zbar R j k)^2+(Zbar R k i)^2)+30 :=
    salto_producto _ _ _ _ _ _ (salto_centrado_borradoF2 r R hij hs)
      (salto_centrado_borradoF2 r R hjk hs) (salto_centrado_borradoF2 r R hik.symm hs)
  have hE := (abs_mediaRect_leF2 (fun R => W R-Z R)).trans (mediaRect_monoF2 hpt)
  have hsub : mediaRect (fun R => W R-Z R) = mediaRect W-mediaRect Z := by
    unfold mediaRect; rw [sum_sub_distrib,sub_div]
  simp only [hsub,mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hs.le] at hE
  change |mediaRect Z| ≤ _ at hz
  change |mediaRect W| ≤ _
  have hsum := abs_sub_le (mediaRect W) (mediaRect Z) 0
  simp only [sub_zero] at hsum
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  linarith [segundo_Zbar_F2 i j hij hm hs,segundo_Zbar_F2 j k hjk hm hs,
    segundo_Zbar_F2 k i hik.symm hm hs]

end Erdos725.Articulo2
