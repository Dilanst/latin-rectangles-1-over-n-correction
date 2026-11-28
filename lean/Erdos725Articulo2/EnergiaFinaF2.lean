import Erdos725Articulo2.MediaEpsilonOrdenDosF2
import Erdos725Articulo2.ErrorCubicoF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

/-- Del resto de orden n⁻¹ᐟ² de un codegrado al resto de orden n³ᐟ² en la energía física. -/
theorem energia_de_varianza_finaF2 {m n : ℕ} (hn : 2≤n) (hm : m<n) {C : ℝ} (hC : 0≤C)
    (hvar : ∀ i j : Fin n, i≠j → let v := ((m:ℝ)/n)*(1-(m:ℝ)/n)
      |mediaLat m n (fun R => ((Codigo R i j:ℝ)-m*((m:ℝ)-1)/((n:ℝ)-1))^2) -
        n*v^2-v*(5*v-1)| ≤ C/Real.sqrt n) :
    let v := ((m:ℝ)/n)*(1-(m:ℝ)/n)
    let L := v*(5*v-1)
    |mediaLat m n Energia-(n:ℝ)^3*v^2-(n:ℝ)^2*L| ≤ (C+8)*n*Real.sqrt n := by
  intro v L
  let N := (n:ℝ)
  have hn2 : 2≤N := by dsimp only [N]; exact_mod_cast hn
  have hn0 : 0<N := by linarith
  have hN1 : 0<N-1 := by linarith
  have hs : 0<Real.sqrt N := Real.sqrt_pos.mpr hn0
  have hs1 : 1≤Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
  have hs2 := Real.sq_sqrt hn0.le
  let u := (m:ℝ)*((n:ℝ)-m)/((n:ℝ)*((n:ℝ)-1))
  let A := N*v^2+L+u^2
  have ht0 : 0 ≤ (m:ℝ)/n := by positivity
  have ht1 : (m:ℝ)/n ≤ 1 := (div_le_one (show 0<(n:ℝ) from hn0)).mpr (by exact_mod_cast hm.le)
  have hv0 : 0 ≤ v := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  have hv1 : v≤1 := mul_le_one₀ ht1 (sub_nonneg.mpr ht1) (sub_le_self _ ht0)
  have hL : |L|≤6 := by
    change |v*(5*v-1)|≤6
    rw [abs_mul,abs_of_nonneg hv0]
    exact (mul_le_mul hv1 (abs_le.mpr ⟨by linarith,by linarith⟩ : |5*v-1|≤6) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hu : u=v*N/(N-1) := by dsimp only [u,v,N]; field_simp
  let X (i j : Fin n) := mediaLat m n (fun R => ((Codigo R i j:ℝ)-(m:ℝ)^2/n)^2)
  have hx (i j : Fin n) (hij : i≠j) : |X i j-A| ≤ C/Real.sqrt N := by
    dsimp only [X]; rw [media_codigo_trasladada hm hn i j hij]
    have hh := hvar i j hij
    change |_+u^2-(N*v^2+L+u^2)| ≤ _
    convert hh using 2
    ring
  have hsz (z : ℝ) : (∑ i : Fin n,∑ _j ∈ univ.erase i,z)=N*(N-1)*z := by
    simp [N,card_erase_of_mem,Nat.cast_sub (show 1≤n by omega)]; ring
  have hF : mediaLat m n Energia = ∑ i,∑ j ∈ univ.erase i, X i j := by
    dsimp only [X,mediaLat,Energia]
    simp only [← sum_div]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hrough : |mediaLat m n Energia-N*(N-1)*A| ≤ N*(N-1)*(C/Real.sqrt N) := by
    rw [hF,← hsz A,← hsz (C/Real.sqrt N),← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i _
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => hx i j (ne_of_mem_erase hj).symm)
  have hid : N*(N-1)*A-N^3*v^2-N^2*L=N*(N/(N-1)*v^2-L) := by dsimp only [A]; rw [hu]; field_simp; ring
  have hrat : N/(N-1)≤2 := (div_le_iff₀ hN1).mpr (by linarith)
  have ht : |N*(N-1)*A-N^3*v^2-N^2*L| ≤ N*8 := by
    rw [hid,abs_mul,abs_of_pos hn0]
    apply mul_le_mul_of_nonneg_left _ hn0.le
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (by positivity : 0≤N/(N-1)*v^2)]
    linarith [mul_le_mul hrat (pow_le_one₀ hv0 hv1 : v^2≤1) (sq_nonneg _) (by norm_num)]
  have herr : N*(N-1)*(C/Real.sqrt N) ≤ C*N*Real.sqrt N := calc
    _ ≤ N*N*(C/Real.sqrt N) := by gcongr; linarith
    _ = _ := by field_simp; nlinarith [hs2]
  have hshift : N*8 ≤ 8*N*Real.sqrt N := by nlinarith [mul_le_mul_of_nonneg_left hs1 hn0.le]
  have hi := abs_add_le (mediaLat m n Energia-N*(N-1)*A) (N*(N-1)*A-N^3*v^2-N^2*L)
  rw [show mediaLat m n Energia-N*(N-1)*A+(N*(N-1)*A-N^3*v^2-N^2*L) =
      mediaLat m n Energia-N^3*v^2-N^2*L by ring] at hi
  change _ ≤ (C+8)*N*Real.sqrt N
  linarith [hrough.trans herr,ht.trans hshift]

end Erdos725.Articulo2
