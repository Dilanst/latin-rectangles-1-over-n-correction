import Erdos725Articulo2.CuentaCiclosLatinosE

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Primera ley del lema de los momentos de c₄ bajo el soporte de un rectángulo latino uniforme. -/
theorem momento_cuatro_latinoE (a : ℕ) (ha : 2 ≤ a) :
    ∃ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    |mediaLatina (n:=n) a (fun G => (ciclosCuatro G:ℝ))-(((a:ℝ)-1)^4+((a:ℝ)-1))/4| ≤ K/(n:ℝ) := by
  obtain ⟨N,C,hC,h⟩ := masa_ciclo_coloreado_latinoE a (by omega)
  let G : ℝ := (coloresPropiosCuatroE a).card
  have hG : 0 ≤ G := Nat.cast_nonneg _
  refine ⟨N+2,(C+1)*G,by positivity,?_⟩
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  let P := paresAscendentesE (univ : Finset (Fin n))
  let B := coloresPropiosCuatroE a
  let Z : ℝ := P.card
  let f (p q : Fin n×Fin n) (b : ColoresCuatroE a) :=
    proporcion (univ.filter (realizaCicloE b p.1 p.2 q.1 q.2)) (Lat a n)
  let H := ∑ p∈P,∑ q∈P,∑ b∈B, f p q b
  have hZ : Z=(n:ℝ)*((n:ℝ)-1)/2 := by
    have hc := Nat.choose_two_right (n:=n)
    have h2 : n.choose 2 * 2 = n*(n-1) := by
      have hd := Nat.two_dvd_mul_sub_one n
      omega
    dsimp only [Z,P]; rw [card_pares_ascendentesE,card_univ,Fintype.card_fin]
    apply (eq_div_iff (by norm_num : (2:ℝ)≠0)).mpr
    convert congrArg (fun x : ℕ => (x:ℝ)) h2 using 1 <;> push_cast [Nat.cast_sub (by omega : 1 ≤ n)] <;> ring_nf
  let g (p q : Fin n×Fin n) (b : ColoresCuatroE a) := (n:ℝ)^4*f p q b-1
  have hp (p) (hp : p∈P) (q) (hq : q∈P) (b) (hb : b∈B) : |g p q b| ≤ C/(n:ℝ) :=
    h n (by omega) b (mem_filter.mp hb).2 _ _ _ _ (pertenece_par_ascendenteE.mp hp).2.ne (pertenece_par_ascendenteE.mp hq).2.ne
  have hs : |∑ p∈P,∑ q∈P,∑ b∈B, g p q b| ≤ ∑ _p∈P,∑ _q∈P,∑ _b∈B, C/(n:ℝ) := by
    apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro p hP
    apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro q hQ
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (hp p hP q hQ))
  have he : (∑ p∈P,∑ q∈P,∑ b∈B, g p q b)=(n:ℝ)^4*H-Z^2*G := by
    simp only [g,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,H,Z,G,B]; ring
  rw [he] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  change |(n:ℝ)^4*H-Z^2*G| ≤ Z*(Z*(G*(C/n))) at hs
  let t := Z^2/(n:ℝ)^4
  have ht : t=(1-1/(n:ℝ))^2/4 := by dsimp only [t]; rw [hZ]; field_simp; ring
  have hinv : 1/(n:ℝ) ≤ 1 := (div_le_one hn0).mpr hn1
  have hi0 : 0 ≤ 1/(n:ℝ) := by positivity
  have ht1 : t ≤ 1 := by rw [ht]; nlinarith [mul_nonneg hi0 (sub_nonneg.mpr hinv)]
  have ht2 : |t-1/4| ≤ 1/(n:ℝ) := by
    rw [ht]; apply abs_le.mpr; constructor <;> nlinarith only [hi0,sq_nonneg (1/(n:ℝ)),mul_nonneg hi0 (sub_nonneg.mpr hinv)]
  have hres : |H-t*G| ≤ t*(G*(C/n)) := by
    have hh := div_le_div_of_nonneg_right hs (show 0 ≤ (n:ℝ)^4 by positivity)
    have heq : |(n:ℝ)^4*H-Z^2*G|/(n:ℝ)^4=|H-t*G| := by
      have h1 : ((n:ℝ)^4*H-Z^2*G)/(n:ℝ)^4=H-t*G := by dsimp only [t]; field_simp
      rw [←h1,abs_div,abs_of_pos (pow_pos hn0 4 : 0<(n:ℝ)^4)]
    rw [heq] at hh
    exact hh.trans_eq (by dsimp [t]; ring)
  rw [media_latina_como_coloresE,←numero_colores_propiosE]
  change |H-G/4| ≤ _
  calc
    _ ≤ |H-t*G|+|t*G-G/4| := abs_sub_le _ _ _
    _ ≤ t*(G*(C/n))+(1/(n:ℝ))*G := add_le_add hres (by
      rw [show t*G-G/4=(t-1/4)*G by ring,abs_mul,abs_of_nonneg hG]
      exact mul_le_mul_of_nonneg_right ht2 hG)
    _ ≤ 1*(G*(C/n))+(1/(n:ℝ))*G := add_le_add (mul_le_mul_of_nonneg_right ht1 (by positivity)) le_rfl
    _ = _ := by ring

end Erdos725.Articulo2
