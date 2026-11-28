import Erdos725Articulo2.CuentaCiclosPuntosE
import Erdos725Articulo2.MomentoCuatroLatinoE
import Erdos725Articulo2.ExtensionFija

open Finset

namespace Erdos725.Articulo2

private theorem convertir_escala {n : ℕ} (hn : 2 ≤ n) (Z G H C : ℝ) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hZ : Z=(n:ℝ)*((n:ℝ)-1)/2) (hs : |(n:ℝ)^4*H-Z^2*G| ≤ Z*(Z*(G*(C/n)))) :
    |H-G/4| ≤ (C+1)*G/(n:ℝ) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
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
  calc
    _ ≤ |H-t*G|+|t*G-G/4| := abs_sub_le _ _ _
    _ ≤ t*(G*(C/n))+(1/(n:ℝ))*G := add_le_add hres (by
      rw [show t*G-G/4=(t-1/4)*G by ring,abs_mul,abs_of_nonneg hG]
      exact mul_le_mul_of_nonneg_right ht2 hG)
    _ ≤ 1*(G*(C/n))+(1/(n:ℝ))*G := add_le_add (mul_le_mul_of_nonneg_right ht1 (by positivity)) le_rfl
    _ = _ := by ring

/-- Segunda ley, bajo la positividad eventual de O'Neil para las biyecciones simples. -/
theorem momento_cuatro_uniformeE (hO : HipONeilSimpleE) (a : ℕ) (ha : 2 ≤ a) :
    ∃ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    |mediaUniforme (n:=n) a (fun G => (ciclosCuatro G:ℝ))-((a:ℝ)-1)^4/4| ≤ K/(n:ℝ) := by
  obtain ⟨N,C,hC,h⟩ := masa_ciclo_puntosE hO a ha
  let B := opcionesPuertosE a
  let G : ℝ := B.card
  have hG : 0 ≤ G := Nat.cast_nonneg _
  have ha0 : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  refine ⟨N+2,(C+1)*G/(a:ℝ)^4,by positivity,?_⟩
  intro n hn
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let P := paresAscendentesE (univ : Finset (Fin n))
  let Z : ℝ := P.card
  let f (p q : Fin n×Fin n) (w : PuertosCuatroE a) :=
    proporcion (univ.filter (realizaPuertosE w p.1 p.2 q.1 q.2)) (configuracionesSimplesE a n)
  let H := ∑ p∈P,∑ q∈P,∑ w∈B, f p q w
  have hZ : Z=(n:ℝ)*((n:ℝ)-1)/2 := by
    have hc := Nat.choose_two_right (n:=n)
    have h2 : n.choose 2 * 2 = n*(n-1) := by
      have hd := Nat.two_dvd_mul_sub_one n
      omega
    dsimp only [Z,P]; rw [card_pares_ascendentesE,card_univ,Fintype.card_fin]
    apply (eq_div_iff (by norm_num : (2:ℝ)≠0)).mpr
    convert congrArg (fun x : ℕ => (x:ℝ)) h2 using 1 <;> push_cast [Nat.cast_sub (by omega : 1 ≤ n)] <;> ring_nf
  let g (p q : Fin n×Fin n) (b : PuertosCuatroE a) := ((n:ℝ)*a)^4*f p q b-1
  have hp (p) (hp : p∈P) (q) (hq : q∈P) (b) (hb : b∈B) : |g p q b| ≤ C/(n:ℝ) :=
    h n (by omega) b hb _ _ _ _ (pertenece_par_ascendenteE.mp hp).2.ne (pertenece_par_ascendenteE.mp hq).2.ne
  have hs : |∑ p∈P,∑ q∈P,∑ b∈B, g p q b| ≤ ∑ _p∈P,∑ _q∈P,∑ _b∈B, C/(n:ℝ) := by
    apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro p hP
    apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro q hQ
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (hp p hP q hQ))
  have he : (∑ p∈P,∑ q∈P,∑ b∈B, g p q b)=(n:ℝ)^4*((a:ℝ)^4*H)-Z^2*G := by
    simp only [g,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,H,Z,G]; ring
  rw [he] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  have heq := convertir_escala (n:=n) (by omega) Z G ((a:ℝ)^4*H) C hG hC hZ hs
  have hh : G=((a:ℝ)*((a:ℝ)-1))^4 := card_opciones_puertosE a
  rw [media_uniforme_como_puertosE]
  change |H-((a:ℝ)-1)^4/4| ≤ _
  have habs : |(a:ℝ)^4*H-G/4|=(a:ℝ)^4*|H-((a:ℝ)-1)^4/4| := by
    rw [hh,show (a:ℝ)^4*H-((a:ℝ)*(a-1))^4/4=(a:ℝ)^4*(H-((a:ℝ)-1)^4/4) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)^4)]
  rw [habs] at heq
  calc
    _ ≤ ((C+1)*G/(n:ℝ))/(a:ℝ)^4 := (le_div_iff₀ (pow_pos ha0 4)).mpr (by simpa only [mul_comm (a:ℝ) _ , mul_comm ((a:ℝ)^4) _] using heq)
    _ = _ := by ring

/-- Los dos momentos requeridos en E con la única entrada de O'Neil. -/
theorem momentos_cuatro_de_ONeilE (hO : HipONeilSimpleE) : HipMomentosCuatro := by
  intro a ha
  obtain ⟨N,C,hC,hL⟩ := momento_cuatro_latinoE a ha
  obtain ⟨M,D,hD,hU⟩ := momento_cuatro_uniformeE hO a ha
  refine ⟨max N M,C+D,by positivity,?_⟩
  intro n hn
  exact ⟨(hL n (by omega)).trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)),
    (hU n (by omega)).trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩

theorem extension_fija_de_ONeilE (hExp : HipExpansionUnaFila) (hO : HipONeilSimpleE) : TeoremaE :=
  extension_fija_condicional hExp (momentos_cuatro_de_ONeilE hO)

end Erdos725.Articulo2
