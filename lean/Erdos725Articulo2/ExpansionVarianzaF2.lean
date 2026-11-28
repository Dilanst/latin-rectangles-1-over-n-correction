import Erdos725Articulo2.VarianzaConstanteF2

open Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

/-- Desarrollo uniforme racional del término explícito en B1, con cota numérica del resto. -/
theorem expansion_B1_F2 {t u : ℝ} (ht0 : 0 ≤ t) (ht : t≤1) (hu : 0<u) (hu2 : u ≤ 1/2) :
    let v := t*(1-t)
    let L := v*(5*v-1)
    |v*(t-u)*(1-t+u)/(u*(1-u)^3)-2*t^3*(1-t+u)/(1-u)-v^2/u-L| ≤ 440*u := by
  intro v L
  let A := -v-3*v^2-2*t^3*(1-2*(1-t))+3*L
  let B := v^2-2*t^3*((1-t)-2)-3*L
  let D := -2*t^3+L
  have hv0 : 0≤v := mul_nonneg ht0 (sub_nonneg.mpr ht)
  have hv : v≤1 := mul_le_one₀ ht (sub_nonneg.mpr ht) (sub_le_self _ ht0)
  have hvs : v^2≤1 := pow_le_one₀ hv0 hv
  have ht3 : t^3≤1 := pow_le_one₀ ht0 ht
  have ht30 : 0≤t^3 := pow_nonneg ht0 _
  have hL : |L|≤6 := by
    rw [show L=v*(5*v-1) by rfl,abs_mul,abs_of_nonneg hv0]
    exact (mul_le_mul hv (abs_le.mpr ⟨by linarith,by linarith⟩ : |5*v-1|≤6) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h1 : |2*t^3*(1-2*(1-t))| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*t^3)]
    exact (mul_le_mul (show 2*t^3≤2 by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩ : |1-2*(1-t)|≤1)
      (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have h2 : |2*t^3*((1-t)-2)| ≤ 4 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*t^3)]
    exact (mul_le_mul (show 2*t^3≤2 by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩ : |(1-t)-2|≤2)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hA : |A|≤24 := by
    obtain ⟨hl,hh⟩ := abs_le.mp hL
    obtain ⟨hy,hy'⟩ := abs_le.mp h1
    dsimp only [A]; apply abs_le.mpr; constructor <;> linarith [sq_nonneg v]
  have hB : |B|≤23 := by
    obtain ⟨hl,hh⟩ := abs_le.mp hL
    obtain ⟨hy,hy'⟩ := abs_le.mp h2
    dsimp only [B]; apply abs_le.mpr; constructor <;> linarith [sq_nonneg v]
  have hD : |D|≤8 := by
    obtain ⟨hl,hh⟩ := abs_le.mp hL
    dsimp only [D]; apply abs_le.mpr; constructor <;> linarith
  have hpoly : |A+u*B+u^2*D| ≤ 55 := by
    have h := (abs_add_le (A+u*B) (u^2*D)).trans (add_le_add (abs_add_le A (u*B)) le_rfl)
    rw [abs_mul,abs_mul,abs_of_pos hu,abs_of_nonneg (sq_nonneg u)] at h
    linarith [mul_le_of_le_one_left (abs_nonneg B) (show u≤1 by linarith),
      mul_le_of_le_one_left (abs_nonneg D) (pow_le_one₀ hu.le (show u≤1 by linarith) : u^2≤1)]
  have hden : (1/2:ℝ)^3 ≤ (1-u)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hdn : 0<1-u := by linarith
  have hid : v*(t-u)*(1-t+u)/(u*(1-u)^3)-2*t^3*(1-t+u)/(1-u)-v^2/u-L =
      u*(A+u*B+u^2*D)/(1-u)^3 := by dsimp only [A,B,D,L,v]; field_simp; ring
  rw [hid,abs_div,abs_mul,abs_of_pos hu,abs_of_nonneg (pow_nonneg hdn.le 3)]
  exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hu.le) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden)).trans_eq (by ring)

theorem varianza_fina_de_B1_F2 {N h V C : ℝ} (hN : 2≤N) (hh : 1≤h) (hhN : h≤N)
    (hE : |(2*(N-1)/(h*(N-h+1)))*V -
      (2*((h-1)/(N-1))*(1-(h-1)/(N-1))-4*(h/N)^2/N)| ≤ C/(N*Real.sqrt N)) :
    let v := (h/N)*(1-h/N)
    |V-N*v^2-v*(5*v-1)| ≤ (C+440)/Real.sqrt N := by
  intro v
  let t := h/N
  let u := 1/N
  let l := 2*(N-1)/(h*(N-h+1))
  let F := 2*((h-1)/(N-1))*(1-(h-1)/(N-1))-4*t^2/N
  have hn : 0<N := by linarith
  have hn1 : 0<N-1 := by linarith
  have h0 : 0<h := by linarith
  have hd : 0<N-h+1 := by linarith
  have hl : 0<l := div_pos (by linarith) (mul_pos h0 hd)
  have hu : 0<u := one_div_pos.mpr hn
  have hu2 : u≤1/2 := (div_le_div_iff₀ hn (by norm_num)).mpr (by linarith)
  have ht0 : 0≤t := div_nonneg h0.le hn.le
  have ht : t≤1 := (div_le_one hn).mpr hhN
  have hs : 0<Real.sqrt N := Real.sqrt_pos.mpr hn
  have hsq := Real.sq_sqrt hn.le
  have hs1 : 1≤Real.sqrt N := Real.one_le_sqrt.mpr (by linarith)
  have hsN : Real.sqrt N ≤ N := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hlinv : 1/l ≤ N := by
    apply (div_le_iff₀ hl).mpr
    change 1≤N*(2*(N-1)/(h*(N-h+1)))
    rw [← mul_div_assoc, le_div_iff₀ (mul_pos h0 hd)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hhN) (sub_nonneg.mpr hh),sq_nonneg (N-h)]
  have herr : |V-F/l| ≤ C/Real.sqrt N := by
    rw [show V-F/l=(1/l)*(l*V-F) by field_simp,abs_mul,abs_of_pos (one_div_pos.mpr hl)]
    exact (mul_le_mul hlinv hE (abs_nonneg _) hn.le).trans_eq (by field_simp)
  have hfall := expansion_B1_F2 ht0 ht hu hu2
  have hdn : 1-u≠0 := by linarith
  have hform : F/l = v*(t-u)*(1-t+u)/(u*(1-u)^3)-2*t^3*(1-t+u)/(1-u) := by
    dsimp only [F,l,u,t,v]; field_simp; ring
  change |v*(t-u)*(1-t+u)/(u*(1-u)^3)-2*t^3*(1-t+u)/(1-u)-v^2/u-v*(5*v-1)| ≤ _ at hfall
  rw [← hform,show v^2/u=N*v^2 by dsimp [u]; field_simp] at hfall
  have hlast := abs_add_le (V-F/l) (F/l-N*v^2-v*(5*v-1))
  rw [show V-F/l+(F/l-N*v^2-v*(5*v-1))=V-N*v^2-v*(5*v-1) by ring] at hlast
  calc
    _ ≤ _ := hlast
    _ ≤ C/Real.sqrt N+440*u := add_le_add herr hfall
    _ ≤ C/Real.sqrt N+440*(1/Real.sqrt N) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hs hsN) (by norm_num)) _
    _ = _ := by ring

end Erdos725.Articulo2
