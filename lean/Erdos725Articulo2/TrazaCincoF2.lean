import Erdos725Articulo2.ApFinal
import Erdos725Articulo2.TrazaCubicaUniforme

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

/-- Coeficiente asintótico del observable de tres columnas [momentos_e.tex, prop:T3]. -/
def MomentoCiclicoPrincipal : Prop :=
  ∀ c : ℝ, 0<c → c<1 → ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 2 ≤ m →
    (m:ℝ) ≤ c*n → ∀ i j k : Fin n, i≠j → j≠k → i≠k →
    |mediaLat m n (fun R => productoCiclicoF2 R i j k)-
      (n:ℝ)*(((m:ℝ)/n)*(1-(m:ℝ)/n))^3| ≤ C*Real.sqrt n

/-- Coeficiente 5 con resto uniforme O(n⁻⁵⸍²) [momentos_e.tex, cor:traza3]. -/
def MediaTrazaCubicaCinco : Prop :=
  ∀ c : ℝ, 0<c → c<1 → ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m →
    (m:ℝ) ≤ c*n → |mediaLat m n (fun R => (((Centrada R)ᵀ*Centrada R)^3).trace) -
      5*(Razon m n)^3/(n:ℝ)^2| ≤ C/(n:ℝ)^((5:ℝ)/2)

private theorem media_energia_exacta {m n : ℕ} (hm : m<n) :
    mediaLat m n (fun R => (((Centrada R)ᵀ*Centrada R)^2).trace) =
    (Razon m n)^2/n + mediaLat m n Energia/((n:ℝ)-m)^4 := by
  have hL : (L m n:ℝ) ≠ 0 := by exact_mod_cast (L_pos m n hm.le).ne'
  unfold mediaLat
  rw [sum_congr (s₁ := Lat m n) rfl
    (fun R hR => traza_gram_cuadrado (σ:=R) (mem_filter.mp hR).2 hm)]
  simp only [sum_add_distrib, sum_const,nsmul_eq_mul,← sum_div]
  change ((L m n:ℝ)*_+_)/_ = _
  field_simp

private theorem un_producto {n : ℕ} (hn : 1 ≤ n) (i j k : Fin n) (hij : i≠j) (hjk : j≠k) (hik : i≠k) :
    |mediaLat 1 n (fun R => productoCiclicoF2 R i j k)| ≤ 1 := by
  have h (R : Fin 1 → Equiv.Perm (Fin n)) (a b : Fin n) (hab : a≠b) : Codigo R a b=0 := by
    simp [Codigo,Simbolos,hab]
  simp only [productoCiclicoF2,codigoCentradoF2,h _ _ _ hij,h _ _ _ hjk,h _ _ _ hik.symm,
    Nat.cast_zero,Nat.cast_one,one_pow,zero_sub]
  rw [media_subtipo]
  change |mediaRect (fun _ : Rect 1 n => _)| ≤ _
  rw [mediaRect_constF2 hn,abs_mul,abs_mul,abs_neg]
  have h' : |(1:ℝ)/n| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by exact_mod_cast (show 0<n by omega))).mpr (by exact_mod_cast hn)
  calc
    _ ≤ (1:ℝ)*1*1 := by gcongr
    _ = _ := by norm_num

private theorem normaliza_cinco {N d g v Q X tr M E A : ℝ} (hN : 3≤N) (hd : 0<d)
    (hdM : N ≤ M*d) (hg : 0≤g) (hgM : g≤M) (hv : 0≤v) (hv1 : v≤1)
    (hE : 0≤E)
    (hmain : N^3*(N*v^3)/d^6 = g^3/N^2)
    (hQ : |Q-g^2/N| ≤ E/N^2) (hX : |X-N*v^3| ≤ A*Real.sqrt N)
    (htr : tr = g^3/N^2 + (3*g/N)*Q + (N*(N-1)*(N-2)*X)/d^6) :
    |tr-5*g^3/N^2| ≤ (3*M*E+(A+3)*M^6)/N^((5:ℝ)/2) := by
  have hN0 : 0<N := by linarith
  have hM : 0≤M := hg.trans hgM
  let u := N*(N-1)*(N-2)
  have hu0 : 0≤u := by dsimp [u]; positivity [show 0≤N-1 by linarith,show 0≤N-2 by linarith]
  have hu : u≤N^3 := by dsimp [u]; nlinarith [mul_nonneg hN0.le (show 0≤3*N-2 by linarith)]
  have hu' : N^3-u ≤ 3*N^2 := by dsimp [u]; nlinarith
  have hd6 := pow_pos hd 6
  have hratio : N^6/d^6 ≤ M^6 := by
    rw [div_le_iff₀ hd6,← mul_pow]
    exact pow_le_pow_left₀ hN0.le hdM 6
  let f := N^3*u/d^6
  let e := (N^3-u)*N^4/d^6
  have hf : 0≤f := by dsimp [f]; positivity
  have hef : 0≤e := by dsimp [e]; positivity [sub_nonneg.mpr hu]
  have hfu : f≤M^6 := by
    apply le_trans _ hratio
    apply div_le_div_of_nonneg_right _ hd6.le
    calc
      _ ≤ N^3*N^3 := by gcongr
      _ = _ := by ring
  have heu : e≤3*M^6 := by
    calc
      _ ≤ 3*N^2*N^4/d^6 := by dsimp only [e]; gcongr
      _ = 3*(N^6/d^6) := by ring
      _ ≤ _ := by gcongr
  have heq : N^3*(tr-5*g^3/N^2) =
      3*g*(N^2*(Q-g^2/N)) + f*(X-N*v^3) - e*v^3 := by
    rw [htr]
    dsimp only [f,e,u]
    linear_combination (norm := (field_simp; ring)) N^3*hmain
  have hs : 1 ≤ Real.sqrt N := (Real.le_sqrt' zero_lt_one).mpr (by linarith)
  have hQ' : |N^2*(Q-g^2/N)|≤E := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
    exact (le_div_iff₀ (pow_pos hN0 _)).mp hQ
  have hp : N^((5:ℝ)/2)*Real.sqrt N=N^3 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hN0]
    norm_num
  have norm : |N^3*(tr-5*g^3/N^2)| ≤ (3*M*E+(A+3)*M^6)*Real.sqrt N := by
    rw [heq]
    calc
      _ ≤ |3*g*(N^2*(Q-g^2/N))|+|f*(X-N*v^3)|+|e*v^3| :=
        (abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)
      _ ≤ 3*M*E+M^6*(A*Real.sqrt N)+3*M^6*1 := by
        simp only [abs_mul,abs_of_nonneg hg,abs_of_nonneg hf,abs_of_nonneg hef,
          abs_of_nonneg (show (0:ℝ) ≤ 3 by norm_num),abs_of_nonneg (pow_nonneg hv 3)]
        rw [abs_mul] at hQ'
        gcongr
        exact pow_le_one₀ hv hv1
      _ ≤ _ := by
        nlinarith [mul_nonneg (mul_nonneg hM hE) (sub_nonneg.mpr hs),
          mul_nonneg (pow_nonneg hM 6) (sub_nonneg.mpr hs)]
  rw [abs_mul,abs_of_pos (pow_pos hN0 _),← hp] at norm
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hN0 _)).mpr
  apply (mul_le_mul_iff_of_pos_right (Real.sqrt_pos.mpr hN0)).mp
  convert norm using 1
  ring

/-- La identidad de la traza y la precisión constante de la varianza dan el
coeficiente 5 a partir del coeficiente del producto cíclico asociado. -/
theorem traza_cinco_del_momentoF2 (hT : MomentoCiclicoPrincipal) : MediaTrazaCubicaCinco := by
  intro c hc0 hc
  obtain ⟨NE,E,hE,hε⟩ := media_epsilon_orden_dos_de_R0 R0 c hc0 hc
  obtain ⟨NT,A,hA,hT⟩ := hT c hc0 hc
  let M := 1/(1-c)
  have hM : 0≤M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  refine ⟨max 3 (max NE NT),3*M*E+(A+2+3)*M^6,by positivity,?_⟩
  intro n m hn hm hmc
  have hn3 : 3 ≤ n := by omega
  have hnR : 3 ≤ (n:ℝ) := by exact_mod_cast hn3
  have hn0 : 0 < (n:ℝ) := by linarith
  have hmn : m < n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0] : c*n < (n:ℝ))
  have hmR : (m:ℝ)<n := by exact_mod_cast hmn
  let d := (n:ℝ)-m
  have hd : 0<d := sub_pos.mpr hmR
  have hdM : (n:ℝ) ≤ M*d := by
    dsimp [M,d]; rw [one_div,← div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hc)]; linarith
  let g := Razon m n
  let x := (m:ℝ)/n
  let v := x*(1-x)
  have hx0 : 0≤x := by dsimp [x]; positivity
  have hx : x ≤ 1 := (div_le_one hn0).mpr hmR.le
  have hv0 : 0≤v := mul_nonneg hx0 (sub_nonneg.mpr hx)
  have hv : v≤1 := by dsimp [v]; nlinarith [sq_nonneg x]
  have hg0 : 0≤g := div_nonneg (Nat.cast_nonneg _) hd.le
  have hg : g≤M := (div_le_iff₀ hd).mpr (hmR.le.trans hdM)
  let Q := mediaLat m n Energia/d^4
  have hQ : |Q-g^2/n| ≤ E/(n:ℝ)^2 := by
    have he := hε n m (by omega) hm hmc
    rw [media_energia_exacta hmn] at he
    convert he using 2
    dsimp [Q,g,d]
    ring
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  have hij : i≠j := by intro h; have := congrArg Fin.val h; norm_num [i,j] at this
  have hjk : j≠k := by intro h; have := congrArg Fin.val h; norm_num [j,k] at this
  have hik : i≠k := by intro h; have := congrArg Fin.val h; norm_num [i,k] at this
  let X := mediaLat m n (fun R => productoCiclicoF2 R i j k)
  have hs : 1 ≤ Real.sqrt (n:ℝ) := (Real.le_sqrt' zero_lt_one).mpr (by linarith)
  have hX : |X-(n:ℝ)*v^3| ≤ (A+2)*Real.sqrt n := by
    by_cases hm2 : 2 ≤ m
    · exact (hT n m (by omega) hm2 hmc i j k hij hjk hik).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    · have hm1 : m=1 := by omega
      subst m
      have hu := un_producto (show 1 ≤ n by omega) i j k hij hjk hik
      have hnx : (n:ℝ)*x=1 := by dsimp [x]; norm_cast; field_simp
      have h1 : v ≤ x := by dsimp [v]; nlinarith [sq_nonneg x]
      have hcube : (n:ℝ)*v^3 ≤ 1 := by
        apply le_trans _ hnx.le
        apply mul_le_mul_of_nonneg_left _ hn0.le
        calc
          _ ≤ v^1 := pow_le_pow_of_le_one hv0 hv (by decide : 1 ≤ 3)
          _ ≤ x := by simpa using h1
      apply (abs_sub X ((n:ℝ)*v^3)).trans
      rw [abs_of_nonneg (mul_nonneg hn0.le (pow_nonneg hv0 _))]
      change |X| ≤ 1 at hu
      nlinarith [mul_nonneg hA (Real.sqrt_nonneg (n:ℝ))]
  have hmain : (n:ℝ)^3*((n:ℝ)*v^3)/d^6 = g^3/(n:ℝ)^2 := by
    dsimp [v,x,d,g,Razon]
    field_simp
  apply normaliza_cinco hnR hd hdM hg0 hg hv0 hv hE hmain hQ hX
  simpa only [Nat.cast_sub (show 1≤n by omega),Nat.cast_sub (show 2≤n by omega),
    Nat.cast_one,Nat.cast_ofNat] using media_traza_gram_cubica hmn i j k hij hik hjk


end Erdos725.Articulo2
