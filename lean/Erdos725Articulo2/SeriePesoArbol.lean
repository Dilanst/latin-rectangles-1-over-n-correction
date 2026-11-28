import Erdos725Articulo2.CotasPaseosArbol

open Filter Finset
namespace Erdos725.Articulo2

noncomputable def terminoArbolE (a n : ℕ) (s : ℝ) (q : ℕ) : ℝ :=
  (paseosArbol a (2*(q+1)) 0 : ℝ) / ((q:ℝ)+1) * (s/(n:ℝ))^(q+1)

noncomputable def accionArbolE (a n : ℕ) (s : ℝ) := (n:ℝ)*∑' q : ℕ, terminoArbolE a n s q

private theorem dif_potencia_ocho {s : ℝ} (h0 : 0≤s) (h8 : s≤8) (q : ℕ) :
    |s^(q+1)-1|≤((q:ℝ)+1)*8^q*|s-1| := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show s^(q+1+1)-1=s*(s^(q+1)-1)+(s-1) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg h0]
    apply (add_le_add (mul_le_mul h8 ih (abs_nonneg _) (by norm_num)) le_rfl).trans
    push_cast
    rw [pow_succ]
    have hle : (1:ℝ)≤8^q := one_le_pow₀ (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hle (abs_nonneg (s-1)),abs_nonneg (s-1),
      mul_nonneg (sub_nonneg.mpr hle) (abs_nonneg (s-1))]

private theorem cotas_termino_arbol {a n : ℕ} (hn : 0<n) {s : ℝ} (h0 : 0≤s) (h8 : s≤8) (q : ℕ) :
    let N := (n:ℝ)
    let D := (4:ℝ)*a
    let R := 8*D/N
    0≤terminoArbolE a n s q ∧ terminoArbolE a n s q ≤ D*s/N*R^q ∧
      |terminoArbolE a n s q-terminoArbolE a n 1 q|≤D*|s-1|/N*R^q := by
  let N := (n:ℝ)
  let D := (4:ℝ)*a
  let m := (paseosArbol a (2*(q+1)) 0 : ℝ)
  have hN : 0<N := by dsimp [N]; exact_mod_cast hn
  have hD : 0≤D := by dsimp [D]; positivity
  have hm : m≤D^(q+1) := by dsimp [m,D]; exact_mod_cast cota_momento_arbol a (q+1)
  have hmq : 0 ≤ m := Nat.cast_nonneg _
  have hq : 0<(q:ℝ)+1 := by positivity
  let C := m/((q:ℝ)+1)/N^(q+1)
  have hC : 0≤C := by dsimp [C]; positivity
  have hden : 0<N^(q+1) := pow_pos hN _
  have ht (x : ℝ) : terminoArbolE a n x q=C*x^(q+1) := by dsimp [terminoArbolE,C,m,N]; ring
  dsimp only
  rw [ht s,ht 1,one_pow,mul_one,←mul_sub_one,abs_mul,abs_of_nonneg hC]
  refine ⟨mul_nonneg hC (pow_nonneg h0 _),?_,?_⟩
  · have hCop : C≤D^(q+1)/N^(q+1) := div_le_div_of_nonneg_right
        ((div_le_self hmq (by linarith [Nat.cast_nonneg (α:=ℝ) q])).trans hm) hden.le
    rw [pow_succ s]
    apply (mul_le_mul hCop (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h8 q) h0)
      (mul_nonneg (pow_nonneg h0 _) h0) (by positivity)).trans_eq
    simp only [pow_succ,div_pow,mul_pow]; dsimp only [D,N]; ring
  · apply (mul_le_mul_of_nonneg_left (dif_potencia_ocho h0 h8 q) hC).trans
    have hid : C*(((q:ℝ)+1)*8^q*|s-1|)=m/N^(q+1)*(8^q*|s-1|) := by dsimp [C]; field_simp
    rw [hid]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm hden.le)
      (mul_nonneg (by positivity) (abs_nonneg _))).trans_eq (by simp only [pow_succ,div_pow,mul_pow]; dsimp only [D,N]; ring)

theorem cota_accion_arbolE {a n : ℕ} (ha : 2≤a) (hn : 128*a≤n) {s : ℝ} (hs : 0≤s) (hs' : s≤8) :
    0≤accionArbolE a n s ∧ accionArbolE a n s≤(16/3:ℝ)*a*s ∧
    |accionArbolE a n s-accionArbolE a n 1|≤(16/3:ℝ)*a*|s-1| := by
  let N := (n:ℝ)
  let D := (4:ℝ)*a
  let r := 8*D/N
  have hn0 : 0<n := by omega
  have hN : 0<N := by dsimp [N]; exact_mod_cast hn0
  have hD : 0≤D := by dsimp [D]; positivity
  have hr : 0≤r := by dsimp [r]; positivity
  have hr' : r≤1/4 := by
    apply (div_le_iff₀ hN).mpr
    dsimp [D,N]
    have hh : 128*(a:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hge := hasSum_geometric_of_lt_one hr (lt_of_le_of_lt hr' (by norm_num))
  have hinv : (1-r)⁻¹≤4/3 := by rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0<1-r)]; linarith
  have sumS x (h : 0≤x) (h' : x≤8) : Summable (terminoArbolE a n x) :=
    Summable.of_nonneg_of_le (fun q => (cotas_termino_arbol hn0 h h' q).1)
      (fun q => (cotas_termino_arbol hn0 h h' q).2.1) ((hge.mul_left (D*x/N)).summable)
  have bound x (hx : 0≤x) : N*(D*x/N*(1-r)⁻¹)≤(16/3:ℝ)*a*x := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity : 0≤D*x/N)) hN.le).trans_eq
    dsimp [D,N]; field_simp; ring
  have hS := sumS s hs hs'
  have h1 := sumS 1 (by norm_num) (by norm_num)
  refine ⟨mul_nonneg hN.le (tsum_nonneg fun q => (cotas_termino_arbol hn0 hs hs' q).1),?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (hasSum_le (fun q => (cotas_termino_arbol hn0 hs hs' q).2.1) hS.hasSum (hge.mul_left (D*s/N))) hN.le).trans (bound s hs)
  · unfold accionArbolE
    rw [←mul_sub,abs_mul,abs_of_nonneg hN.le]
    have hsub := hS.hasSum.sub h1.hasSum
    have hdom := hge.mul_left (D*|s-1|/N)
    have hAbs : |∑' q, terminoArbolE a n s q-∑' q, terminoArbolE a n 1 q| ≤ D*|s-1|/N*(1-r)⁻¹ := by
      apply abs_le.mpr
      constructor
      · exact hasSum_le (fun q => (abs_le.mp (cotas_termino_arbol hn0 hs hs' q).2.2).1) hdom.neg hsub
      · exact hasSum_le (fun q => (abs_le.mp (cotas_termino_arbol hn0 hs hs' q).2.2).2) hsub hdom
    exact (mul_le_mul_of_nonneg_left hAbs hN.le).trans (bound _ (abs_nonneg _))

end Erdos725.Articulo2
