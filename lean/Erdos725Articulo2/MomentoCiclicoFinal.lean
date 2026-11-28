import Erdos725Articulo2.MixtoPrincipalF2
import Erdos725Articulo2.TrazaCincoF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila
namespace Erdos725.Articulo2

private theorem lambda_principal {m n : ℕ} (hm : 1  ≤  m) (hmn : m+1<n) :
    let x := ((m:ℝ)+1)/n
    0<lambda m n ∧ 1/lambda m n  ≤  n ∧ |2/lambda m n-(n:ℝ)*(x*(1-x))|  ≤  2 := by
  let a := (m:ℝ)+1
  let d := (n:ℝ)-m
  let x := a/n
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hN : 0<(n:ℝ) := by linarith
  have ha : 0<a := by dsimp [a]; positivity
  have han : a ≤ n := by dsimp [a]; exact_mod_cast hmn.le
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hdn : d  ≤  (n:ℝ)-1 := by dsimp [d]; linarith
  have hl : 0<lambda m n := div_pos (by linarith) (mul_pos ha hd)
  have he : 2/lambda m n=a*d/((n:ℝ)-1) := by dsimp [lambda,a,d]; field_simp [(sub_pos.mpr hn).ne']
  have hu : 2/lambda m n  ≤  n := by
    rw [he,div_le_iff₀ (sub_pos.mpr hn)]
    exact mul_le_mul han hdn hd.le hN.le
  have hx : 0 ≤ x := div_nonneg ha.le hN.le
  have hx1 : x ≤ 1 := (div_le_one hN).mpr han
  have hr : d/((n:ℝ)-1) ≤ 1 := (div_le_one (sub_pos.mpr hn)).mpr hdn
  have hh : 2/lambda m n-(n:ℝ)*(x*(1-x))=x+x*(d/((n:ℝ)-1)) := by
    rw [he]; dsimp [x,a,d]
    field_simp [(sub_pos.mpr hn).ne']
    ring
  refine ⟨hl,?_,?_⟩
  · exact ((div_le_div_iff_of_pos_right hl).mpr (by norm_num : (1:ℝ) ≤ 2)).trans hu
  · change |2/lambda m n-(n:ℝ)*(x*(1-x))| ≤ 2
    rw [hh,abs_of_nonneg (add_nonneg hx (mul_nonneg hx (div_nonneg hd.le (sub_nonneg.mpr hn.le))))]
    nlinarith [mul_le_mul hx1 hr (div_nonneg hd.le (sub_nonneg.mpr hn.le)) zero_le_one]

set_option maxHeartbeats 700000 in
/-- Tercer momento cíclico con su coeficiente bajo la ley uniforme de rectángulos. -/
theorem momento_ciclico_principal_F2 : MomentoCiclicoPrincipal := by
  intro c hc0 hc
  obtain ⟨NM,M,hM,hmix⟩ := termino_mixto_principalF2 hc0 hc
  obtain ⟨NZ,Z,hZ,hxi⟩ := xi_por_dos_agudoF2 hc0 hc
  refine ⟨max 4 (max NM NZ),M+Z+12,by positivity,?_⟩
  intro n h hn hh hmc i j k hij hjk hik
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
  have hm : 1  ≤  m := by omega
  have hn4 : 4 ≤ n := by omega
  have hnN : 4 ≤ (n:ℝ) := by exact_mod_cast hn4
  have hn0 : 0<(n:ℝ) := by linarith
  have hmc' : (m:ℝ)+1  ≤  c*n := by simpa only [Nat.cast_succ] using hmc
  have hmn : m+1<n := by exact_mod_cast hmc'.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0] : c*n<n)
  let s := Real.sqrt (n:ℝ)
  let x := ((m:ℝ)+1)/n
  let v := x*(1-x)
  let l := lambda m n
  let W := mediaRect (fun R : Rect (m+1) n => Zbar R i j*Zbar R j k*Zbar R k i)
  let X := mediaLat (m+1) n (fun R => productoCiclicoF2 R i j k)
  obtain ⟨hl,hlN,hbase⟩ := lambda_principal hm hmn
  change 0<l at hl
  change 1/l  ≤  n at hlN
  change |2/l-(n:ℝ)*v| ≤ 2 at hbase
  have hs : 0<s := Real.sqrt_pos.mpr hn0
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith)
  have hs2 : s^2=n := Real.sq_sqrt hn0.le
  have hsN : s ≤ n := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hx : 0 ≤ x ∧ x ≤ 1 := ⟨by dsimp [x]; positivity,(div_le_one hn0).mpr (by exact_mod_cast hmn.le)⟩
  have hv0 : 0 ≤ v := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hv1 : v ≤ 1 := by dsimp [v]; nlinarith [sq_nonneg x]
  have hvs : v^2 ≤ 1 := by nlinarith [mul_nonneg hv0 (sub_nonneg.mpr hv1)]
  let T (a b d : Fin n) := mediaParReposicion (fun R U : Rect (m+1) n =>
    Zbar R a b*deltaCodigoF2 b d R U*deltaCodigoF2 d a R U)
  let F (a b d : Fin n) := mediaRect (fun R : Rect (m+1) n => xi R a b*Zbar R b d*Zbar R d a)
  have hm' (a b d : Fin n) (hab : a≠b) (hbd : b≠d) (had : a≠d) :
      |T a b d-2*v^2| ≤ M/s := hmix n m (by omega) hm hmc' a b d hab hbd had
  have hf (a b d : Fin n) (hab : a≠b) (hbd : b≠d) (had : a≠d) : |F a b d| ≤ Z/s :=
    (hxi n m (by omega) hm hmc' a b b d d a hab hbd had.symm).trans (div_le_div_of_nonneg_left hZ hs hsN)
  have hid := identidad_W i j k hij hjk hik hm (by omega : m<n)
  dsimp only at hid
  simp only [mediaPar_resta,mediaPar_suma,mediaRect_sumaF2,tres_deltas_cero_F2,sub_zero] at hid
  change 3*l*W=T i j k+T j k i+T k i j-(F i j k+F j k i+F k i j) at hid
  have hA : |3*l*W-6*v^2| ≤ 3*(M/s)+3*(Z/s) := by
    obtain ⟨a,b⟩ := abs_le.mp (hm' i j k hij hjk hik)
    obtain ⟨d,e⟩ := abs_le.mp (hm' j k i hjk hik.symm hij.symm)
    obtain ⟨f,g⟩ := abs_le.mp (hm' k i j hik.symm hij hjk.symm)
    obtain ⟨p,q⟩ := abs_le.mp (hf i j k hij hjk hik)
    obtain ⟨r,t⟩ := abs_le.mp (hf j k i hjk hik.symm hij.symm)
    obtain ⟨u,w⟩ := abs_le.mp (hf k i j hik.symm hij hjk.symm)
    exact abs_le.mpr ⟨by linarith only [hid,a,d,f,q,t,w],by linarith only [hid,b,e,g,p,r,u]⟩
  have hW : |W-(2/l)*v^2| ≤ (M+Z)*s := by
    have he : 3*l*W-6*v^2=(3*l)*(W-(2/l)*v^2) := by field_simp; ring
    rw [he,abs_mul,abs_of_pos (mul_pos (by norm_num) hl)] at hA
    have hj : |W-(2/l)*v^2|  ≤  ((M+Z)/s)*(1/l) := by
      rw [mul_one_div,le_div_iff₀ hl,add_div]
      linarith only [hA]
    apply hj.trans
    calc
      _  ≤  ((M+Z)/s)*n := mul_le_mul_of_nonneg_left hlN (by positivity)
      _ = _ := by field_simp; nlinarith only [congrArg (fun t => (M+Z)*t) hs2]
  have hcoef : |(2/l)*v^2-(n:ℝ)*v^3| ≤ 2 := by
    rw [show (2/l)*v^2-(n:ℝ)*v^3=(2/l-(n:ℝ)*v)*v^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg v)]
    simpa only [mul_one] using mul_le_mul hbase hvs (sq_nonneg _) (by norm_num)
  have hX : |X-W| ≤ 10 := by
    let G := familiaIntegraF2 (m+1) n
    have he (u w : Fin n) (R : Rect (m+1) n) : G.centrado u w R=Zbar R u w := by
      simp only [G,familiaIntegraF2,FamiliaColumnasF2.centrado,Zbar,centro,Nat.cast_succ,add_sub_cancel_right]
    have hvar (a b : Fin n) (hab : a≠b) : mediaRect (fun R => (G.centrado a b R)^2)  ≤  1*n := by
      simp only [he,one_mul]; exact segundo_Zbar_F2 a b hab hm hmn
    have h := producto_frente_centradoF2 G hij hjk hik (by omega) hmn.le hmn hvar
    have hs' (R : Rect (m+1) n) : Zbar R i k=Zbar R k i := by simp [Zbar,Codigo,inter_comm]
    have hprod (R : Rect (m+1) n) : G.centrado i j R*G.centrado i k R*G.centrado j k R =
        Zbar R i j*Zbar R j k*Zbar R k i := by simp only [he,hs']; ring
    have hX' : X=mediaRect (fun R : Rect (m+1) n => productoCiclicoF2 (G.filas R) i j k) := by
      dsimp only [X,G,familiaIntegraF2]; rw [media_subtipo]; rfl
    rw [hX']
    simp only [hprod] at h
    exact h.trans (by norm_num)
  change |X-(n:ℝ)*(((m+1:ℕ):ℝ)/n*(1-((m+1:ℕ):ℝ)/n))^3|  ≤  _
  simp only [Nat.cast_succ]
  change |X-(n:ℝ)*v^3|  ≤  (M+Z+12)*s
  have hall := (abs_sub_le X W ((n:ℝ)*v^3)).trans (add_le_add hX
    ((abs_sub_le W ((2/l)*v^2) ((n:ℝ)*v^3)).trans (add_le_add hW hcoef)))
  linarith

/-- Coeficiente 5 para la traza cúbica física, sin hipótesis externas. -/
theorem traza_cubica_cinco_F2 : MediaTrazaCubicaCinco :=
  traza_cinco_del_momentoF2 momento_ciclico_principal_F2

end Erdos725.Articulo2
