import Erdos725Articulo2.PredictorCiclicoF2
import Erdos725Articulo2.AnchoFino
import Erdos725Articulo2.ApFinal

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila
namespace Erdos725.Articulo2
variable {m n : ℕ}

theorem sesgo_productoF2 (h2 : 2≤n) (hmn : m<n) :
    let t := (m:ℝ)^2/n-m*((m:ℝ)-1)/((n:ℝ)-1)
    |t|≤1 := by
  let t := (m:ℝ)^2/n-m*((m:ℝ)-1)/((n:ℝ)-1)
  have hn : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  have hmr : (m:ℝ)<n := by exact_mod_cast hmn
  have hm1 : (m:ℝ) ≤ (n:ℝ)-1 := by
    have hh : (m:ℝ)+1≤n := by exact_mod_cast (show m+1≤n by omega)
    linarith
  have ht : t = (m:ℝ)*((n:ℝ)-m)/(n*((n:ℝ)-1)) := by dsimp [t]; field_simp [(sub_pos.mpr hn).ne']; ring
  change |t|≤1
  rw [ht,abs_of_nonneg (by positivity [sub_nonneg.mpr hmr.le,sub_nonneg.mpr hn.le]),div_le_one (by positivity [sub_pos.mpr hn])]
  exact (mul_le_mul hm1 (by linarith) (sub_nonneg.mpr hmr.le) (by linarith)).trans_eq (mul_comm _ _)

theorem producto_frente_centradoF2 {h : ℕ} (F : FamiliaColumnasF2 h m n) {i j k : Fin n}
    (hij : i≠j) (hjk : j≠k) (hik : i≠k) (hn : 3≤n) (hh : h≤n) (hmn : m<n)
    {C : ℝ} (hV : ∀ a b : Fin n, a≠b → mediaRect (fun R => (F.centrado a b R)^2) ≤ C*n) :
    |mediaRect (fun R => productoCiclicoF2 (F.filas R) i j k) -
     mediaRect (fun R => F.centrado i j R*F.centrado i k R*F.centrado j k R)| ≤ 9*C+1 := by
  let t := (m:ℝ)^2/n-m*((m:ℝ)-1)/((n:ℝ)-1)
  have he (R : Rect h n) : productoCiclicoF2 (F.filas R) i j k =
      (F.centrado i j R-t)*(F.centrado i k R-t)*(F.centrado j k R-t) := by
    have hsame : Codigo (F.filas R) k i = Codigo (F.filas R) i k := by simp [Codigo,inter_comm]
    simp only [productoCiclicoF2,codigoCentradoF2,FamiliaColumnasF2.centrado,t,hsame]
    ring
  simp only [he]
  exact F.traslacion_ciclica hij hjk hik hn hh (sesgo_productoF2 (by omega) hmn) hV

private theorem varianza_borrada_ancho (r : Fin (m+1)) (i j : Fin n) (hm : m<n) :
    mediaRect (fun R => ((familiaBorradaF2 r n).centrado i j R)^2) =
      mediaRect (fun R => (ancho R r i j-((n:ℝ)-m)*(m/((n:ℝ)-1)))^2) := by
  apply congrArg mediaRect
  funext R
  have hn : (n:ℝ)-1 ≠ 0 ∨ n=1 := by by_cases h : n=1; exact Or.inr h; exact Or.inl (sub_ne_zero.mpr (by exact_mod_cast h))
  rcases hn with hn | rfl
  · have h : (familiaBorradaF2 r n).centrado i j R =
        -(ancho R r i j-((n:ℝ)-m)*(m/((n:ℝ)-1))) := by
      dsimp only [FamiliaColumnasF2.centrado,familiaBorradaF2,ancho,borrar]
      field_simp; ring
    rw [h,neg_sq]
  · have hm0 : m=0 := by omega
    subst m
    simp [FamiliaColumnasF2.centrado,familiaBorradaF2,ancho,borrar,Codigo,Simbolos]

theorem varianza_borrada_para_predictorF2 (r : Fin (m+1)) (i j : Fin n) (hij : i≠j)
    (hm : 1 ≤ m) (hmn : m+1<n) :
    mediaRect (fun R => ((familiaBorradaF2 r n).centrado i j R)^2) ≤ 16*n := by
  rw [varianza_borrada_ancho r i j (by omega)]
  have h := media_ancho_cuadrado_F2 r i j hij hm hmn
  have h' := segundo_Zbar_F2 i j hij hm hmn
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hn0 : 0≤(n:ℝ) := Nat.cast_nonneg _
  have hsn : Real.sqrt (n:ℝ) ≤ n := by nlinarith [Real.sq_sqrt hn0,mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (sub_nonneg.mpr (Real.one_le_sqrt.mpr hn))]
  dsimp only at h
  linarith [(abs_le.mp h).2]

/-- El tercer momento de los codegrados centrados del menor es O(n), uniformemente en la fila. -/
theorem tercer_centrado_borradoF2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0≤C ∧ ∀ n m : ℕ, N≤n → 1 ≤ m → (m:ℝ)+1 ≤ c*n → ∀ r : Fin (m+1), ∀ i j k : Fin n,
      i≠j → j≠k → i≠k → let z := (familiaBorradaF2 r n).centrado
      |mediaRect (fun R => z i j R*z i k R*z j k R)| ≤ C*n := by
  obtain ⟨N,C,hC,ht⟩ := tercer_momento_borradoF2 hc0 hc
  refine ⟨max N 3,C+145,by positivity,?_⟩
  intro n m hn hm hmc r i j k hij hjk hik
  have hn3 : 3≤n := by omega
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hs : m+1<n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0] : c*n<n)
  let z := (familiaBorradaF2 r n).centrado
  let X := mediaRect (fun R : Rect (m+1) n => productoCiclicoF2 (borrar r R) i j k)
  let W := mediaRect (fun R => z i j R*z i k R*z j k R)
  have hX : |X|≤C*n := ht n m (by omega) hm hmc r i j k hij hjk hik
  have hW : |X-W| ≤ 9*(16:ℝ)+1 :=
    producto_frente_centradoF2 (familiaBorradaF2 r n) hij hjk hik hn3 hs.le (by omega)
      (fun a b hab => varianza_borrada_para_predictorF2 r a b hab hm hs)
  have h' := abs_sub_le W X 0
  simp only [sub_zero,abs_sub_comm W X] at h'
  change |W| ≤ _
  have h1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  linarith

set_option maxHeartbeats 900000 in
/-- Extracción de la covarianza principal del predictor bajo la ley de la fila borrada. -/
theorem predictor_borrado_principalF2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0≤C ∧ ∀ n m : ℕ, N≤n → 1 ≤ m → (m:ℝ)+1 ≤ c*n → ∀ r : Fin (m+1), ∀ i j k : Fin n,
      i≠j → j≠k → i≠k → let z := (familiaBorradaF2 r n).centrado
      let x := ((m:ℝ)+1)/n
      |mediaRect (fun R => z i j R*predictorQF2 (borrar r R) i j k)-(x*(1-x))^2| ≤ C/Real.sqrt n := by
  obtain ⟨NW,Wc,hWc,hw⟩ := tercer_centrado_borradoF2 hc0 hc
  obtain ⟨NV,Vc,hVc,hv⟩ := varianza_constante_de_VfilaF2 R0 hc0 hc (media_Vfila_F2 hc0 hc)
  let M := 1/(1-c)
  have hM : 0≤M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  refine ⟨max 4 (max NW NV),2*(15+Vc+2)+(64+Wc)*M^2,by positivity,?_⟩
  intro n m hn hm hmc r i j k hij hjk hik
  let z := (familiaBorradaF2 r n).centrado
  let x := ((m:ℝ)+1)/n
  let v := (x*(1-x))^2
  let V := mediaRect (fun R => (z i j R)^2)
  let W := mediaRect (fun R => z i j R*z i k R*z j k R)
  let d := (n:ℝ)-m
  let a := (m:ℝ)-(m:ℝ)*((m:ℝ)-1)/((n:ℝ)-1)
  let s := Real.sqrt (n:ℝ)
  have hn4 : (4:ℝ)≤n := by exact_mod_cast (show 4≤n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  have hn2 : 0<(n:ℝ)-2 := by linarith
  have hs : m+1<n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0] : c*n<n)
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hs0 : 0<s := Real.sqrt_pos.mpr hn0
  have hs1 : 1≤s := Real.one_le_sqrt.mpr (by linarith)
  have hsN : s^2=n := Real.sq_sqrt hn0.le
  have hsN' : s≤n := by nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hs1)]
  have hdM : (n:ℝ)≤M*d := by dsimp [M,d]; rw [one_div_mul_eq_div,le_div_iff₀ (sub_pos.mpr hc)]; linarith
  have hV0 : 0≤V := by unfold V mediaRect; positivity
  have hV : V ≤ 16*n := varianza_borrada_para_predictorF2 r i j hij hm hs
  have hW : |W| ≤ Wc*n := hw n m (by omega) hm hmc r i j k hij hjk hik
  have hx0 : 0≤x := by dsimp [x]; positivity
  have hx : x≤1 := (div_le_one hn0).mpr (by exact_mod_cast hs.le)
  have hv0 : 0≤v := sq_nonneg _
  have hv1 : v≤1 := by
    have h' : x*(1-x)≤1 := by nlinarith [sq_nonneg x]
    simpa only [one_pow] using pow_le_pow_left₀ (mul_nonneg hx0 (sub_nonneg.mpr hx)) h' 2
  let Vfull := mediaRect (fun R : Rect (m+1) n => (Zbar R i j)^2)
  have hvc : |Vfull-n*v| ≤ Vc := by
    have hh := hv n (m+1) (by omega) (by omega) (by exact_mod_cast hmc) i j hij
    rw [media_subtipo] at hh
    simpa only [Nat.cast_succ,add_sub_cancel_right,v,x,mul_pow,mul_assoc] using hh
  have hdiff : |V-Vfull| ≤ 15*s := by
    dsimp only [V,z,Vfull]
    rw [varianza_borrada_ancho r i j (by omega)]
    exact media_ancho_cuadrado_F2 r i j hij hm hs
  have hva : |V-n*v| ≤ (15+Vc)*s :=
    (abs_sub_le V Vfull _).trans (by nlinarith only [hdiff,hvc,mul_le_mul_of_nonneg_left hs1 hVc])
  have hbound : |V/((n:ℝ)-2)-v| ≤ (2*(15+Vc+2))/s := by
    rw [div_sub' hn2.ne',abs_div,abs_of_pos hn2,div_le_div_iff₀ hn2 hs0]
    have he (N : ℝ) : V-(N-2)*v=V-N*v+2*v := by ring
    rw [he]
    have hnum : |V-(n:ℝ)*v+2*v| ≤ (15+Vc+2)*s :=
      (abs_add_le ..).trans (by rw [abs_of_nonneg (by positivity : 0≤2*v)]; nlinarith)
    calc
      _ ≤ ((15+Vc+2)*s)*s := mul_le_mul_of_nonneg_right hnum hs0.le
      _ = (15+Vc+2)*n := by nlinarith [congrArg (fun u : ℝ => (15+Vc+2)*u) hsN]
      _ ≤ _ := by nlinarith [mul_nonneg (by linarith : 0≤15+Vc+2) (sub_nonneg.mpr hn4)]
  have haeq : a=(m:ℝ)*d/((n:ℝ)-1) := by dsimp [a,d]; field_simp [(by linarith : (n:ℝ)-1 ≠ 0)]; ring
  have ha0 : 0≤a := by rw [haeq]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd.le) (by linarith)
  have ha : a≤n := by
    dsimp [a]
    have hm1 : (1:ℝ)≤ m := by exact_mod_cast hm
    have := div_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sub_nonneg.mpr hm1)) (by linarith : 0≤(n:ℝ)-1)
    linarith [show (m:ℝ)≤n by exact_mod_cast (show m≤n by omega)]
  have hsmall : |(2*a*V/((n:ℝ)-2)+W)/d^2| ≤ (64+Wc)*M^2/s := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos hd)]
    have hsmall' : |2*a*V/((n:ℝ)-2)+W| ≤ (64+Wc)*n := by
      apply (abs_add_le ..).trans
      rw [abs_of_nonneg (by positivity : 0≤2*a*V/((n:ℝ)-2))]
      have hh : 2*a*V/((n:ℝ)-2) ≤ 64*n := by
        rw [div_le_iff₀ hn2]
        calc
          _ ≤ 2*(n:ℝ)*(16*n) := by gcongr
          _ ≤ _ := by nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn4)]
      linarith
    apply (div_le_div_of_nonneg_right hsmall' (sq_nonneg d)).trans
    rw [div_le_div_iff₀ (sq_pos_of_pos hd) hs0]
    have h' := pow_le_pow_left₀ hn0.le hdM 2
    rw [mul_pow] at h'
    calc
      _ ≤ (64+Wc)*(n:ℝ)*n := by gcongr
      _ = (64+Wc)*(n:ℝ)^2 := by ring
      _ ≤ (64+Wc)*(M^2*d^2) := by gcongr
      _ = _ := by ring
  have hq := (familiaBorradaF2 r n).predictor_exacto hij hjk hik (by omega) hs.le (by omega)
  change mediaRect (fun R => z i j R*predictorQF2 (borrar r R) i j k)=V/((n:ℝ)-2)-(2*a*V/((n:ℝ)-2)+W)/d^2 at hq
  change |mediaRect (fun R => z i j R*predictorQF2 (borrar r R) i j k)-v| ≤ _
  rw [hq,sub_right_comm]
  exact (abs_sub ..).trans ((add_le_add hbound hsmall).trans_eq (by rw [← add_div]))



end Erdos725.Articulo2
