import Erdos725Articulo2.CovarianzaTripleExacta

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2
namespace FamiliaColumnasF2

variable {h m n : ℕ}

private theorem media_sum_2 (f g : Rect h n → ℝ) :
    mediaRect (fun R => f R-g R)=mediaRect f-mediaRect g := by simp [mediaRect,sum_sub_distrib,sub_div]

theorem centrado_simetrico (F : FamiliaColumnasF2 h m n) (a b : Fin n) (R : Rect h n) :
    F.centrado b a R = F.centrado a b R := by simp only [centrado,Codigo,inter_comm]

/-- La corrección del predictor consiste exactamente en una covarianza negativa
y un producto de tres codegrados centrados, bajo la ley de la familia. -/
theorem predictor_exacto (F : FamiliaColumnasF2 h m n) {i j k : Fin n}
    (hij : i≠j) (hjk : j≠k) (hik : i≠k) (hn : 3≤n) (hh : h≤n) (hm : m<n) :
    let z := F.centrado
    let V := mediaRect (fun R => (z i j R)^2)
    let W := mediaRect (fun R => z i j R*z i k R*z j k R)
    let d := (n:ℝ)-m
    let a := (m:ℝ) - (m:ℝ)*((m:ℝ)-1)/((n:ℝ)-1)
    mediaRect (fun R => z i j R*predictorQF2 (F.filas R) i j k) =
      V/((n:ℝ)-2) - (2*a*V/((n:ℝ)-2) + W)/d^2 := by
  let z := F.centrado
  let Z := z i j
  let d := (n:ℝ)-m
  let v := (m:ℝ)*((m:ℝ)-1)/((n:ℝ)-1)
  let a := (m:ℝ)-v
  let B (R : Rect h n) := (Codigo (F.filas R) i j:ℝ)
  let T (R : Rect h n) := (tripleColumnas (F.filas R) i j k:ℝ)
  let V := mediaRect (fun R => (Z R)^2)
  let W := mediaRect (fun R => Z R*z i k R*z j k R)
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hm)
  have hn0 : (2:ℝ)<n := by exact_mod_cast (show 2<n by omega)
  have hz : mediaRect Z=0 := centrado_media_cero F i j hij (by omega) hh
  obtain ⟨hzi,ht⟩ := covarianzas_codigo_exacto F i j k hij hjk hik hn hh
  obtain ⟨hzj,_⟩ := covarianzas_codigo_exacto F j i k hij.symm hik hjk hn hh
  change ((n:ℝ)-2)*mediaRect (fun R => Z R * z i k R) = -V at hzi
  change ((n:ℝ)-2)*mediaRect (fun R => Z R * T R) = ((m:ℝ)-2)*V at ht
  simp only [centrado_simetrico F i j] at hzj
  change ((n:ℝ)-2)*mediaRect (fun R => Z R * z j k R) = -V at hzj
  have ht' : mediaRect (fun R => Z R*T R) = ((m:ℝ)-2)*V/((n:ℝ)-2) :=
    (eq_div_iff (sub_ne_zero.mpr hn0.ne')).mpr (by linarith)
  have hzi' : mediaRect (fun R => Z R*z i k R) = -V/((n:ℝ)-2) :=
    (eq_div_iff (sub_ne_zero.mpr hn0.ne')).mpr (by linarith)
  have hzj' : mediaRect (fun R => Z R*z j k R) = -V/((n:ℝ)-2) :=
    (eq_div_iff (sub_ne_zero.mpr hn0.ne')).mpr (by linarith)
  have hB : mediaRect (fun R => Z R*B R) = V := by
    have he (R) : Z R*B R=(Z R)^2+v*Z R := by dsimp [Z,z,centrado,v,B]; ring
    simp only [he,mediaRect_sumaF2,mediaRect_escalarF2,hz,mul_zero,add_zero,V]
  have hlib (R : Rect h n) (b : Fin n) : ((libres (F.filas R) k b).card:ℝ)=a-z b k R := by
    have hh' := card_sdiff_add_card_inter (Simbolos (F.filas R) b) (Simbolos (F.filas R) k)
    rw [card_simbolos (F.latino R)] at hh'
    have he : ((libres (F.filas R) k b).card:ℝ)+Codigo (F.filas R) b k=m := by exact_mod_cast hh'
    dsimp only [z,centrado,a,v]
    linarith
  have hpt (R : Rect h n) : Z R*predictorQF2 (F.filas R) i j k =
      (1/d)*(Z R*B R) - (1/d)*(Z R*T R) -
      (a^2/d^2)*Z R+(a/d^2)*(Z R*z i k R)+(a/d^2)*(Z R*z j k R)-
      (1/d^2)*(Z R*z i k R*z j k R) := by
    have hnum := card_candidatosTriple (F.filas R) k i j
    have htperm : tripleColumnas (F.filas R) k i j=tripleColumnas (F.filas R) i j k := by
      simp only [tripleColumnas,inter_assoc,inter_comm,inter_left_comm]
    rw [htperm] at hnum
    have hnum' : ((candidatosTriple (F.filas R) k i j).card :ℝ)=B R-T R := by
      have he : ((candidatosTriple (F.filas R) k i j).card :ℝ)+T R=B R := by dsimp [T,B]; exact_mod_cast hnum
      linarith
    simp only [predictorQF2,hnum',hlib]
    dsimp only [d] at hd ⊢
    field_simp [hd.ne']
    ring
  change mediaRect (fun R => Z R*predictorQF2 (F.filas R) i j k) = V/_-(2*a*V/_+W)/d^2
  simp only [hpt,media_sum_2,mediaRect_escalarF2,mediaRect_sumaF2,hB,ht',hzi',hzj',hz,mul_zero,sub_zero]
  change _ - (1/d^2)*W = _
  dsimp only [d] at hd ⊢
  field_simp [hd.ne',sub_ne_zero.mpr hn0.ne']
  ring

end FamiliaColumnasF2
namespace FamiliaColumnasF2

variable {h m n : ℕ}

/-- El cambio común de centrado en el producto de tres columnas es O(1)
si la varianza por columna es O(n). -/
theorem traslacion_ciclica (F : FamiliaColumnasF2 h m n) {i j k : Fin n}
    (hij : i≠j) (hjk : j≠k) (hik : i≠k) (hn : 3≤n) (hh : h≤n)
    {t C : ℝ} (ht : |t|≤1) (hV : ∀ a b : Fin n, a≠b →
      mediaRect (fun R => (F.centrado a b R)^2) ≤ C*n) :
    let z := F.centrado
    |mediaRect (fun R => (z i j R-t)*(z i k R-t)*(z j k R-t))-
      mediaRect (fun R => z i j R*z i k R*z j k R)| ≤ 9*C+1 := by
  let z := F.centrado
  have hn0 : (2:ℝ)<n := by exact_mod_cast (show 2<n by omega)
  have hn3 : (3:ℝ)≤n := by exact_mod_cast hn
  have hC : 0 ≤ C := by
    have hs : 0 ≤ mediaRect (fun R => (F.centrado i j R)^2) := by unfold mediaRect; positivity
    exact nonneg_of_mul_nonneg_left (hs.trans (hV i j hij)) (by linarith)
  have bound (a b d : Fin n) (hab : a≠b) (hbd : b≠d) (had : a≠d) :
      |mediaRect (fun R => z a b R*z a d R)| ≤ 3*C := by
    obtain ⟨hp,_⟩ := covarianzas_codigo_exacto F a b d hab hbd had hn hh
    have hv0 : 0 ≤ mediaRect (fun R => (z a b R)^2) := by unfold mediaRect; positivity
    apply (le_of_mul_le_mul_left _ (sub_pos.mpr hn0))
    have he := congrArg abs hp
    rw [abs_mul,abs_of_pos (sub_pos.mpr hn0),abs_neg,abs_of_nonneg hv0] at he
    change ((n:ℝ)-2)*|mediaRect (fun R => z a b R*z a d R)|=_ at he
    rw [he]
    apply (hV a b hab).trans
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hn3)]
  have h1 := bound i j k hij hjk hik
  have h2 := bound j i k hij.symm hik hjk
  have h3 := bound k i j hik.symm hij hjk.symm
  dsimp only [z] at h1 h2 h3
  simp only [centrado_simetrico F i j] at h2
  simp only [centrado_simetrico F i k,centrado_simetrico F j k] at h3
  have hz (a b : Fin n) (h : a≠b) : mediaRect (z a b)=0 := centrado_media_cero F a b h (by omega) hh
  have he (R) : (z i j R-t)*(z i k R-t)*(z j k R-t) =
      z i j R*z i k R*z j k R-t*(z i j R*z i k R+z i j R*z j k R+z i k R*z j k R)+
      t^2*(z i j R+z i k R+z j k R)-t^3 := by ring
  change |mediaRect (fun R => (z i j R-t)*(z i k R-t)*(z j k R-t))-mediaRect (fun R => z i j R*z i k R*z j k R)| ≤ _
  simp only [he,media_sum_2,mediaRect_sumaF2,mediaRect_escalarF2,hz _ _ hij,hz _ _ hik,hz _ _ hjk,
    add_zero,mul_zero,mediaRect_constF2 hh]
  let B := mediaRect (fun R => z i j R*z i k R)+mediaRect (fun R => z i j R*z j k R)+mediaRect (fun R => z i k R*z j k R)
  have hB : |B|≤9*C := by
    apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
    linarith only [h1,h2,h3]
  have hc := mul_le_mul ht hB (abs_nonneg _) zero_le_one
  have h3' := pow_le_one₀ (abs_nonneg t) ht (n:=3)
  rw [← abs_mul,one_mul] at hc
  have h := abs_sub (-(t*B)) (t^3)
  rw [abs_neg,abs_pow] at h
  convert h.trans (add_le_add hc h3') using 2
  dsimp [B]
  ring

end FamiliaColumnasF2


end Erdos725.Articulo2
