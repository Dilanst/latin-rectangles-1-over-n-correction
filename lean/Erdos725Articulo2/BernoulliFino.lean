import Erdos725Articulo2.AnchoFino
import Erdos725Articulo2.CierreApF2
import Erdos725Articulo2.XiAgudaF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

private theorem media_abs_de_filas {f : Rect (m+1) n → Fin (m+1) → ℝ} {A C : ℝ}
    (h : ∀ r, |mediaRect (fun R => f R r)-A| ≤ C) :
    |VarianzaFila.mediaFilas f-A| ≤ C := by
  let g := fun r => mediaRect (fun R => f R r)
  have hM : 0<(m:ℝ)+1 := by positivity
  have H : VarianzaFila.mediaFilas f-A = (∑ r,(g r-A))/((m:ℝ)+1) := by
    simp only [VarianzaFila.mediaFilas,g,mediaRect,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,← sum_div]
    rw [sum_comm]
    field_simp
  rw [H,abs_div,abs_of_pos hM]
  apply (div_le_iff₀ hM).mpr
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r _ => h r).trans_eq (by simp [nsmul_eq_mul,mul_comm]))

private theorem ajuste_denominador {N d a t : ℝ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hm : 0 ≤ t)
    (ht : t ≤ 1) (hid : 1-t=(d-1)/N) (hM : N ≤ a*d) :
    |N*t^2*(1-t)^2/d^2 - t^2/N| ≤ (2*a)/N^2 := by
  have hn : 0<N := by linarith
  have hd0 : 0<d := by linarith
  have ht2 : t^2≤1 := by nlinarith [mul_nonneg hm (sub_nonneg.mpr ht)]
  rw [hid,show N*t^2*((d-1)/N)^2/d^2 - t^2/N = -(t^2*(2*d-1)/(N*d^2)) by field_simp; ring,
    abs_neg,abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right ht2 (show 0≤2*d-1 by linarith)
  calc
    _ ≤ (2*d)*N^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = (2*d*N)*N := by ring
    _ ≤ (2*d*N)*(a*d) := by gcongr
    _ = _ := by ring

private theorem cota_abs_media {f : Rect m n → ℝ} (hl : m≤n) :
    (mediaRect (fun R => |f R|))^2 ≤ mediaRect (fun R => (f R)^2) := by
  have hL : 0 < (L m n:ℝ) := by exact_mod_cast L_pos _ _ hl
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Rect m n => (1:ℝ)) (fun R => |f R|)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,sq_abs] at h
  change (∑ R,|f R|)^2 ≤ (L m n:ℝ)*∑ R,(f R)^2 at h
  change ((∑ R,|f R|)/_)^2 ≤ (∑ R,(f R)^2)/_
  rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos hL) hL]
  nlinarith only [mul_le_mul_of_nonneg_right h hL.le]

set_option maxHeartbeats 800000 in
theorem media_bernoulli_fina_F2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
    ∀ i j : Fin n, i ≠ j →
      let τ := ((m:ℝ)+1)/n
      let t := (m:ℝ)/((n:ℝ)-1)
      |VarianzaFila.mediaFilas (fun R : Rect (m+1) n => fun r => alfa R r i j*(1-alfa R r i j))
        - (t*(1-t)-τ^2/n)| ≤ C/((n:ℝ)*Real.sqrt n) := by
  obtain ⟨NA,U,hU,hal⟩ := segundo_alfa_menos_anchoF2 hR0 hc0 hc
  obtain ⟨NV,V,hV,hvar⟩ := varianza_constante_de_VfilaF2 hR0 hc0 hc (media_Vfila_F2 hc0 hc)
  let M := 1/(1-c)
  have hM : 0≤M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  let C := Real.sqrt U+M^2*(15+V)+2*M
  refine ⟨max 2 (max NA NV),C,by dsimp [C]; positivity,?_⟩
  intro n m hs hm hmc i j hij τ t
  let d := (n:ℝ)-m
  have hN : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hn : 0<(n:ℝ) := by linarith
  have hmn : m+1<n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn] : c*n<n)
  have hm' : (m:ℝ)+1 ≤ n := by exact_mod_cast hmn.le
  have hd : (1:ℝ) ≤ d := by dsimp [d]; linarith
  have hd0 : 0<d := by linarith
  have hMd : (n:ℝ) ≤ M*d := by dsimp [M,d]; rw [one_div_mul_eq_div,le_div_iff₀ (sub_pos.mpr hc)]; linarith
  let x := fun (R : Rect (m+1) n) (r : Fin (m+1)) => ancho R r i j/d
  let al := fun (R : Rect (m+1) n) (r : Fin (m+1)) => alfa R r i j
  let f := fun (q : ℝ) => q*(1-q)
  let Z := fun R : Rect (m+1) n => Zbar R i j
  let v := mediaRect (fun R => (Z R)^2)
  have hv : |v-n*τ^2*(1-τ)^2| ≤ V := by
    have hh := hvar n (m+1) (by omega) (by omega) (by exact_mod_cast hmc) i j hij
    rw [media_subtipo] at hh
    simpa only [Nat.cast_succ,add_sub_cancel_right] using hh
  have hsqrt : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.mpr hN
  have hs0 : 0 < Real.sqrt (n:ℝ) := by linarith
  have hsq := Real.sq_sqrt hn.le
  have hsn : Real.sqrt (n:ℝ) ≤ n := by nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hsqrt)]
  have hden : (n:ℝ)*Real.sqrt n ≤ (n:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_left hsn hn.le]
  have hτ : 0≤τ ∧ τ≤1 := ⟨by dsimp [τ]; positivity,(div_le_one hn).mpr hm'⟩
  have hτd : 1-τ=(d-1)/n := by dsimp [τ,d]; field_simp; ring
  have ha := ajuste_denominador hN hd hτ.1 hτ.2 hτd hMd
  have hT : |VarianzaFila.mediaFilas (fun R r => (x R r-t)^2)-τ^2/n| ≤
      (M^2*(15+V)+2*M)/((n:ℝ)*Real.sqrt n) := by
    apply media_abs_de_filas
    intro r
    let q := mediaRect (fun R : Rect (m+1) n => (ancho R r i j-d*t)^2)
    have h1 : |q-v| ≤ 15*Real.sqrt n := media_ancho_cuadrado_F2 r i j hij hm hmn
    have hq : |q-n*τ^2*(1-τ)^2| ≤ (15+V)*Real.sqrt n :=
      (abs_sub_le q v _).trans (by nlinarith only [h1,hv,mul_le_mul_of_nonneg_left hsqrt hV])
    have hx : mediaRect (fun R => (x R r-t)^2) = q/d^2 := by
      have step (R : Rect (m+1) n) : (x R r-t)^2 = (ancho R r i j-d*t)^2/d^2 := by
        change (ancho R r i j/d-t)^2=_
        field_simp
      simp only [q,mediaRect,step,← sum_div,div_div]
      rw [mul_comm (d^2)]
    have h2 : |q/d^2 - n*τ^2*(1-τ)^2/d^2| ≤ M^2*(15+V)/((n:ℝ)*Real.sqrt n) := by
      rw [← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hd0)]
      apply (div_le_div_of_nonneg_right hq (sq_nonneg _)).trans
      rw [div_le_div_iff₀ (sq_pos_of_pos hd0) (mul_pos hn hs0)]
      have hh := pow_le_pow_left₀ hn.le hMd 2
      rw [mul_pow] at hh
      nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0≤15+V),
        congrArg (fun z : ℝ => (15+V)*(n:ℝ)*z) hsq]
    rw [hx,add_div]
    exact (abs_sub_le (q/d^2) _ _).trans (add_le_add h2 (ha.trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hn hs0) hden)))
  have hE := media_ancho_exacta_F2 i j hij hmn
  change VarianzaFila.mediaFilas x=t at hE
  have hL : (0:ℝ) < L (m+1) n := by exact_mod_cast L_pos _ _ hmn.le
  have hM0 : (0:ℝ)<(m:ℝ)+1 := by positivity
  have hf : VarianzaFila.mediaFilas (fun R r => f (x R r)) =
      f t-VarianzaFila.mediaFilas (fun R r => (x R r-t)^2) := by
    let μ := fun g : Rect (m+1) n → Fin (m+1) → ℝ => VarianzaFila.mediaFilas g
    have hcst (a : ℝ) : μ (fun _ _ => a)=a := by
      dsimp only [μ,VarianzaFila.mediaFilas]
      simp only [sum_const,card_univ,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul,Nat.cast_succ]
      change (_*( _*a))/((L (m+1) n:ℝ)*((m:ℝ)+1))=a
      rw [show (Lat (m+1) n).card = L (m+1) n by rfl]
      field_simp
    have hl (a : ℝ) (g h : Rect (m+1) n → Fin (m+1) → ℝ) :
        μ (fun R r => a*g R r-h R r)=a*μ g-μ h := by
      dsimp [μ,VarianzaFila.mediaFilas]; simp only [sum_sub_distrib,← mul_sum]; ring
    have ident (R r) : f (x R r) = (1-2*t)*x R r-(1*(x R r-t)^2-t^2) := by dsimp [f]; ring
    change μ _ = _
    simp_rw [ident]
    rw [hl,hl,hcst]; change (1-2*t)*VarianzaFila.mediaFilas x-_=_
    rw [hE]; dsimp only [f,μ]; ring
  have he : |VarianzaFila.mediaFilas (fun R r => f (al R r))-VarianzaFila.mediaFilas (fun R r => f (x R r))|
      ≤ Real.sqrt U/((n:ℝ)*Real.sqrt n) := by
    have id1 : VarianzaFila.mediaFilas (fun R r => f (al R r))-VarianzaFila.mediaFilas (fun R r => f (x R r))=
        VarianzaFila.mediaFilas (fun R r => f (al R r)-f (x R r)) := by
      simp [VarianzaFila.mediaFilas,sum_sub_distrib,sub_div]
    rw [id1,← sub_zero (VarianzaFila.mediaFilas _)]
    apply media_abs_de_filas
    intro r
    rw [sub_zero]
    let z := fun R : Rect (m+1) n => al R r-x R r
    have hpt (R : Rect (m+1) n) : |f (al R r)-f (x R r)| ≤ |z R| := by
      have har := rango_alfa R r hij
      have hx0 := ancho_rango R r i j (show m≤n by omega)
      have hx1 := (div_le_one hd0).mpr hx0.2
      have hx2 := div_nonneg hx0.1 hd0.le
      rw [show f (al R r)-f (x R r) = z R*(1-al R r-x R r) by dsimp [z,f]; ring,abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      change 0≤ancho R r i j/d at hx2
      exact abs_le.mpr ⟨by dsimp [al,x]; linarith [har.2],by dsimp [al,x]; linarith [har.1]⟩
    have hCS := cota_abs_media (f:=z) hmn.le
    have hu := hal n m (by omega) hm hmc r i j hij
    have hh : mediaRect (fun R => |z R|) ≤ Real.sqrt U/(n:ℝ)^2 := by
      apply (sq_le_sq₀ (by unfold mediaRect; positivity) (by positivity)).mp
      rw [div_pow,Real.sq_sqrt hU,← pow_mul]
      exact hCS.trans hu
    exact ((abs_mediaRect_leF2 _).trans (mediaRect_monoF2 hpt)).trans
      (hh.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (mul_pos hn hs0) hden))
  dsimp only [C]
  rw [show Real.sqrt U+M^2*(15+V)+2*M=Real.sqrt U+(M^2*(15+V)+2*M) by ring,add_div]
  apply (abs_sub_le _ (VarianzaFila.mediaFilas (fun R r => f (x R r))) _).trans
  apply add_le_add he
  rw [hf,show f t-VarianzaFila.mediaFilas (fun R r => (x R r-t)^2)-(t*(1-t)-τ^2/n)=
      -(VarianzaFila.mediaFilas (fun R r => (x R r-t)^2)-τ^2/n) by dsimp only [f]; ring,abs_neg]
  exact hT


theorem media_alfa_beta_fina_F2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
    ∀ i j : Fin n, i ≠ j →
      let τ := ((m:ℝ)+1)/n
      let t := (m:ℝ)/((n:ℝ)-1)
      |VarianzaFila.mediaFilas (fun R : Rect (m+1) n => fun r => alfa R r i j*(1-alfa R r i j)+
        alfa R r j i*(1-alfa R r j i)) - 2*t*(1-t)+2*τ^2/n| ≤ C/((n:ℝ)*Real.sqrt n) := by
  obtain ⟨N,C,hC,hh⟩ := media_bernoulli_fina_F2 hR0 hc0 hc
  refine ⟨N,2*C,by positivity,?_⟩
  intro n m hn hm hmc i j hij τ t
  let f := fun i j => VarianzaFila.mediaFilas (fun R : Rect (m+1) n => fun r => alfa R r i j*(1-alfa R r i j))
  have h1 : |f i j-(t*(1-t)-τ^2/n)| ≤ C/((n:ℝ)*Real.sqrt n) := hh n m hn hm hmc i j hij
  have h2 : |f j i-(t*(1-t)-τ^2/n)| ≤ C/((n:ℝ)*Real.sqrt n) := hh n m hn hm hmc j i hij.symm
  have e : VarianzaFila.mediaFilas (fun R : Rect (m+1) n => fun r => alfa R r i j*(1-alfa R r i j)+
        alfa R r j i*(1-alfa R r j i)) = f i j+f j i := by simp [f,VarianzaFila.mediaFilas,sum_add_distrib,add_div]
  rw [e,show f i j+f j i-2*t*(1-t)+2*τ^2/n =
      (f i j-(t*(1-t)-τ^2/n))+(f j i-(t*(1-t)-τ^2/n)) by ring]
  exact (abs_add_le ..).trans ((add_le_add h1 h2).trans_eq (by ring))

end Erdos725.Articulo2
