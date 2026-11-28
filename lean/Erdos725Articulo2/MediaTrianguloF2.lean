import Erdos725Articulo2.TrianguloIncrementosF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila
namespace Erdos725.Articulo2

variable {m n : ℕ}

private theorem permuta_fibra (r : Fin (m+1)) (e : Equiv.Perm (Fin n)) (R T : Rect (m+1) n) :
    borrar r (permutarColumnas e R)=borrar r (permutarColumnas e T) ↔ borrar r R=borrar r T := by
  have h (X : Rect (m+1) n) (a : Fin m) (i : Fin n) :
      borrar r (permutarColumnas e X) a i=borrar r X a (e i) := rfl
  constructor
  · intro he
    funext a
    apply Equiv.ext
    intro i
    have hh := congrArg (fun S : Fin m → Equiv.Perm (Fin n) => S a (e.symm i)) he
    simpa only [h,Equiv.apply_symm_apply] using hh
  · intro he
    funext a
    apply Equiv.ext
    intro i
    simp only [h,he]

private theorem prom_renombra (r : Fin (m+1)) (e : Equiv.Perm (Fin n)) (R : Rect (m+1) n)
    (f : Rect (m+1) n → ℝ) :
    prom (borrar r) f (permutarColumnas e R) =
      prom (borrar r) (fun T => f (permutarColumnas e T)) R := by
  let p := permutarColumnas (m:=m+1) e
  have hs {K : Type} [AddCommMonoid K] (w : Rect (m+1) n → K) :
      (∑ T ∈ fibra (borrar r) (p R), w T) = ∑ T ∈ fibra (borrar r) R, w (p T) := by
    simp only [fibra,sum_filter]
    rw [← Equiv.sum_comp p (fun T => if borrar r T=borrar r (p R) then w T else 0)]
    simp only [p,permuta_fibra]
  have hc := hs (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at hc
  change (∑ T ∈ fibra (borrar r) (p R), f T)/((fibra (borrar r) (p R)).card:ℝ) = _
  rw [hs,hc]
  rfl

private theorem permuta_terna_F2 (i j l I J K : Fin n) (hij : i≠j) (hil : i≠l)
    (hjl : j≠l) (hIJ : I≠J) (hIK : I≠K) (hJK : J≠K) :
    ∃ e : Equiv.Perm (Fin n), e i=I ∧ e j=J ∧ e l=K := by
  let e := Equiv.swap i I
  have hei : e i=I := Equiv.swap_apply_left _ _
  let f := e.trans (Equiv.swap (e j) J)
  have hfi : f i=I := by
    change Equiv.swap (e j) J (e i)=I
    rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne hij) (hei ▸ hIJ),hei]
  have hfj : f j=J := Equiv.swap_apply_left _ _
  refine ⟨f.trans (Equiv.swap (f l) K),?_,?_,Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (f l) K (f i)=I
    rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne hil) (hfi ▸ hIK),hfi]
  · change Equiv.swap (f l) K (f j)=J
    rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne hjl) (hfj ▸ hJK),hfj]

private theorem numero_ternas (V : ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i≠j ∧ j≠k ∧ i≠k then V else 0) =
      (n:ℝ)*(n-1:ℕ)*(n-2:ℕ)*V := by
  have hs (i j : Fin n) : (∑ k : Fin n, if i≠j ∧ j≠k ∧ i≠k then V else 0) =
      if i≠j then (n-2:ℕ)*V else 0 := by
    by_cases hij : i=j
    · subst j; simp
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩
    rw [if_pos hij,← sum_filter]
    have he : univ.filter (fun k : Fin n => i≠j ∧ j≠k ∧ i≠k)=(univ.erase i).erase j := by
      ext k; simp only [mem_filter,mem_univ,true_and,mem_erase]; tauto
    rw [he]
    simp [card_erase_of_mem hj,card_erase_of_mem,Nat.sub_sub]
  simp only [hs]
  have h (i : Fin n) : (∑ j : Fin n, if i≠j then (n-2:ℕ)*V else 0) = (n-1:ℕ)*((n-2:ℕ)*V) := by
    rw [← sum_filter]
    have he : univ.filter (fun j : Fin n => i≠j)=univ.erase i := by ext; simp [ne_comm]
    rw [he]; simp [card_erase_of_mem]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem media_fibra_suma (r : Fin (m+1)) {ι : Type*} [Fintype ι] (f : ι → Rect (m+1) n → Rect (m+1) n → ℝ) :
    mediaRect (fun R => prom (borrar r) (fun T => ∑ i : ι, f i R T) R) =
      ∑ i, mediaRect (fun R => prom (borrar r) (f i R) R) := by
  have h (R : Rect (m+1) n) : prom (borrar r) (fun T => ∑ i : ι, f i R T) R = ∑ i : ι, prom (borrar r) (f i R) R := by
    simp only [prom,←sum_div]; rw [sum_comm]
  simp only [h,mediaRect,←sum_div]
  rw [sum_comm]

theorem media_ternas_incrementosF2 (r : Fin (m+1)) (I J K : Fin n) (hIJ : I≠J) (hJK : J≠K) (hIK : I≠K) :
    mediaRect (fun R : Rect (m+1) n => prom (borrar r) (fun T => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, trianguloFisicoF2 r R T i j k) R) =
     (n:ℝ)*(n-1:ℕ)*(n-2:ℕ)*mediaRect (fun R => prom (borrar r) (restoIncrementosF2 r I J K R) R) := by
  let V (i j k : Fin n) := mediaRect (fun R => prom (borrar r) (restoIncrementosF2 r i j k R) R)
  have hp (e : Equiv.Perm (Fin n)) (i j k : Fin n) : V i j k=V (e i) (e j) (e k) := by
    let p := permutarColumnas (m:=m+1) e
    have he (R T : Rect (m+1) n) : restoIncrementosF2 r i j k (p R) (p T) =
        restoIncrementosF2 r (e i) (e j) (e k) R T := rfl
    have hg (R : Rect (m+1) n) : prom (borrar r) (restoIncrementosF2 r i j k (p R)) (p R) =
        prom (borrar r) (restoIncrementosF2 r (e i) (e j) (e k) R) R := by
      rw [prom_renombra]
      exact congrArg (fun f => prom (borrar r) f R) (funext (he R))
    dsimp only [V,mediaRect]
    rw [← Equiv.sum_comp p (fun R => prom (borrar r) (restoIncrementosF2 r i j k R) R)]
    simp only [hg]
  have hv (i j k : Fin n) : mediaRect (fun R => prom (borrar r) (fun T => trianguloFisicoF2 r R T i j k) R) =
      if i≠j ∧ j≠k ∧ i≠k then V I J K else 0 := by
    by_cases h : i≠j ∧ j≠k ∧ i≠k
    · obtain ⟨e,he,hf,hg⟩ := permuta_terna_F2 i j k I J K h.1 h.2.2 h.2.1 hIJ hIK hJK
      simp only [trianguloFisicoF2,if_pos h]
      simpa [he,hf,hg] using hp e i j k
    · simp [trianguloFisicoF2,h,prom_constante,mediaRect]
  simp only [media_fibra_suma,hv]
  exact numero_ternas (V I J K)

/-- Las tres oscilaciones físicas tienen tamaño O(n⁻¹ᐟ²) después de
promediar en los rectángulos y en la reposición de una fila fija. -/
theorem tres_incrementos_promediadosF2 (r : Fin (m+1)) (I J K : Fin n) (hIJ : I≠J)
    (hJK : J≠K) (hIK : I≠K) (hm : 1 ≤ m) (hmn : m+1<n) (hn : 4≤n) :
    |mediaRect (fun R => prom (borrar r) (restoIncrementosF2 r I J K R) R)| ≤ 576/Real.sqrt n := by
  let V (R : Rect (m+1) n) := frob2 ((incidenciaCentradaF2 (borrar r R))ᵀ*(incidenciaCentradaF2 (borrar r R)))
  let F (R T : Rect (m+1) n) := ∑ i, ∑ j, ∑ k, trianguloFisicoF2 r R T i j k
  let W := mediaRect (fun R => prom (borrar r) (restoIncrementosF2 r I J K R) R)
  let s := Real.sqrt (n:ℝ)
  have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hs : 0<s := Real.sqrt_pos.mpr hn0
  have hs1 : 1≤s := Real.one_le_sqrt.mpr (by linarith)
  have hs2 : s^2=n := Real.sq_sqrt hn0.le
  have hm' : (m:ℝ)<n := by exact_mod_cast (show m<n by omega)
  have hd : 0<(n:ℝ)-m := sub_pos.mpr hm'
  have hV0 (R) : 0≤V R := energia_frobenius_no_neg _
  have hV : mediaRect V ≤ 11*(n:ℝ)^3 := by
    have hv' (R : Rect (m+1) n) : V R=(m:ℝ)^2*((n:ℝ)-m)^2/n+Energia (borrar r R) :=
      incidencia_gramo_fisicaF2 _ ((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1 (by omega)
    have hE := le_abs_self (mediaRect (fun R : Rect (m+1) n => Energia (borrar r R)))
    have he := hE.trans (energia_borradaF2 hm hmn r)
    have hpow : (m:ℝ)^2*((n:ℝ)-m)^2/n ≤ (n:ℝ)^3 := by
      apply (div_le_iff₀ hn0).mpr
      calc
        _ ≤ (n:ℝ)^2*(n:ℝ)^2 := by gcongr; linarith [Nat.cast_nonneg (α:=ℝ) m]
        _ = _ := by ring
    change mediaRect (fun R => V R) ≤ _
    simp only [hv',mediaRect_sumaF2,mediaRect_constF2 hmn.le]
    linarith
  have hroot : mediaRect (fun R => Real.sqrt (V R)) ≤ 4*(n:ℝ)*s := by
    let a (R : Rect (m+1) n) := Real.sqrt (V R)
    have hc : (mediaRect a)^2 ≤ mediaRect (fun R => (a R)^2) := by
      have hh (f g : Rect (m+1) n → ℝ) : (mediaRect (fun R => f R*g R))^2 ≤
          mediaRect (fun R => (f R)^2)*mediaRect (fun R => (g R)^2) := by
        unfold mediaRect
        rw [div_pow,div_mul_div_comm,← sq]
        exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq ..) (sq_nonneg _)
      simpa only [one_mul,one_pow,mediaRect_constF2 hmn.le] using hh (fun _ => 1) a
    have hv' (R) : (a R)^2=V R := Real.sq_sqrt (hV0 R)
    simp only [hv'] at hc
    apply (sq_le_sq₀ (by unfold mediaRect; positivity) (by positivity)).mp
    apply (hc.trans hV).trans
    rw [mul_pow,mul_pow,hs2]
    nlinarith only [pow_nonneg hn0.le 3]
  have hab (R : Rect (m+1) n) : |prom (borrar r) (F R) R| ≤ 32*n*Real.sqrt (V R)+16*(n:ℝ)^2 := by
    let c := 32*n*Real.sqrt (V R)+16*(n:ℝ)^2
    have hC (T : Rect (m+1) n) (hT : T ∈ fibra (borrar r) R) : |F R T|≤c :=
      suma_triangulo_fisicoF2 r R T (mem_filter.mp hT).2 hmn (by omega)
    have hfc : 0<((fibra (borrar r) R).card:ℝ) := by exact_mod_cast fibra_positiva (borrar r) R
    rw [prom,abs_div,abs_of_pos hfc]
    apply (div_le_iff₀ hfc).mpr
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum hC).trans_eq (by simp only [sum_const,nsmul_eq_mul,c]; ring))
  have hmu := (abs_mediaRect_leF2 _).trans (mediaRect_monoF2 hab)
  simp only [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le] at hmu
  have he : mediaRect (fun R => prom (borrar r) (F R) R)=
      ((n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2))*W := by
    simpa only [Nat.cast_sub (show 1≤n by omega),Nat.cast_sub (show 2≤n by omega),Nat.cast_one,Nat.cast_ofNat] using
      media_ternas_incrementosF2 r I J K hIJ hJK hIK
  rw [he,abs_mul,abs_of_nonneg (by positivity [show 0≤(n:ℝ)-1 by linarith,show 0≤(n:ℝ)-2 by linarith])] at hmu
  have hnum : ((n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2))*|W| ≤ 144*(n:ℝ)^2*s := by
    apply hmu.trans
    calc
      _ ≤ 32*(n:ℝ)*(4*n*s)+16*(n:ℝ)^2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr hs1)]
  have hden : (n:ℝ)^3 ≤ 4*((n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)) := by
    have ha : (n:ℝ) ≤ 2*((n:ℝ)-1) := by linarith
    have hb : (n:ℝ) ≤ 2*((n:ℝ)-2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul ha hb hn0.le (by linarith)) hn0.le
    nlinarith only [hmul]
  change |W| ≤ 576/s
  apply (le_div_iff₀ hs).mpr
  apply (mul_le_mul_iff_of_pos_right (show 0 < (n:ℝ)^2*s by positivity)).mp
  calc
    _ = (n:ℝ)^3*|W| := by nlinarith only [congrArg (fun t => (n:ℝ)^2*|W| *t) hs2]
    _ ≤ 4*((n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2))*|W| := mul_le_mul_of_nonneg_right hden (abs_nonneg _)
    _ ≤ _ := by nlinarith only [hnum]


end Erdos725.Articulo2
