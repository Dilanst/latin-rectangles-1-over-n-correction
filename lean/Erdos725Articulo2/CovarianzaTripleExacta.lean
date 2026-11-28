import Erdos725Articulo2.MomentosAlBorrarF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n h : ℕ}

/-- La terna cuenta cada símbolo compartido una vez por cada columna que lo contiene. -/
theorem suma_triple_otras_F2 {S : Fin m → Equiv.Perm (Fin n)} (hS : EsLatino S) (i j : Fin n) (hij : i≠j) :
    ∑ k ∈ (univ.erase i).erase j, (tripleColumnas S i j k : ℝ) = ((m:ℝ)-2)*Codigo S i j := by
  let f (k : Fin n) := tripleColumnas S i j k
  have he (k : Fin n) : f k = ∑ a ∈ Simbolos S i ∩ Simbolos S j, if a ∈ Simbolos S k then 1 else 0 := by
    simp only [f,tripleColumnas,← Finset.card_filter]
    congr 1
  have htot : (∑ k, f k) = Codigo S i j*m := by
    simp_rw [he]
    rw [sum_comm]
    simp only [← card_filter,card_columnas_simbolo hS,sum_const,nsmul_eq_mul,Codigo,Nat.cast_id]
  have hfi : f i = Codigo S i j := by
    dsimp [f,tripleColumnas,Codigo]
    rw [Finset.inter_eq_left.mpr inter_subset_left]
  have hfj : f j = Codigo S i j := by simp [f,tripleColumnas,Codigo,inter_assoc]
  have hi := sum_erase_add univ f (mem_univ i)
  have hj := sum_erase_add (univ.erase i) f (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)
  have hsum : (∑ k ∈ (univ.erase i).erase j, f k) + f j + f i = Codigo S i j*m := by omega
  rw [hfi,hfj] at hsum
  have hc : (∑ k ∈ (univ.erase i).erase j, (f k:ℝ)) + (Codigo S i j:ℝ)+Codigo S i j =
      Codigo S i j*(m:ℝ) := by exact_mod_cast hsum
  change (∑ k ∈ (univ.erase i).erase j, (f k:ℝ)) = _
  linarith

/-- Familia de rectángulos de altura m observada bajo la ley uniforme de altura h,
con la compatibilidad de su observación bajo las permutaciones de columnas. -/
structure FamiliaColumnasF2 (h m n : ℕ) where
  filas : Rect h n → Fin m → Equiv.Perm (Fin n)
  latino : ∀ R, EsLatino (filas R)
  permuta : ∀ (e : Equiv.Perm (Fin n)) R a i, filas (permutarColumnas e R) a i = filas R a (e i)

def familiaIntegraF2 (h n : ℕ) : FamiliaColumnasF2 h h n where
  filas := Subtype.val
  latino R := (mem_filter.mp R.property).2
  permuta _ _ _ _ := rfl

def familiaBorradaF2 (r : Fin (m+1)) (n : ℕ) : FamiliaColumnasF2 (m+1) m n where
  filas := borrar r
  latino R := ((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1
  permuta _ _ _ _ := rfl

namespace FamiliaColumnasF2

private theorem simbolos_permuta (F : FamiliaColumnasF2 h m n) (e : Equiv.Perm (Fin n)) (R : Rect h n) (i) :
    Simbolos (F.filas (permutarColumnas e R)) i = Simbolos (F.filas R) (e i) := by
  simp only [Simbolos,F.permuta]

private theorem codigo_permuta (F : FamiliaColumnasF2 h m n) (e : Equiv.Perm (Fin n)) (R : Rect h n) (i j) :
    Codigo (F.filas (permutarColumnas e R)) i j = Codigo (F.filas R) (e i) (e j) := by
  simp only [Codigo,simbolos_permuta]

private theorem triple_permuta (F : FamiliaColumnasF2 h m n) (e : Equiv.Perm (Fin n)) (R : Rect h n) (i j k) :
    tripleColumnas (F.filas (permutarColumnas e R)) i j k = tripleColumnas (F.filas R) (e i) (e j) (e k) := by
  simp only [tripleColumnas,simbolos_permuta]

private theorem media_permuta (e : Equiv.Perm (Fin n)) (f : Rect h n → ℝ) :
    mediaRect (fun R => f (permutarColumnas e R)) = mediaRect f := by
  unfold mediaRect
  rw [Equiv.sum_comp]

private theorem media_suma (A : Finset (Fin n)) (f : Fin n → Rect h n → ℝ) :
    (∑ i ∈ A, mediaRect (f i)) = mediaRect (fun R => ∑ i ∈ A, f i R) := by
  unfold mediaRect; rw [sum_comm,sum_div]

/-- Dos covarianzas exactas; el observador z puede corresponder al rectángulo
completo o al que se obtiene al borrar la fila indicada. -/
theorem observador_dos_covarianzas (F : FamiliaColumnasF2 h m n) (i j k : Fin n)
    (hij : i≠j) (hjk : j≠k) (hik : i≠k) (hn : 3≤n)
    (z : Rect h n → ℝ) (hz : mediaRect z=0)
    (hzp : ∀ (e : Equiv.Perm (Fin n)), e i=i → e j=j → ∀ R, z (permutarColumnas e R)=z R) :
    let v := mediaRect (fun R => z R*(Codigo (F.filas R) i j:ℝ))
    (((n:ℝ)-2)*mediaRect (fun R => z R*(Codigo (F.filas R) i k:ℝ)) = -v) ∧
    (((n:ℝ)-2)*mediaRect (fun R => z R*(tripleColumnas (F.filas R) i j k:ℝ)) = ((m:ℝ)-2)*v) := by
  let J := (univ.erase i).erase j
  have hJ : (J.card:ℝ) = (n:ℝ)-2 := by
    dsimp [J]
    simp [card_erase_of_mem, hij.symm, Nat.cast_sub (show 1≤n by omega),Nat.cast_sub (show 1≤n-1 by omega)]
    ring
  have sumJ (g : Fin n → Rect h n → ℝ)
      (hg : ∀ l ∈ J, ∀ R, g k (permutarColumnas (Equiv.swap k l) R)=g l R) :
      ((n:ℝ)-2)*mediaRect (g k) = mediaRect (fun R => ∑ l ∈ J, g l R) := by
    rw [← media_suma]
    have he (l : Fin n) (hl : l ∈ J) : mediaRect (g l) = mediaRect (g k) := by
      rw [← media_permuta (Equiv.swap k l) (g k)]
      exact congrArg mediaRect (funext (fun R => (hg l hl R).symm))
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,hJ]
  let C (a b : Fin n) (R : Rect h n) := (Codigo (F.filas R) a b:ℝ)
  let T (l : Fin n) (R : Rect h n) := (tripleColumnas (F.filas R) i j l:ℝ)
  have hs (l : Fin n) (hl : l ∈ J) : (Equiv.swap k l) i = i ∧ (Equiv.swap k l) j=j := by
    exact ⟨Equiv.swap_apply_of_ne_of_ne hik (ne_of_mem_erase (mem_of_mem_erase hl)).symm,
      Equiv.swap_apply_of_ne_of_ne hjk (ne_of_mem_erase hl).symm⟩
  have hcs := sumJ (fun l R => z R*C i l R) (fun l hl R => by
    obtain ⟨ha,hb⟩ := hs l hl
    simp [hzp _ ha hb,C,codigo_permuta,ha])
  have hts := sumJ (fun l R => z R*T l R) (fun l hl R => by
    obtain ⟨ha,hb⟩ := hs l hl
    simp [hzp _ ha hb,T,triple_permuta,ha,hb])
  have hcp (R : Rect h n) : ∑ l ∈ J, C i l R = m*((m-1:ℕ):ℝ)-C i j R := by
    have h := sum_erase_add (univ.erase i) (fun l => Codigo (F.filas R) i l) (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)
    rw [suma_codigo_otros (F.latino R)] at h
    have hh : (∑ l ∈ J, C i l R)+C i j R = m*((m-1:ℕ):ℝ) := by dsimp [C,J]; exact_mod_cast h
    linarith
  have hzC : mediaRect (fun R => z R*(m*((m-1:ℕ):ℝ)))=0 := by
    simp only [mul_comm (b:=m*((m-1:ℕ):ℝ)),mediaRect_escalarF2,hz,mul_zero]
  have hsub (a b : Rect h n → ℝ) : mediaRect (fun R => a R-b R) = mediaRect a-mediaRect b := by
    simp [mediaRect,sum_sub_distrib,sub_div]
  dsimp only at hcs hts ⊢
  constructor
  · rw [hcs]
    simp only [← mul_sum,hcp,mul_sub,hsub,hzC,zero_sub,C]
  · rw [hts]
    simp only [← mul_sum,T,J,suma_triple_otras_F2 (F.latino _) i j hij]
    simp only [mul_left_comm _ ((m:ℝ)-2),mediaRect_escalarF2]

end FamiliaColumnasF2
namespace FamiliaColumnasF2

/-- La media exacta de un par bajo la ley original o la ley inducida de borrado. -/
theorem media_codigo_exacto (F : FamiliaColumnasF2 h m n) (i j : Fin n) (hij : i≠j)
    (hn : 2≤n) (hh : h≤n) :
    mediaRect (fun R => (Codigo (F.filas R) i j:ℝ)) = (m:ℝ)*((m:ℝ)-1)/((n:ℝ)-1) := by
  let J := univ.erase i
  let f (l : Fin n) (R : Rect h n) := (Codigo (F.filas R) i l:ℝ)
  have hJ : (J.card:ℝ) = (n:ℝ)-1 := by simp [J,card_erase_of_mem,Nat.cast_sub (show 1≤n by omega)]
  have he (l : Fin n) (hl : l ∈ J) : mediaRect (f l) = mediaRect (f j) := by
    rw [← media_permuta (Equiv.swap j l) (f j)]
    apply congrArg mediaRect
    funext R
    simp [f,codigo_permuta,Equiv.swap_apply_of_ne_of_ne hij (ne_of_mem_erase hl).symm]
  have hp (R : Rect h n) : ∑ l ∈ J, f l R = (m:ℝ)*((m:ℝ)-1) := by
    have h' := suma_codigo_otros (F.latino R) i
    by_cases h0 : m=0
    · subst m; simp [f,J,Codigo,Simbolos]
    · have hm1 : 1 ≤ m := by omega
      dsimp [f,J]
      simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_sub hm1,Nat.cast_one] using congrArg (fun k : ℕ => (k:ℝ)) h'
  have hs : ((n:ℝ)-1)*mediaRect (f j) = (m:ℝ)*((m:ℝ)-1) := calc
    _ = ∑ l ∈ J, mediaRect (f l) := by rw [sum_congr rfl he,sum_const,nsmul_eq_mul,hJ]
    _ = _ := by rw [media_suma]; simp only [hp,mediaRect_constF2 hh]
  apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast (show n≠1 by omega)) : (n:ℝ)-1 ≠ 0)).mpr
  exact (mul_comm _ _).trans hs

noncomputable def centrado (F : FamiliaColumnasF2 h m n) (i j : Fin n) (R : Rect h n) :=
  (Codigo (F.filas R) i j:ℝ) - (m:ℝ)*((m:ℝ)-1)/((n:ℝ)-1)

theorem centrado_media_cero (F : FamiliaColumnasF2 h m n) (i j : Fin n) (hij : i≠j)
    (hn : 2≤n) (hh : h≤n) : mediaRect (F.centrado i j) = 0 := by
  have hs (a : Rect h n → ℝ) (b : ℝ) : mediaRect (fun R => a R-b) = mediaRect a-b := by
    have hd : mediaRect (fun R => a R-b) = mediaRect a-mediaRect (fun _ : Rect h n => b) := by unfold mediaRect; rw [sum_sub_distrib,sub_div]
    rw [hd,mediaRect_constF2 hh]
  change mediaRect (fun R => (Codigo (F.filas R) i j:ℝ)-_) = 0
  rw [hs,media_codigo_exacto F i j hij hn hh,sub_self]

/-- Version centrada de ambas identidades físicas del lema identidad-t. -/
theorem covarianzas_codigo_exacto (F : FamiliaColumnasF2 h m n) (i j k : Fin n) (hij : i≠j)
    (hjk : j≠k) (hik : i≠k) (hn : 3≤n) (hh : h≤n) :
    let z := F.centrado i j
    let V := mediaRect (fun R => (z R)^2)
    ((n:ℝ)-2)*mediaRect (fun R => z R*F.centrado i k R) = -V ∧
    ((n:ℝ)-2)*mediaRect (fun R => z R*(tripleColumnas (F.filas R) i j k:ℝ)) = ((m:ℝ)-2)*V := by
  let z := F.centrado i j
  let v := (m:ℝ)*((m:ℝ)-1)/((n:ℝ)-1)
  have hz : mediaRect z=0 := centrado_media_cero F i j hij (by omega) hh
  have hzp (e : Equiv.Perm (Fin n)) (hi : e i=i) (hj : e j=j) (R) : z (permutarColumnas e R)=z R := by
    simp only [z,centrado,codigo_permuta,hi,hj]
  obtain ⟨h1,h2⟩ := observador_dos_covarianzas F i j k hij hjk hik hn z hz hzp
  have hzv : mediaRect (fun R => v*z R) = 0 := by rw [mediaRect_escalarF2,hz,mul_zero]
  have hdiff (a b : Rect h n → ℝ) : mediaRect (fun R => a R-b R)=mediaRect a-mediaRect b := by
    simp [mediaRect,sum_sub_distrib,sub_div]
  have ht (l) (R : Rect h n) : z R*F.centrado i l R = z R*(Codigo (F.filas R) i l:ℝ)-v*z R := by
    dsimp only [centrado,v]; ring
  have hv : mediaRect (fun R => (z R)^2)=mediaRect (fun R => z R*(Codigo (F.filas R) i j:ℝ)) := by
    simp only [sq,show ∀ R, z R*z R=z R*(Codigo (F.filas R) i j:ℝ)-v*z R from ht j,hdiff,hzv,sub_zero]
  change _ ∧ _
  constructor
  · change ((n:ℝ)-2)*mediaRect (fun R => z R*F.centrado i k R) = -mediaRect (fun R => (z R)^2)
    simp only [ht,hdiff,hzv,sub_zero,hv,h1]
  · change _ = _ * mediaRect (fun R => (z R)^2)
    rw [hv]
    exact h2

end FamiliaColumnasF2


end Erdos725.Articulo2
