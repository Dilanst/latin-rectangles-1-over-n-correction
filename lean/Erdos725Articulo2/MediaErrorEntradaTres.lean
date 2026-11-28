import Erdos725Articulo2.MediaEntradasTresLazos
import Erdos725Articulo2.MayoranteEntradasTres

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila Erdos725.Articulo1.CoefResidual

namespace Erdos725.Articulo2

theorem media_error_entrada_tres {M H : ℝ} (hM : 1≤M) (hH : 0≤H) :
    ∃ D : ℝ, 0≤D ∧ ∀ {m n : ℕ}, 1 ≤ m → m<n → (n:ℝ)≤M*((n:ℝ)-m) → Razon m n≤M →
      ∀ i j : Fin n⊕Fin n, mediaRect (fun R : Rect m n => presupuestoEntradaTres (Centrada R.val) H (Razon m n) i j)≤
        D/((n:ℝ)*Real.sqrt n) := by
  let A := 11*M^2
  let C := M^2+10*M^4
  let D := 4*A+16*H*C+8*H*Real.sqrt M*(C+1)
  have hM0 : 0≤M := by linarith
  have hA : 0≤A := by dsimp [A]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro m n hm hmn hratio hgM i j
  let d := (n:ℝ)-m
  let r := Real.sqrt (n:ℝ)
  let g := Razon m n
  let b (R : Rect m n) := Centrada R.val
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hr : 0<r := Real.sqrt_pos.mpr hn
  have hnr : 0<(n:ℝ)*r := mul_pos hn hr
  have hs : r^2=(n:ℝ) := Real.sq_sqrt hn.le
  have hrn : r≤(n:ℝ) := by nlinarith only [hs,hn1,hr,mul_nonneg (sub_nonneg.mpr hn1) hn.le]
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hmn)
  have hg : 0≤g := div_nonneg (Nat.cast_nonneg _) hd.le
  have hh (p : ℕ) : (n:ℝ)^p≤M^p*d^p := by rw [←mul_pow]; exact pow_le_pow_left₀ hn.le hratio p
  have hq : (g/n)^2+10*(n:ℝ)^2/d^4≤C/(n:ℝ)^2 := by
    dsimp only [C]; rw [add_div,div_pow]
    apply add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ hg hgM _) (by positivity))
    rw [div_le_div_iff₀ (pow_pos hd 4) (pow_pos hn 2)]
    nlinarith only [hh 4]
  have hc : 11*r/d^2≤A/((n:ℝ)*r) := by
    dsimp only [A]; rw [div_le_div_iff₀ (pow_pos hd 2) hnr]
    calc
      _ = 11*(n:ℝ)^2 := by rw [show 11*r*((n:ℝ)*r)=11*n*r^2 by ring,hs]; ring
      _ ≤ _ := by linarith only [hh 2]
  have hboth := media_entradas_tres_lazos hm hmn
  have hRoot (z : Rect m n→Mat n) (k : Fin n)
      (hz : mediaRect (fun R => ((B (z R))^2) k k)≤C/(n:ℝ)^2) :
      mediaRect (fun R => Real.sqrt (((B (z R))^2) k k))≤(C+1)/n := by
    let X (R : Rect m n) := ((B (z R))^2) k k
    have hpt (R : Rect m n) : Real.sqrt (X R)≤n*X R+1/n := by
      have hX := diagonal_gram_dos_no_negativa (z R) k
      have hroot := Real.sq_sqrt hX
      change (Real.sqrt (X R))^2=X R at hroot
      have he (t : ℝ) : t≤n*t^2+1/n := by
        apply (mul_le_mul_iff_of_pos_right hn).mp
        field_simp
        nlinarith only [sq_nonneg ((n:ℝ)*t-1),sq_nonneg ((n:ℝ)*t)]
      simpa only [hroot] using he (Real.sqrt (X R))
    have hp := mediaRect_monoF2 hpt
    rw [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le] at hp
    exact hp.trans ((add_le_add (mul_le_mul_of_nonneg_left hz hn.le) le_rfl).trans_eq (by field_simp))
  have hS (z : Rect m n→Mat n) (i j : Fin n)
      (hf : i≠j → mediaRect (fun R => |B (z R) i j|)≤A/((n:ℝ)*r))
      (hz : ∀ k, mediaRect (fun R => ((B (z R))^2) k k)≤C/(n:ℝ)^2) :
      mediaRect (fun R => presupuestoMismoLado (z R) H i j)≤D/((n:ℝ)*r) := by
    have hh' : mediaRect (fun R => if i=j then 0 else |B (z R) i j|)≤A/((n:ℝ)*r) := by
      by_cases h : i=j
      · simp only [h,if_true,mediaRect_constF2 hmn.le]; positivity
      · simpa only [h,if_false] using hf h
    simp only [presupuestoMismoLado,mediaRect_sumaF2,mediaRect_escalarF2]
    apply (add_le_add (mul_le_mul_of_nonneg_left hh' (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add (hz i) (hz j)) (by positivity))).trans
    have h : C/(n:ℝ)^2≤C/((n:ℝ)*r) := div_le_div_of_nonneg_left hC hnr (by rw [sq]; gcongr)
    calc
      _ ≤ 4*(A/((n:ℝ)*r))+8*H*(C/((n:ℝ)*r)+C/((n:ℝ)*r)) := by gcongr
      _ = (4*A+16*H*C)/((n:ℝ)*r) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hnr.le
  have hX (j : Fin n) : mediaRect (fun R => presupuestoCruce (b R) H g j)≤D/((n:ℝ)*r) := by
    simp only [presupuestoCruce,mediaRect_escalarF2,Real.sqrt_div hg]
    have h := hRoot b j ((hboth j).2.1.trans hq)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hgM) hr.le) (by positivity : 0≤8*H))
      h (by unfold mediaRect; positivity) (by positivity)).trans
    calc
      _ = (8*H*Real.sqrt M*(C+1))/((n:ℝ)*r) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by dsimp [D]; linarith only [hA,mul_nonneg hH hC]) hnr.le
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hS (fun R => (b R)ᵀ) i j (fun h => ((hboth i).1 j h).2.trans hc) (fun k => (hboth k).2.2.trans hq)
    | inr j => exact hX j
  | inr i =>
    cases j with
    | inl j => exact hX i
    | inr j => exact hS b i j (fun h => ((hboth i).1 j h).1.trans hc) (fun k => (hboth k).2.1.trans hq)

end Erdos725.Articulo2
