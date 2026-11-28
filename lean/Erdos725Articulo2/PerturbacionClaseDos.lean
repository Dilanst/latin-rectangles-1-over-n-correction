import Erdos725Articulo2.PerturbacionWickMedia
import Erdos725Articulo2.ExcesoDosFisico

open Finset Erdos725.Articulo1 Erdos725.Articulo1.Diagramas Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

private theorem numero_wick_factorial (p : ℕ) : numeroParesWick p=Nat.doubleFactorial (2*p-1) := by
  induction p with
  | zero => decide
  | succ p ih =>
    cases p with
    | zero => decide
    | succ p =>
      rw [numeroParesWick,ih,show 2*(p+1+1)-1=(2*(p+1)-1)+2 by omega,Nat.doubleFactorial_add_two]
      congr 1

private theorem media_suma_finita {m n : ℕ} {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f g : ι→Rect m n→ℝ) {H : ℝ} (h : ∀ i∈S, mediaRect (fun R => |f i R-g i R|)≤H) :
    mediaRect (fun R => |(∑ i ∈ S, f i R)-(∑ i ∈ S, g i R)|)≤S.card*H := by
  induction S using Finset.induction_on with
  | empty => simp [mediaRect]
  | insert x l hx ih =>
    have hh (R : Rect m n) : |(f x R+∑ i∈l, f i R)-(g x R+∑ i∈l, g i R)|≤
        |f x R-g x R|+|(∑ i∈l, f i R)-(∑ i∈l, g i R)| := by
      rw [show (f x R+∑ i∈l, f i R)-(g x R+∑ i∈l, g i R)=
        (f x R-g x R)+((∑ i∈l, f i R)-(∑ i∈l, g i R)) by ring]
      exact abs_add_le .. 
    simp only [sum_insert hx,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    apply (mediaRect_monoF2 hh).trans
    rw [mediaRect_sumaF2]
    exact (add_le_add (h x (by simp)) (ih (fun i hi => h i (mem_insert_of_mem hi)))).trans_eq (by ring)

/-- El error medio por entrada atraviesa la clase física de exceso dos íntegra.
Cada soporte y cada elección de emparejamiento se cuentan con su multiplicidad. -/
theorem perturbacion_clase_dos {m n : ℕ} (hn : 0<n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι=2*n) (V W : Rect m n→ι→ι→ℝ) {a δ : ℝ} (ha : 1≤a) (hδ : 0≤δ)
    (hV : ∀ R i j, |V R i j|≤a/n) (hW : ∀ R i j, |W R i j|≤a/n)
    (hD : ∀ i j, mediaRect (fun R => |V R i j-W R i j|)≤(a/n)*δ) :
    mediaRect (fun R => |claseWickFisica (V R) 2-claseWickFisica (W R) 2|)≤
      48*δ*(96*a^2*(2*a)^2/n)^2 := by
  classical
  have ha0 : 0≤a := by linarith
  have hm0 : 0≤a/(n:ℝ) := by positivity
  have hweight (b : ℝ) (hb : |b|≤1) (f g : Rect m n→ℝ) :
      mediaRect (fun R => |b*f R-b*g R|) ≤ mediaRect (fun R => |f R-g R|) := by
    apply mediaRect_monoF2
    intro R
    rw [←mul_sub,abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (abs_nonneg (f R-g R))
  let v (c : Composition 4) := c.length
  let S (c : Composition 4) := (univ : Finset ι).powersetCard c.length
  let f (c : Composition 4) (s : Finset ι) (A : Rect m n→ι→ι→ℝ) (R : Rect m n) :=
    pesoGrados (gradosTipo (j:=2) c s)*wick (A R) (v c+2) (patasGrados (gradosTipo (j:=2) c s))
  let L := (96*a^2*(2*a)^2/n)^2
  have hone (c : Composition 4) :
      mediaRect (fun R => |(∑ s∈S c, f c s V R)-(∑ s∈S c, f c s W R)|)≤6*δ*L := by
    let p := v c+2
    have hv : v c≤4 := c.length_le
    have hp : (p:ℝ)≤6 := by exact_mod_cast (show p≤6 by dsimp only [p]; omega)
    have hinner (s : Finset ι) (hs : s∈S c) :
        mediaRect (fun R => |f c s V R-f c s W R|)≤6*δ*(numeroParesWick p*(a/n)^p) := by
      have hl : (patasGrados (gradosTipo (j:=2) c s)).length=2*p := by
        rw [longitud_patas,suma_grados_tipo (j:=2) c s (mem_powersetCard.mp hs).2]
      have hwick := perturbacion_wick_media V W hm0 hV hW hD _ _ hl
      apply (hweight _ (peso_grados_le _) _ _).trans (hwick.trans _)
      have hcomp := mul_le_mul_of_nonneg_right hp (show 0≤(numeroParesWick p:ℝ)*(a/n)^p*δ by positivity)
      convert hcomp using 1 <;> ring
    apply (media_suma_finita (S c) _ _ hinner).trans
    have hc := coef_por_tipo (j:=2) hn hv ha (b:=2*a) (by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha)])
    have hc' := hc.trans_eq (show (48*a^2*(2*a)^2*(2:ℕ)/n)^2=L by dsimp [L]; ring)
    dsimp only [S]
    simp only [card_powersetCard,card_univ,hcard,numero_wick_factorial]
    dsimp only [p,v] at hc' ⊢
    convert (mul_le_mul_of_nonneg_left hc' (show 0≤6*δ by positivity)) using 1
    ring
  apply (media_suma_finita univ _ _ (fun c _ => hone c)).trans_eq
  simp only [card_univ,composition_card]
  norm_num
  dsimp only [L]
  ring

end Erdos725.Articulo2
