import Erdos725Articulo1.NormaWick
import Erdos725Articulo2.ErrorCubicoF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.Diagramas Erdos725.Articulo1.VarianzaFila
open private ocurrencias_long from Erdos725Articulo1.NormaWick

namespace Erdos725.Articulo2

/-- Número de emparejamientos de una lista de longitud 2p. -/
def numeroParesWick : ℕ→ℕ
  | 0 => 1
  | p+1 => (2*p+1)*numeroParesWick p

private theorem abs_suma_lista {ι : Type*} (f : ι→ℝ) (l : List ι) {H : ℝ}
    (h : ∀ i∈l, |f i|≤H) : |(l.map f).sum|≤l.length*H := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le ..).trans ((add_le_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))).trans_eq (by ring))

theorem cota_wick_fisica {ι : Type*} (V : ι→ι→ℝ) {M : ℝ} (hM : 0≤M)
    (hV : ∀ i j, |V i j|≤M) (p : ℕ) (l : List ι) (hl : l.length=2*p) :
    |wick V p l|≤numeroParesWick p*M^p := by
  induction p generalizing l with
  | zero =>
    have hnil : l=[] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst l; simp [wick,numeroParesWick]
  | succ p ih =>
    cases l with
    | nil => simp at hl
    | cons a t =>
      have ht : t.length=2*p+1 := by simp only [List.length_cons] at hl; omega
      let Y := eligeOcurrencia t
      have hy (y) (hy : y∈Y) : y.2.length=2*p := by have he := (ocurrencias_long t).2 y hy; omega
      change |(Y.map (fun y => V a y.1*wick V p y.2)).sum|≤_
      have hb (y) (h : y∈Y) : |V a y.1*wick V p y.2|≤M*(numeroParesWick p*M^p) := by
        rw [abs_mul]; exact mul_le_mul (hV ..) (ih _ (hy _ h)) (abs_nonneg _) hM
      apply (abs_suma_lista _ _ hb).trans_eq
      dsimp only [Y]
      rw [(ocurrencias_long t).1,ht,numeroParesWick,pow_succ]
      push_cast; ring

private theorem media_suma_lista {m n : ℕ} {ι : Type*} (f g : ι→Rect m n→ℝ)
    (l : List ι) {H : ℝ} (h : ∀ i∈l, mediaRect (fun R => |f i R-g i R|)≤H) :
    mediaRect (fun R => |(l.map (fun i => f i R)).sum-(l.map (fun i => g i R)).sum|)≤l.length*H := by
  induction l with
  | nil => simp [mediaRect]
  | cons x l ih =>
    have hh (R : Rect m n) : |(f x R+(l.map (fun i => f i R)).sum)-(g x R+(l.map (fun i => g i R)).sum)|≤
        |f x R-g x R|+|(l.map (fun i => f i R)).sum-(l.map (fun i => g i R)).sum| := by
      rw [show (f x R+(l.map (fun i => f i R)).sum)-(g x R+(l.map (fun i => g i R)).sum)=
        (f x R-g x R)+((l.map (fun i => f i R)).sum-(l.map (fun i => g i R)).sum) by ring]
      exact abs_add_le .. 
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply (mediaRect_monoF2 hh).trans
    rw [mediaRect_sumaF2]
    exact (add_le_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))).trans_eq (by ring)

/-- Cada elección de una entrada corregida cuesta δ en media. La cota
es lineal en el número de enlaces y sirve para cualquier lista de patas,
incluidas las que contienen índices repetidos. -/
theorem perturbacion_wick_media {m n : ℕ} {ι : Type*} (V W : Rect m n→ι→ι→ℝ)
    {M δ : ℝ} (hM : 0≤M) (hV : ∀ R i j, |V R i j|≤M) (hW : ∀ R i j, |W R i j|≤M)
    (hD : ∀ i j, mediaRect (fun R => |V R i j-W R i j|)≤M*δ)
    (p : ℕ) (l : List ι) (hl : l.length=2*p) :
    mediaRect (fun R => |wick (V R) p l-wick (W R) p l|)≤p*numeroParesWick p*M^p*δ := by
  induction p generalizing l with
  | zero =>
    have hnil : l=[] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst l; simp [wick,mediaRect]
  | succ p ih =>
    cases l with
    | nil => simp at hl
    | cons a t =>
      have ht : t.length=2*p+1 := by simp only [List.length_cons] at hl; omega
      let Y := eligeOcurrencia t
      let C := (numeroParesWick p:ℝ)*M^p
      have hC : 0≤C := by dsimp [C]; positivity
      have hy (y) (hy : y∈Y) : y.2.length=2*p := by have he := (ocurrencias_long t).2 y hy; omega
      have hsingle (y) (hh : y∈Y) :
          mediaRect (fun R => |V R a y.1*wick (V R) p y.2-W R a y.1*wick (W R) p y.2|)≤
            C*(M*δ)+M*((p:ℝ)*numeroParesWick p*M^p*δ) := by
        have hpt (R : Rect m n) :
            |V R a y.1*wick (V R) p y.2-W R a y.1*wick (W R) p y.2|≤
            C*|V R a y.1-W R a y.1|+M*|wick (V R) p y.2-wick (W R) p y.2| := by
          rw [show V R a y.1*wick (V R) p y.2-W R a y.1*wick (W R) p y.2=
            wick (V R) p y.2*(V R a y.1-W R a y.1)+W R a y.1*(wick (V R) p y.2-wick (W R) p y.2) by ring]
          apply (abs_add_le ..).trans
          simp only [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right (cota_wick_fisica _ hM (hV R) _ _ (hy _ hh)) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hW ..) (abs_nonneg _))
        apply (mediaRect_monoF2 hpt).trans
        rw [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_escalarF2]
        exact add_le_add (mul_le_mul_of_nonneg_left (hD ..) hC) (mul_le_mul_of_nonneg_left (ih _ (hy _ hh)) hM)
      apply (media_suma_lista (fun y R => V R a y.1*wick (V R) p y.2)
        (fun y R => W R a y.1*wick (W R) p y.2) Y hsingle).trans_eq
      dsimp only [Y,C]
      rw [(ocurrencias_long t).1,ht,numeroParesWick,pow_succ]
      push_cast; ring

end Erdos725.Articulo2
