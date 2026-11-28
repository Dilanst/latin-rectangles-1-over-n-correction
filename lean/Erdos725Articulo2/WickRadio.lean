import Erdos725Articulo2.PerturbacionWickMedia
import Erdos725Articulo2.IncidenciasRadio
import Erdos725Articulo2.ExcesoDosFisico

open Finset Erdos725.Articulo1 Erdos725.Articulo1.Diagramas
open private ocurrencias_long from Erdos725Articulo1.NormaWick
open private abs_suma_lista from Erdos725Articulo2.PerturbacionWickMedia
namespace Erdos725.Articulo2

private theorem mem_elegida {ι : Type*} {l : List ι} {y : ι×List ι}
    (h : y∈eligeOcurrencia l) : y.1∈l := by
  induction l generalizing y with
  | nil => simp [eligeOcurrencia] at h
  | cons a t ih =>
    simp only [eligeOcurrencia,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨q,hq,rfl⟩
    · simp
    · exact List.mem_cons_of_mem _ (ih (y:=q) hq)

theorem wick_radio_soporte {ι : Type*} [DecidableEq ι] (A : ι→ι→ℝ)
    (s : Finset ι) {u : ℝ} (hu : 0≤u) (ha : ∀ i j, |A i j| ≤ u)
    (p : ℕ) (l : List ι) (hl : l.length=2*(p+1)) (hs : ∀ i∈l, i∈s) :
    |wick A (p+1) l| ≤ (numeroParesWick (p+1):ℝ)*u^p*(∑ i∈s, ∑ j∈s, |A i j|) := by
  cases l with
  | nil => simp at hl
  | cons a t =>
    have ht : t.length=2*p+1 := by simp only [List.length_cons] at hl; omega
    let q := ∑ i∈s, ∑ j∈s, |A i j|
    have hq : 0≤q := sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
    let Y := eligeOcurrencia t
    have hb (y) (hy : y∈Y) : |A a y.1*wick A p y.2| ≤ q*((numeroParesWick p:ℝ)*u^p) := by
      have hlen : y.2.length=2*p := by have := (ocurrencias_long t).2 y hy; omega
      have h1 := single_le_sum (fun j (_ : j∈s) => abs_nonneg (A a j))
        (hs y.1 (List.mem_cons_of_mem _ (mem_elegida hy)))
      have h2 := single_le_sum (fun i (_ : i∈s) => sum_nonneg fun j (_ : j∈s) => abs_nonneg (A i j))
        (hs a (by simp))
      rw [abs_mul]
      exact mul_le_mul (h1.trans h2) (cota_wick_fisica A hu ha _ _ hlen) (abs_nonneg _) hq
    apply (abs_suma_lista _ Y hb).trans_eq
    rw [show Y.length=t.length from (ocurrencias_long t).1,ht,numeroParesWick]
    push_cast
    dsimp only [q]; ring

theorem patas_en_tipo {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ℕ} (c : Composition (2*j))
    (s : Finset ι) (h : s.card=c.length) : ∀ i∈patasGrados (gradosTipo c s), i∈s := by
  intro i hi
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hi
  by_contra hn
  by_cases hh : a∈s
  · have : i=a := List.eq_of_mem_replicate ha
    exact hn (this ▸ hh)
  · simp [gradosTipo,h,hh] at ha

end Erdos725.Articulo2
