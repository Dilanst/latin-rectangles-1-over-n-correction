import Erdos725Articulo2.PotenciasParaExpansion
import Erdos725Articulo2.SeriePesoArbol
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Finset Set Erdos725.Articulo1
open private cotas_termino_arbol from Erdos725Articulo2.SeriePesoArbol
namespace Erdos725.Articulo2

private theorem serie_raices_multiset (s : Multiset ℝ) {t : ℝ} (ht : 0<t)
    (hs : ∀ x∈s, 0≤x ∧ x<t) :
    0<(s.map (t-·)).prod ∧ HasSum (fun q : ℕ => (s.map (fun x => x^(q+1))).sum/
      (((q:ℝ)+1)*t^(q+1))) ((s.card:ℝ)*Real.log t-Real.log (s.map (t-·)).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero,Multiset.prod_zero,Multiset.sum_zero,Multiset.card_zero,
      Nat.cast_zero,zero_mul,Real.log_one,sub_zero,zero_div]; exact ⟨zero_lt_one,hasSum_zero⟩
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self ..)
    obtain ⟨hprod,hser⟩ := ih (fun v hv => hs v (Multiset.mem_cons_of_mem hv))
    have hh : |x/t|<1 := by rw [abs_of_nonneg (div_nonneg hx.1 ht.le),div_lt_one ht]; exact hx.2
    have he := (Real.hasSum_pow_div_log_of_abs_lt_one hh).add hser
    have hlog : -Real.log (1-x/t)=Real.log t-Real.log (t-x) := by
      rw [show 1-x/t=(t-x)/t by field_simp,Real.log_div (sub_pos.mpr hx.2).ne' ht.ne']
      ring
    rw [hlog] at he
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add_one]
    refine ⟨mul_pos (sub_pos.mpr hx.2) hprod,?_⟩
    rw [Real.log_mul (sub_pos.mpr hx.2).ne' hprod.ne']
    convert he using 1
    · funext q; rw [div_pow,add_div]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    · ring

noncomputable def diferenciaPotenciasE {n : ℕ} (a : ℕ) (G : Soporte n) (r : ℕ) : ℝ :=
  (n:ℝ)*paseosArbol a (2*r) 0-((raicesMu G).map (fun x => x^r)).sum

noncomputable def terminoDefectoE {n : ℕ} (a : ℕ) (G : Soporte n) (t : ℝ) (q : ℕ) : ℝ :=
  diferenciaPotenciasE a G (q+1)/(((q:ℝ)+1)*t^(q+1))

theorem serie_log_soporteE {a n : ℕ} (ha : 2≤a) (hn : 128*a≤n)
    {G : Soporte n} (hG : G∈soportesRegulares a n) {t : ℝ} (ht0 : (n:ℝ)/8≤t) :
    0<polinomioMu G t ∧
      HasSum (terminoDefectoE a G t) (Real.log (polinomioMu G t)-(n:ℝ)*psiArbol a t) := by
  have ha' : 2≤(a:ℝ) := by exact_mod_cast ha
  have hn' : 128*(a:ℝ)≤n := by exact_mod_cast hn
  have hN : (0:ℝ)<n := by linarith
  have ht : 0<t := by linarith
  obtain ⟨hcard,hbound,hm⟩ := heilmann_lieb_soporte ha hG
  obtain ⟨hp,hpser⟩ := serie_raices_multiset (raicesMu G) ht (fun x hx => ⟨(hbound x hx).1,by linarith [(hbound x hx).2]⟩)
  rw [←hm,hcard] at hpser
  rw [←hm] at hp
  let s := (n:ℝ)/t
  have hs0 : 0≤s := (div_pos hN ht).le
  have hs8 : s≤8 := (div_le_iff₀ ht).mpr (by linarith)
  have hr : 0≤8*(4*(a:ℝ))/(n:ℝ) := by positivity
  have hr1 : 8*(4*(a:ℝ))/(n:ℝ)<1 := (div_lt_iff₀ hN).mpr (by linarith)
  have hb (q) := cotas_termino_arbol (a:=a) (show 0<n by omega) hs0 hs8 q
  have hsum : Summable (terminoArbolE a n s) := Summable.of_nonneg_of_le (fun q => (hb q).1)
    (fun q => (hb q).2.1) ((hasSum_geometric_of_lt_one hr hr1).mul_left _).summable
  let f (q : ℕ) := (paseosArbol a (2*(q+1)) 0:ℝ)/(((q:ℝ)+1)*t^(q+1))
  have heq : terminoArbolE a n s=f := by
    funext q
    dsimp [terminoArbolE,f,s]
    rw [show (n:ℝ)/t/(n:ℝ)=t⁻¹ by field_simp,inv_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [heq] at hsum
  have he := (hsum.hasSum.mul_left (n:ℝ)).sub hpser
  refine ⟨hp,?_⟩
  convert he using 1
  · funext q; dsimp [terminoDefectoE,diferenciaPotenciasE,f]; ring
  · dsimp [psiArbol,f]; ring

end Erdos725.Articulo2
