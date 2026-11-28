import Erdos725Articulo2.HeilmannLiebFisico

open Finset
namespace Erdos725.Articulo2

private theorem producto_reciproco (t : ℝ) (ht : t≠0) (s : Multiset ℝ) :
    t^s.card*(s.map (t⁻¹-·)).prod=(s.map (fun b => 1-b*t)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons b s ih =>
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,pow_succ]
    have he : t*(t⁻¹-b)=1-b*t := by field_simp
    rw [← ih,← he]
    ring

theorem reverso_factores {a n : ℕ} (ha : 2≤a) {G : Soporte n} (hG : G ∈ soportesRegulares a n)
    (t : ℝ) : (grafoSoporte G).reverso univ t=((raicesMu G).map (fun b => 1-b*t)).prod := by
  obtain ⟨hc,_,hf⟩ := heilmann_lieb_soporte ha hG
  rw [GrafoAristas.reverso,suma_card_emparejamientos]
  by_cases ht : t=0
  · subst t
    rw [sum_eq_single 0]
    · simp [numeroEmparejamientos_cero]
    · intro k _ hk
      simp [hk]
    · simp
  rw [← producto_reciproco t ht,hc,← hf,polinomioMu,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hn : k+(n-k)=n := by have h := mem_range.mp hk; omega
  have hp : t^n*(t⁻¹)^(n-k)=t^k := by
    calc
      _ = (t^k*t^(n-k))*(t⁻¹)^(n-k) := by rw [← pow_add,hn]
      _ = _ := by rw [inv_pow]; field_simp
  rw [show -t=(-1:ℝ)*t by ring,mul_pow]
  linear_combination (-1:ℝ)^k * (numeroEmparejamientos G k : ℝ)*hp.symm

theorem reverso_factores_serie {a n : ℕ} (ha : 2≤a) {G : Soporte n} (hG : G ∈ soportesRegulares a n) :
    (grafoSoporte G).reverso univ (PowerSeries.X : PowerSeries ℝ)=
      ((raicesMu G).map (fun b => 1-PowerSeries.C b*PowerSeries.X)).prod := by
  let H := grafoSoporte G
  let p := H.reverso univ (Polynomial.X : Polynomial ℝ)
  let q := ((raicesMu G).map (fun b => 1-Polynomial.C b*Polynomial.X)).prod
  have hpq : p=q := by
    apply Polynomial.funext
    intro t
    simp only [p,q,H,GrafoAristas.reverso,Polynomial.eval_finset_sum,Polynomial.eval_pow,
      Polynomial.eval_neg,Polynomial.eval_X,Polynomial.eval_multiset_prod,Multiset.map_map,
      Function.comp_def,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C]
    exact reverso_factores ha hG t
  let f : Polynomial ℝ →ₐ[ℝ] PowerSeries ℝ := Polynomial.aeval PowerSeries.X
  have h := congrArg f hpq
  change f p=f q at h
  simp only [p,q,H,GrafoAristas.reverso,map_sum,map_pow,map_neg,f,Polynomial.aeval_X,
    map_multiset_prod,Multiset.map_map,Function.comp_def,map_sub,map_one,map_mul,Polynomial.aeval_C] at h
  exact h

end Erdos725.Articulo2
