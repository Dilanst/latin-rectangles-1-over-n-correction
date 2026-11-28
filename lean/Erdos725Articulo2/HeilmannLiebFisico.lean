import Erdos725Articulo2.GrafoSoporteFisico

open Finset Polynomial
namespace Erdos725.Articulo2

noncomputable def polinomioEmparejamientos {n : ℕ} (G : Soporte n) : ℂ[X] :=
  ∑ k ∈ range (n+1), monomial (n-k) ((-1:ℂ)^k*numeroEmparejamientos G k)

theorem eval_emp {n : ℕ} (G : Soporte n) (z : ℂ) :
    (polinomioEmparejamientos G).eval z=evaluaMu G z := by
  simp only [polinomioEmparejamientos,eval_finset_sum,eval_monomial,evaluaMu]

private theorem grado_y_monico {n : ℕ} (G : Soporte n) :
    (polinomioEmparejamientos G).natDegree=n ∧ (polinomioEmparejamientos G).Monic := by
  have hle : (polinomioEmparejamientos G).natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ (fun k _ => (natDegree_monomial_le _).trans (Nat.sub_le _ _))
  have hc : (polinomioEmparejamientos G).coeff n=1 := by
    simp only [polinomioEmparejamientos,finset_sum_coeff,coeff_monomial]
    rw [sum_eq_single 0]
    · simp [numeroEmparejamientos_cero]
    · intro k hk hn
      exact if_neg (by have hh := mem_range.mp hk; omega)
    · simp
  have hd := hle.antisymm (le_natDegree_of_ne_zero (hc ▸ one_ne_zero))
  exact ⟨hd,by simpa only [Monic,leadingCoeff,hd] using hc⟩

theorem eval_emp_real {n : ℕ} (G : Soporte n) (t : ℝ) :
    (polinomioEmparejamientos G).eval (t:ℂ) = (polinomioMu G t : ℂ) := by
  rw [eval_emp]
  simp [evaluaMu,polinomioMu]

/-- Toda raíz de μ tiene parte imaginaria nula y pertenece al intervalo de
Heilmann–Lieb. Se obtiene por inducción sobre subgrafos inducidos. -/
theorem raiz_emp_intervalo {a n : ℕ} (ha : 2 ≤ a) {G : Soporte n} (hG : G ∈ soportesRegulares a n)
    {z : ℂ} (hz : (polinomioEmparejamientos G).eval z=0) :
    z=(z.re:ℂ) ∧ 0≤z.re ∧ z.re<4*((a:ℝ)-1) := by
  let H := grafoSoporte G
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0<2)
  have hnz (w : ℂ) (hw : 0<w.im) (hwz : w^2=z) : False := by
    have hh := ((H.sistema ℂ).cociente_semiplano hw univ).1
    change H.funcion univ w ≠ 0 at hh
    apply hh
    rw [show H.funcion univ w=evaluaMu G (w^2) from funcion_grafo_cuadrado G w,hwz,← eval_emp,hz]
  have hqi : q.im=0 := by
    rcases lt_trichotomy 0 q.im with hh|hh|hh
    · exact (hnz q hh hq).elim
    · exact hh.symm
    · exact (hnz (-q) (by simpa using hh) (by simpa using hq)).elim
  have hqr : q=(q.re:ℂ) := Complex.ext rfl (by simpa using hqi)
  have hzr : z=((q.re^2:ℝ):ℂ) := by rw [← hq,Complex.ofReal_pow,← hqr]
  have hreal : z.re=q.re^2 := by rw [hzr,Complex.ofReal_re]
  refine ⟨by rw [hreal,hzr],hreal ▸ sq_nonneg _,?_⟩
  by_contra! hf
  let t := Real.sqrt z.re
  have ht : t^2=z.re := Real.sq_sqrt (hreal ▸ sq_nonneg _)
  have ha' : (2:ℝ)≤a := by exact_mod_cast ha
  have hb2 := Real.sq_sqrt (show 0≤(a:ℝ)-1 by linarith)
  have hside : 2*Real.sqrt ((a:ℝ)-1) ≤ t := by
    nlinarith [Real.sqrt_nonneg z.re,Real.sqrt_nonneg ((a:ℝ)-1)]
  have hdeg (v : VerticeSoporte n) : ((H.sistema ℝ).vecinos v).card ≤ a := (grados_grafo_soporte hG v).le
  have hne := ((H.sistema ℝ).cociente_rayo ha hdeg hside univ).1
  change H.funcion univ t ≠ 0 at hne
  apply hne
  rw [show H.funcion univ t=evaluaMu G (t^2) from funcion_grafo_cuadrado G t,ht]
  change polinomioMu G z.re=0
  apply Complex.ofReal_injective
  rw [← eval_emp_real,show (z.re:ℂ)=z by rw [hreal,hzr],hz]
  rfl

/-- Las n raíces físicas, contadas con multiplicidad. -/
noncomputable def raicesMu {n : ℕ} (G : Soporte n) : Multiset ℝ :=
  (polinomioEmparejamientos G).roots.map Complex.re

/-- Lema μ(b) del artículo, incluida la desigualdad estricta del extremo. -/
theorem heilmann_lieb_soporte {a n : ℕ} (ha : 2 ≤ a) {G : Soporte n} (hG : G ∈ soportesRegulares a n) :
    (raicesMu G).card=n ∧ (∀ θ ∈ raicesMu G, 0≤θ ∧ θ<4*((a:ℝ)-1)) ∧
      ∀ t : ℝ, polinomioMu G t=((raicesMu G).map (t-·)).prod := by
  let P := polinomioEmparejamientos G
  obtain ⟨hd,hm⟩ := grado_y_monico G
  have hs := IsAlgClosed.splits P
  have hh (z : ℂ) (hz : z ∈ P.roots) := raiz_emp_intervalo ha hG ((mem_roots hm.ne_zero).mp hz)
  refine ⟨?_,?_,?_⟩
  · rw [raicesMu,Multiset.card_map,← hs.natDegree_eq_card_roots,hd]
  · intro θ hθ
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hθ
    exact (hh z hz).2
  · intro t
    apply Complex.ofReal_injective
    rw [← eval_emp_real,hs.eval_eq_prod_roots_of_monic hm]
    change _ = Complex.ofRealHom (((raicesMu G).map (t-·)).prod)
    rw [map_multiset_prod,raicesMu,Multiset.map_map,Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z hz
    change (t:ℂ)-z=((t-z.re:ℝ):ℂ)
    rw [Complex.ofReal_sub,← (hh z hz).1]

end Erdos725.Articulo2
