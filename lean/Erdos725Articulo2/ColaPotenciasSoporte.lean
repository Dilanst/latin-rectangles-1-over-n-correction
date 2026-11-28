import Erdos725Articulo2.ArbolRegularPotencias

open Finset
namespace Erdos725.Articulo2

theorem regulares_le_catalan (a r d : ℕ) (hd : d≤a) :
    vueltasRegulares a r d ≤ catalan r*a^r := by
  induction r using Nat.strong_induction_on generalizing d with
  | h r ih =>
    cases r with
    | zero => simp [vueltasRegulares,catalan_zero]
    | succ r =>
      rw [vueltasRegulares,catalan_succ,sum_mul]
      apply sum_le_sum
      intro j _
      have hj : j.val+(r-j.val)=r := by omega
      calc
        _ ≤ (catalan j.val*a^j.val)*(a*(catalan (r-j.val)*a^(r-j.val))) :=
          Nat.mul_le_mul (ih j j.isLt d hd) (Nat.mul_le_mul hd (ih (r-j.val) (by omega) (a-1) (Nat.sub_le a 1)))
        _ = (catalan j.val*catalan (r-j.val))*((a^j.val*a^(r-j.val))*a) := by ring
        _ = _ := by rw [← pow_add,hj,pow_succ]

theorem paseosArbol_le_potencia (a r : ℕ) : paseosArbol a (2*r) 0 ≤ (4*a)^r := by
  rw [← vueltasRegulares_eq_paseosArbol,mul_pow]
  apply (regulares_le_catalan _ _ _ le_rfl).trans
  apply Nat.mul_le_mul_right
  calc
    catalan r ≤ (r+1)*catalan r := by nlinarith [Nat.zero_le (r*catalan r)]
    _ = r.centralBinom := succ_mul_catalan_eq_centralBinom r
    _ ≤ 2^(2*r) := Nat.choose_le_two_pow _ _
    _ = _ := by rw [pow_mul]; norm_num

theorem cola_potencias {a n : ℕ} (ha : 2≤a) {G : Soporte n} (hG : G ∈ soportesRegulares a n) (r : ℕ) :
    0 ≤ (n:ℝ)*paseosArbol a (2*r) 0-((raicesMu G).map (fun θ => θ^r)).sum ∧
    (n:ℝ)*paseosArbol a (2*r) 0-((raicesMu G).map (fun θ => θ^r)).sum ≤ n*(4*(a:ℝ))^r := by
  obtain ⟨hp,hu⟩ := potencia_le_arbol ha hG r
  refine ⟨sub_nonneg.mpr hu,(sub_le_self _ hp).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  exact_mod_cast paseosArbol_le_potencia a r

theorem paseosArbol_ocho (a : ℕ) : paseosArbol a 8 0=
    a^4+3*a^3*(a-1)+5*a^2*(a-1)^2+5*a*(a-1)^3 := by
  norm_num [paseosArbol]
  ring


end Erdos725.Articulo2
