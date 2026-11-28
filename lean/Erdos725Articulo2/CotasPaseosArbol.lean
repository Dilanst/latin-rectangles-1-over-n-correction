import Erdos725Articulo2.Cuadrado

namespace Erdos725.Articulo2

theorem paseos_fuera_alcance (a : ℕ) {l h : ℕ} (hl : l<h) : paseosArbol a l h=0 := by
  induction l generalizing h with
  | zero => simp [paseosArbol, Nat.ne_of_gt hl]
  | succ l ih =>
    cases h with
    | zero => omega
    | succ h => simp [paseosArbol,ih (show l<h by omega),ih (show l<h+2 by omega)]

theorem cota_paseos_arbol (a l h : ℕ) :
    paseosArbol a l h ≤ 2^l*a^((l-h)/2) := by
  induction l generalizing h with
  | zero => by_cases he : h=0 <;> simp [he,paseosArbol]
  | succ l ih =>
    cases h with
    | zero =>
      by_cases hl : l<1
      · simp only [paseosArbol,paseos_fuera_alcance a hl,mul_zero,Nat.zero_le]
      · have he : (l-1)/2+1=(l+1)/2 := by omega
        rw [paseosArbol,Nat.sub_zero]
        apply (Nat.mul_le_mul_left a (ih 1)).trans
        calc
          _ = 2^l*a^((l+1)/2) := by rw [←he,pow_succ]; ring
          _ ≤ 2^(l+1)*a^((l+1)/2) := Nat.mul_le_mul_right _ (by rw [pow_succ]; omega)
    | succ h =>
      have hx : l+1-(h+1)=l-h := by omega
      rw [paseosArbol,hx]
      have hh : (a-1)*paseosArbol a l (h+2)≤2^l*a^((l-h)/2) := by
        by_cases hl : l<h+2
        · simp [paseos_fuera_alcance a hl]
        · have he : (l-(h+2))/2+1=(l-h)/2 := by omega
          exact (Nat.mul_le_mul (Nat.sub_le a 1) (ih (h+2))).trans_eq (by rw [←he,pow_succ]; ring)
      calc
        _ ≤ 2^l*a^((l-h)/2)+2^l*a^((l-h)/2) := Nat.add_le_add (ih h) hh
        _ = _ := by rw [pow_succ]; ring

theorem cota_momento_arbol (a r : ℕ) : paseosArbol a (2*r) 0 ≤ (4*a)^r := by
  have h := cota_paseos_arbol a (2*r) 0
  simpa [pow_mul,mul_pow] using h

end Erdos725.Articulo2
