import Erdos725Articulo2.GodsilFisico

open Finset PowerSeries
namespace Erdos725.Articulo2

/-- Número por primera excursión, con d hijos en la raíz y a−1 en
todos los demás vértices del árbol a-regular. -/
def vueltasRegulares (a : ℕ) : (r d : ℕ) → ℕ
  | 0, _ => 1
  | r+1, d => ∑ j : Fin (r+1), vueltasRegulares a j.val d *
      (d*vueltasRegulares a (r-j.val) (a-1))
termination_by r _ => r
decreasing_by all_goals omega

theorem grado_al_borrar {V : Type*} [Fintype V] [DecidableEq V] (G : GrafoAristas V)
    {a : ℕ} (hdeg : ∀ v, (G.vecinos v).card ≤ a) (S : Finset V) (v w : V)
    (hw : w ∈ G.vecinos v ∩ S.erase v) : (G.vecinos w ∩ (S.erase v).erase w).card ≤ a-1 := by
  have hh : (G.vecinos w ∩ (S.erase v).erase w).card < (G.vecinos w).card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩
    intro he
    have hv := G.simetria (mem_inter.mp hw).1
    rw [← he] at hv
    exact notMem_erase v S (mem_of_mem_erase (mem_inter.mp hv).2)
  have h := hdeg w
  omega

theorem vueltasRaiz_le_regulares {V : Type*} [Fintype V] [DecidableEq V] (G : GrafoAristas V)
    {a : ℕ} (hg : ∀ v, (G.vecinos v).card ≤ a) (r : ℕ) (S : Finset V) (v : V) (d : ℕ)
    (hd : (G.vecinos v ∩ S.erase v).card ≤ d) :
    G.vueltasRaiz r S v ≤ vueltasRegulares a r d := by
  induction r using Nat.strong_induction_on generalizing d S v with
  | h r ih =>
    cases r with
    | zero => simp [GrafoAristas.vueltasRaiz,vueltasRegulares]
    | succ r =>
      rw [GrafoAristas.vueltasRaiz,vueltasRegulares]
      apply sum_le_sum
      intro j _
      apply Nat.mul_le_mul (ih j j.isLt _ _ d hd)
      calc
        _ ≤ ∑ _w ∈ G.vecinos v ∩ S.erase v, vueltasRegulares a (r-j.val) (a-1) := by
          apply sum_le_sum
          intro w hw
          exact ih (r-j.val) (by omega) _ _ _ (grado_al_borrar G hg _ _ _ hw)
        _ ≤ _ := by simpa using Nat.mul_le_mul_right (vueltasRegulares a (r-j.val) (a-1)) hd

noncomputable def serieRegular (a d : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun r => (vueltasRegulares a r d : ℝ)

theorem serieRegular_excursion (a d : ℕ) : serieRegular a d=
    1+X*(serieRegular a d*((d:PowerSeries ℝ)*serieRegular a (a-1))) := by
  ext r
  cases r with
  | zero => simp [serieRegular,vueltasRegulares]
  | succ r =>
    rw [map_add,coeff_one,if_neg (by omega),zero_add,coeff_succ_X_mul,coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [serieRegular,coeff_mk,vueltasRegulares,Nat.cast_sum,Nat.cast_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j => (vueltasRegulares a j d : ℝ) *
      ((d:ℝ)*vueltasRegulares a (r-j) (a-1))) _]
    apply sum_congr rfl
    intro j _
    rw [show (d:PowerSeries ℝ)=PowerSeries.C (d:ℝ) by simp,coeff_C_mul,coeff_mk]

/-- Identificación con la recurrencia por distancia a la raíz fijada en F1. -/
theorem vueltasRegulares_eq_paseosArbol (a r : ℕ) :
    vueltasRegulares a r a = paseosArbol a (2*r) 0 := by
  let e := PowerSeries.expand (R:=ℝ) 2 (by decide)
  let U := e (serieRegular a (a-1))
  let R := e (serieRegular a a)
  let B := (X : PowerSeries ℝ)*U
  let F (h : ℕ) := B^h*R
  let b := (a-1 : ℕ)
  have he (d : ℕ) : e (serieRegular a d)=1+X^2*(e (serieRegular a d)*((d:PowerSeries ℝ)*U)) := by
    have hh := congrArg e (serieRegular_excursion a d)
    simpa only [e,U,map_add,map_one,map_mul,map_natCast,expand_X] using hh
  have hB : B=X+X*((b:PowerSeries ℝ)*B^2) := by
    have h := he b
    change U=1+X^2*(U*((b:PowerSeries ℝ)*U)) at h
    dsimp only [B]
    linear_combination X*h
  have h0 : F 0=1+X*((a:PowerSeries ℝ)*F 1) := by
    have h := he a
    change R=1+X^2*(R*((a:PowerSeries ℝ)*U)) at h
    simp only [F,pow_zero,one_mul,pow_one,B]
    linear_combination h
  have hF (h : ℕ) : F (h+1)=X*(F h+(b:PowerSeries ℝ)*F (h+2)) := by
    simp only [F,pow_succ]
    linear_combination B^h*R*hB
  have hcm (l d : ℕ) (f : PowerSeries ℝ) :
      coeff l ((d:PowerSeries ℝ)*f)=(d:ℝ)*coeff l f := by
    rw [show (d:PowerSeries ℝ)=PowerSeries.C (d:ℝ) by simp,coeff_C_mul]
  have hcoef (l h : ℕ) : coeff l (F h)=(paseosArbol a l h : ℝ) := by
    induction l generalizing h with
    | zero =>
      cases h with
      | zero => rw [h0]; simp [paseosArbol]
      | succ h => rw [hF]; simp [paseosArbol]
    | succ l ih =>
      cases h with
      | zero =>
        rw [h0,map_add,coeff_one,if_neg (by omega),zero_add,coeff_succ_X_mul,hcm,ih,paseosArbol,Nat.cast_mul]
      | succ h =>
        rw [hF,coeff_succ_X_mul,map_add,hcm,ih,ih,paseosArbol,Nat.cast_add,Nat.cast_mul]
  have hh := hcoef (2*r) 0
  simp only [F,pow_zero,one_mul,R,e,coeff_expand_mul,serieRegular,coeff_mk] at hh
  exact_mod_cast hh

theorem potencia_le_arbol {a n : ℕ} (ha : 2 ≤ a) {G : Soporte n} (hG : G ∈ soportesRegulares a n) (r : ℕ) :
    0 ≤ ((raicesMu G).map (fun θ => θ^r)).sum ∧
      ((raicesMu G).map (fun θ => θ^r)).sum ≤ (n:ℝ)*paseosArbol a (2*r) 0 := by
  let H := grafoSoporte G
  have hdeg (v : VerticeSoporte n) : (H.vecinos v).card ≤ a := (grados_grafo_soporte hG v).le
  have hv (v : VerticeSoporte n) : H.vueltasRaiz r univ v ≤ paseosArbol a (2*r) 0 := by
    rw [← vueltasRegulares_eq_paseosArbol]
    exact vueltasRaiz_le_regulares H hdeg _ _ _ _ ((card_le_card inter_subset_left).trans (hdeg v))
  rw [godsil_soporte ha hG]
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  calc
    _ ≤ ∑ _v : VerticeSoporte n, (paseosArbol a (2*r) 0 : ℝ) := by
      apply sum_le_sum
      intro v _
      exact_mod_cast hv v
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
      ring


end Erdos725.Articulo2
