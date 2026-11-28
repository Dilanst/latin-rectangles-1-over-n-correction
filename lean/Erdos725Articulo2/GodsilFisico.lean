import Erdos725Articulo2.GodsilDerivada
import Erdos725Articulo2.ReversoFactorizacion

open Finset PowerSeries
namespace Erdos725.Articulo2

private noncomputable def serieGeometrica (b : ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => b^k

private noncomputable def factorRaiz (b : ℝ) : PowerSeries ℝ := 1-C b*X

private theorem factor_geometrica (b : ℝ) : factorRaiz b * serieGeometrica b=1 := by
  rw [factorRaiz,sub_mul,one_mul,mul_assoc]
  ext k
  cases k with
  | zero => simp [serieGeometrica]
  | succ k =>
    simp only [map_sub,coeff_C_mul,coeff_succ_X_mul,serieGeometrica,coeff_mk,pow_succ,coeff_one]
    rw [if_neg (by omega)]
    ring

private theorem factores_derivada (s : Multiset ℝ) :
    (s.map factorRaiz).prod * (s.map serieGeometrica).sum =
      (s.card : PowerSeries ℝ)*(s.map factorRaiz).prod -
        X*PowerSeries.derivative ℝ (s.map factorRaiz).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons b s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
      Derivation.leibniz,smul_eq_mul]
    have hd : PowerSeries.derivative ℝ (factorRaiz b) = -C b := by
      simp [factorRaiz,Derivation.leibniz]
    rw [hd]
    have hE := factor_geometrica b
    have hf : factorRaiz b=1-C b*X := rfl
    linear_combination (s.map factorRaiz).prod*hE + factorRaiz b*ih - (s.map factorRaiz).prod*hf

private theorem factores_ne_cero (s : Multiset ℝ) : (s.map factorRaiz).prod ≠ 0 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons]
    apply mul_ne_zero _ ih
    intro hh
    have he := congrArg (PowerSeries.constantCoeff (R:=ℝ)) hh
    simp [factorRaiz] at he

theorem series_godsil_soporte {a n : ℕ} (ha : 2≤a) {G : Soporte n} (hG : G ∈ soportesRegulares a n) :
    (∑ v : VerticeSoporte n, (grafoSoporte G).serieVueltas univ v)=
      2*((raicesMu G).map serieGeometrica).sum := by
  let H := grafoSoporte G
  let s := raicesMu G
  let F := (s.map factorRaiz).prod
  let U := (s.map serieGeometrica).sum
  let W := ∑ v : VerticeSoporte n, H.serieVueltas univ v
  have hc : s.card=n := (heilmann_lieb_soporte ha hG).1
  have hf : H.reverso univ (X : PowerSeries ℝ)=F := reverso_factores_serie ha hG
  have he : W * F = ∑ v : VerticeSoporte n, H.reverso (univ.erase v) (X : PowerSeries ℝ) := by
    unfold W
    rw [← hf,sum_mul]
    exact sum_congr rfl (fun v _ => H.godsil_cociente univ v (mem_univ _))
  have h1 := H.suma_borrados_derivada univ
  rw [hf,card_univ,Fintype.card_sum,Fintype.card_fin,Nat.cast_add] at h1
  have h2 := factores_derivada s
  rw [hc] at h2
  change F*U=(n:PowerSeries ℝ)*F-X*PowerSeries.derivative ℝ F at h2
  rw [h1] at he
  change W=2*U
  apply mul_right_cancel₀ (factores_ne_cero s)
  change W*F=(2*U)*F
  linear_combination he-2*h2

/-- Lema μ(c) de Godsil, para todos los órdenes incluido cero. -/
theorem godsil_soporte {a n : ℕ} (ha : 2≤a) {G : Soporte n} (hG : G ∈ soportesRegulares a n)
    (r : ℕ) : ((raicesMu G).map (fun θ => θ^r)).sum =
      (∑ v : VerticeSoporte n, ((grafoSoporte G).vueltasRaiz r univ v : ℝ))/2 := by
  have h := congrArg (PowerSeries.coeff (R:=ℝ) r) (series_godsil_soporte ha hG)
  simp only [map_sum,GrafoAristas.serieVueltas,coeff_mk,two_mul,map_add,map_multiset_sum,
    Multiset.map_map,Function.comp_def,serieGeometrica] at h
  linarith only [h]

end Erdos725.Articulo2
