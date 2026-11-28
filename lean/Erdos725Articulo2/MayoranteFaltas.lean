import Erdos725Articulo2.MayoranteCatalan
import Erdos725Articulo2.SegundoDefectoArbol

open Finset PowerSeries
namespace Erdos725.Articulo2

open Coeficientes

noncomputable def catalanEscalado (a : ℕ) : PowerSeries ℝ := rescale (a:ℝ) catalanSerieReal

private theorem coef_escalado (a r : ℕ) : coeff r (catalanEscalado a)=(a:ℝ)^r*catalan r := by
  rw [catalanEscalado,coeff_rescale,catalanSerieReal,coeff_mk]

private theorem escalado_noNeg (a : ℕ) : Positivos (catalanEscalado a) := by
  intro r
  rw [coef_escalado]
  positivity

private theorem regular_menor_escalado (a d : ℕ) (hd : d≤a) : Menor (serieRegular a d) (catalanEscalado a) := by
  intro r
  rw [serieRegular,coeff_mk,coef_escalado,mul_comm]
  exact_mod_cast regulares_le_catalan a r d hd

noncomputable def pasoMarcado (a : ℕ) : PowerSeries ℝ := X*(catalanEscalado a)^2

theorem coef_marca_escalada (a h r : ℕ) :
    coeff r ((pasoMarcado a)^(h+1)*catalanEscalado a) ≤
      if h+1≤r then (4:ℝ)^r*(a:ℝ)^(r-(h+1)) else 0 := by
  let C := catalanSerieReal
  let W := catalanEscalado a
  have he (F : PowerSeries ℝ) : (X*F^2)^(h+1)*F=X^(h+1)*F^(2*(h+1)+1) := by
    rw [mul_pow,pow_succ,← pow_mul]; ring
  change coeff r ((X*W^2)^(h+1)*W) ≤ _
  rw [he,coeff_X_pow_mul']
  by_cases hh : h+1≤r
  · rw [if_pos hh,if_pos hh]
    change coeff (r-(h+1)) ((rescale (a:ℝ) C)^(2*(h+1)+1)) ≤ _
    rw [← map_pow,coeff_rescale]
    have hp := catalan_marca_acotada h r
    rw [he,coeff_X_pow_mul',if_pos hh] at hp
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  · rw [if_neg hh,if_neg hh]

namespace GrafoAristas
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def mayoranteFaltas (G : GrafoAristas V) (a : ℕ) : ℕ → Finset V → V → ℕ → PowerSeries ℝ
  | 0, _, _, _ => 0
  | k+1,S,v,d => pasoMarcado a * (((d-(G.vecinos v ∩ S.erase v).card:ℕ):PowerSeries ℝ)*catalanEscalado a+
      ∑ w ∈ G.vecinos v ∩ S.erase v, G.mayoranteFaltas a k (S.erase v) w (a-1))

private theorem menor_multiplo {F H : PowerSeries ℝ} (n : ℕ) (h : Menor F H) :
    Menor ((n:PowerSeries ℝ)*F) ((n:PowerSeries ℝ)*H) := by
  intro r
  rw [show (n:PowerSeries ℝ)=C (n:ℝ) by simp,coeff_C_mul,coeff_C_mul]
  exact mul_le_mul_of_nonneg_left (h r) (Nat.cast_nonneg _)

theorem delta_menor_mayorante (G : GrafoAristas V) {a : ℕ} (hg : ∀ u, (G.vecinos u).card≤a)
    (S : Finset V) (v : V) (hv : v∈S) (d : ℕ) (hda : d≤a) (hd : (G.vecinos v ∩ S.erase v).card≤d) :
    Menor (G.delta a S v d) (G.mayoranteFaltas a S.card S v d) := by
  induction S using Finset.strongInductionOn generalizing v d with
  | _ S ih =>
    let T := G.vecinos v ∩ S.erase v
    let m := d-T.card
    let W := catalanEscalado a
    let B := serieRegular a (a-1)
    let R := serieRegular a d
    let P := G.serieVueltas S v
    let U := ∑ w ∈ T, G.delta a (S.erase v) w (a-1)
    let H := ∑ w ∈ T, G.mayoranteFaltas a (S.erase v).card (S.erase v) w (a-1)
    have hcard : S.card=(S.erase v).card+1 := by have h := card_erase_of_mem hv; have h' := Finset.card_pos.mpr ⟨v,hv⟩; omega
    rw [hcard,mayoranteFaltas,G.delta_formula a _ _ _ hd]
    change Menor ((X*(R*P))*((m:PowerSeries ℝ)*B+U)) (pasoMarcado a*((m:PowerSeries ℝ)*W+H))
    have h1 : Menor (R*P) (W*W) := by
      apply menor_producto (regular_menor_escalado a d hda)
      · intro r
        change (coeff r) (G.serieVueltas S v) ≤ coeff r W
        rw [serieVueltas,coeff_mk]
        apply (show (G.vueltasRaiz r S v:ℝ) ≤ vueltasRegulares a r d by exact_mod_cast vueltasRaiz_le_regulares G hg _ _ _ _ hd).trans
        simpa only [serieRegular,coeff_mk,W] using regular_menor_escalado a d hda r
      · intro r; simp [P,serieVueltas]
      · exact escalado_noNeg a
    have h2 : Menor U H := menor_suma T (fun w hw => ih (S.erase v) (erase_ssubset hv) w
      (mem_inter.mp hw).2 (a-1) (Nat.sub_le _ _) (grado_al_borrar G hg S v w hw))
    have h3 : Menor ((m:PowerSeries ℝ)*B+U) ((m:PowerSeries ℝ)*W+H) := by
      intro r
      simp only [map_add]
      exact add_le_add (menor_multiplo m (regular_menor_escalado a (a-1) (Nat.sub_le _ _)) r) (h2 r)
    apply menor_producto (by simpa only [pasoMarcado,pow_two] using menor_X h1) h3
    · intro r
      rw [map_add,show (m:PowerSeries ℝ)=C (m:ℝ) by simp,coeff_C_mul]
      apply add_nonneg
      · dsimp only [B]; rw [serieRegular,coeff_mk]; positivity
      · dsimp only [U]; rw [map_sum]; apply sum_nonneg
        intro w hw
        rw [G.coeff_delta]
        apply sub_nonneg.mpr
        exact_mod_cast vueltasRaiz_le_regulares G hg _ _ _ _ (grado_al_borrar G hg S v w hw)
    · exact noNeg_producto noNeg_X (by simpa only [pow_two] using noNeg_producto (escalado_noNeg a) (escalado_noNeg a))

theorem mayorante_por_nivel (G : GrafoAristas V) (a h : ℕ) (S : Finset V) (v : V) (d : ℕ) :
    G.mayoranteFaltas a h S v d=∑ j ∈ range h,
      (G.faltasNivel a (j+1) S v d : PowerSeries ℝ)*(pasoMarcado a)^(j+1)*catalanEscalado a := by
  induction h generalizing S v d with
  | zero => simp [mayoranteFaltas]
  | succ h ih =>
    let T := G.vecinos v ∩ S.erase v
    let f (j : ℕ) (w : V) := (G.faltasNivel a (j+1) (S.erase v) w (a-1) : PowerSeries ℝ)*(pasoMarcado a)^(j+1)*catalanEscalado a
    rw [mayoranteFaltas,sum_range_succ']
    simp_rw [ih]
    rw [sum_comm (s:=G.vecinos v ∩ S.erase v) (t:=range h),mul_add,mul_sum]
    rw [add_comm]
    congr 1
    · apply sum_congr rfl
      intro j _
      rw [faltasNivel,Nat.cast_sum,sum_mul,sum_mul,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · simp [faltasNivel,pow_one,mul_comm,mul_left_comm]

end GrafoAristas


end Erdos725.Articulo2
