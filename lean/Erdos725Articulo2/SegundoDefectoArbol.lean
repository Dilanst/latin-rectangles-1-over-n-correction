import Erdos725Articulo2.PrimerDefectoArbol

open Finset PowerSeries
namespace Erdos725.Articulo2.GrafoAristas

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def delta (G : GrafoAristas V) (a : ℕ) (S : Finset V) (v : V) (d : ℕ) : PowerSeries ℝ :=
  serieRegular a d-G.serieVueltas S v

theorem coeff_delta (G : GrafoAristas V) (a : ℕ) (S : Finset V) (v : V) (d r : ℕ) :
    coeff r (G.delta a S v d)=(vueltasRegulares a r d : ℝ)-G.vueltasRaiz r S v := by
  simp [delta,serieRegular,serieVueltas]

theorem delta_formula (G : GrafoAristas V) (a : ℕ) (S : Finset V) (v : V) (d : ℕ)
    (hd : (G.vecinos v ∩ S.erase v).card ≤ d) :
    G.delta a S v d=X*(serieRegular a d*G.serieVueltas S v)*
      (((d-(G.vecinos v ∩ S.erase v).card:ℕ):PowerSeries ℝ)*serieRegular a (a-1)+
        ∑ w ∈ G.vecinos v ∩ S.erase v, G.delta a (S.erase v) w (a-1)) := by
  let T := G.vecinos v ∩ S.erase v
  let R := serieRegular a d
  let A := G.serieVueltas S v
  let B := serieRegular a (a-1)
  let U := ∑ w ∈ T, G.serieVueltas (S.erase v) w
  have hR : R=1+X*(R*((d:PowerSeries ℝ)*B)) := serieRegular_excursion a d
  have hA : A=1+X*(A*U) := G.serieVueltas_excursion S v
  have hs : (∑ w ∈ T, G.delta a (S.erase v) w (a-1))=(T.card:PowerSeries ℝ)*B-U := by
    simp [delta,B,U,sum_sub_distrib]
  change R-A=X*(R*A)*(((d-T.card:ℕ):PowerSeries ℝ)*B+∑ w ∈ T, G.delta a (S.erase v) w (a-1))
  rw [hs,Nat.cast_sub hd]
  linear_combination A*hR-R*hA

private theorem dos_coef (A B : PowerSeries ℝ) (k : ℕ) (hb : ∀ t<k, coeff t B=0) :
    coeff (k+1) (A*B)=coeff 0 A*coeff (k+1) B + coeff 1 A*coeff k B := by
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have he (j : ℕ) (hj : j ∈ range (k+1+1)) : coeff j A*coeff (k+1-j) B=
      (if j=0 then coeff 0 A*coeff (k+1) B else 0) + (if j=1 then coeff 1 A*coeff k B else 0) := by
    by_cases h0 : j=0
    · simp [h0]
    by_cases h1 : j=1
    · simp [h1]
    have hj' := mem_range.mp hj
    simp [h0,h1,hb _ (by omega : k+1-j<k)]
  rw [sum_congr rfl he,sum_add_distrib]
  simp

private theorem coef_producto (G : GrafoAristas V) (a : ℕ) (S : Finset V) (v : V) (d : ℕ) :
    coeff 0 (serieRegular a d*G.serieVueltas S v)=1 ∧
    coeff 1 (serieRegular a d*G.serieVueltas S v)=(d:ℝ)+(G.vecinos v ∩ S.erase v).card := by
  constructor
  · simp [serieRegular,serieVueltas,vueltasRegulares,vueltasRaiz]
  · rw [dos_coef _ _ 0 (by omega)]
    simp [serieRegular,serieVueltas,vueltasRegulares,vueltasRaiz,add_comm]

private theorem coef_falta (G : GrafoAristas V) {a : ℕ} (hg : ∀ u, (G.vecinos u).card ≤ a)
    (h : ℕ) (S : Finset V) (v : V) (d : ℕ) (hd : (G.vecinos v ∩ S.erase v).card ≤ d)
    (hc : G.nivelesCompletos a h S v d) :
    coeff (h+1) (G.delta a S v d)=(G.faltasNivel a (h+1) S v d : ℝ) := by
  rw [coeff_delta]
  have he := G.primer_defecto hg h S v d hd hc
  exact sub_eq_of_eq_add (by exact_mod_cast he.symm.trans (Nat.add_comm _ _))

/-- Dos pasos después del primer defecto, cada arista ausente puede llevar a
lo sumo (2h+3)a elecciones adicionales; se suman también los defectos nuevos. -/
theorem segundo_defecto (G : GrafoAristas V) {a : ℕ} (hg : ∀ u, (G.vecinos u).card ≤ a)
    (h : ℕ) (S : Finset V) (v : V) (d : ℕ) (hda : d ≤ a) (hd : (G.vecinos v ∩ S.erase v).card ≤ d)
    (hc : G.nivelesCompletos a h S v d) :
    (vueltasRegulares a (h+2) d : ℝ)-G.vueltasRaiz (h+2) S v ≤
      ((2*h+3)*a:ℕ)*(G.faltasNivel a (h+1) S v d:ℝ)+(G.faltasNivel a (h+2) S v d:ℝ) := by
  rw [← coeff_delta]
  induction h generalizing S v d with
  | zero =>
    let T := G.vecinos v ∩ S.erase v
    let m := (d-T.card:ℕ)
    let B := serieRegular a (a-1)
    let U := ∑ w ∈ T, G.delta a (S.erase v) w (a-1)
    let A := serieRegular a d*G.serieVueltas S v
    have hh := G.delta_formula a S v d hd
    change G.delta a S v d=X*A*((m:PowerSeries ℝ)*B+U) at hh
    rw [hh,mul_assoc,coeff_succ_X_mul,dos_coef A _ 0 (by omega)]
    obtain ⟨h0,h1⟩ := G.coef_producto a S v d
    change coeff 0 A=1 at h0
    change coeff 1 A=(d:ℝ)+T.card at h1
    rw [h0,h1,one_mul]
    have hm : (m:PowerSeries ℝ)=C (m:ℝ) := by simp
    have hu0 : coeff 0 U=0 := by simp [U,coeff_delta,vueltasRaiz,vueltasRegulares]
    have hu1 : coeff 1 U=∑ w ∈ T, (G.faltasNivel a 1 (S.erase v) w (a-1) : ℝ) := by
      simp only [U,map_sum]; apply sum_congr rfl; intro w hw
      exact G.coef_falta hg 0 _ _ _ (grado_al_borrar G hg S v w hw) trivial
    simp only [map_add,hm,coeff_C_mul,hu0,hu1,B,serieRegular,coeff_mk]
    rw [show vueltasRegulares a 1 (a-1)=a-1 by simp [vueltasRegulares],show vueltasRegulares a 0 (a-1)=1 by rw [vueltasRegulares]]
    simp only [Nat.cast_one,mul_one,add_zero]
    change _ ≤ ((2*0+3)*a:ℕ)*(m:ℝ)+(∑ w ∈ T, G.faltasNivel a 1 (S.erase v) w (a-1) : ℕ)
    push_cast
    have h1 : (T.card:ℝ) ≤ a := by exact_mod_cast hd.trans hda
    have h2 : (d:ℝ) ≤ a := by exact_mod_cast hda
    have h3 : ((a-1:ℕ):ℝ) ≤ a := by exact_mod_cast Nat.sub_le a 1
    nlinarith only [mul_le_mul_of_nonneg_right (add_le_add (add_le_add h1 h2) h3) (Nat.cast_nonneg (α:=ℝ) m)]
  | succ h ih =>
    let T := G.vecinos v ∩ S.erase v
    let A := serieRegular a d*G.serieVueltas S v
    let U := ∑ w ∈ T, G.delta a (S.erase v) w (a-1)
    have ht : T.card=d := hc.1
    have he := G.delta_formula a S v d hd
    change G.delta a S v d=X*A*((((d-T.card:ℕ):PowerSeries ℝ)*serieRegular a (a-1))+U) at he
    rw [ht,Nat.sub_self,Nat.cast_zero,zero_mul,zero_add,mul_assoc] at he
    have hzero (k : ℕ) (hk : k<h+1) : coeff k U=0 := by
      simp only [U,map_sum]
      apply sum_eq_zero
      intro w hw
      rw [G.coeff_delta,G.vueltas_completas a k _ _ _ (G.nivelesCompletos_mono (by omega : k≤h) (hc.2 w hw)),sub_self]
    rw [he,coeff_succ_X_mul,dos_coef A U (h+1) hzero]
    obtain ⟨h0,h1⟩ := G.coef_producto a S v d
    change coeff 0 A=1 at h0
    change coeff 1 A=(d:ℝ)+T.card at h1
    rw [h0,h1,ht,one_mul]
    have hl : coeff (h+1) U=(G.faltasNivel a (h+2) S v d:ℝ) := by
      simp only [U,map_sum,faltasNivel,Nat.cast_sum]
      apply sum_congr rfl
      intro w hw
      exact G.coef_falta hg h _ _ _ (grado_al_borrar G hg S v w hw) (hc.2 w hw)
    rw [hl]
    have hu : coeff (h+2) U ≤ ((2*h+3)*a:ℕ)*(G.faltasNivel a (h+2) S v d:ℝ)+(G.faltasNivel a (h+3) S v d:ℝ) := by
      change coeff (h+2) (∑ w ∈ T, _) ≤ _
      rw [map_sum]
      change _ ≤ (((2*h+3)*a:ℕ):ℝ)*((∑ w ∈ T, G.faltasNivel a (h+1) (S.erase v) w (a-1) : ℕ):ℝ)+
        ((∑ w ∈ T, G.faltasNivel a (h+2) (S.erase v) w (a-1) : ℕ):ℝ)
      push_cast
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro w hw
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using ih (S.erase v) w (a-1) (Nat.sub_le _ _)
        (grado_al_borrar G hg S v w hw) (hc.2 w hw)
    have hda' : (d:ℝ) ≤ a := by exact_mod_cast hda
    push_cast at hu ⊢
    nlinarith only [hu,mul_le_mul_of_nonneg_right hda' (Nat.cast_nonneg (α:=ℝ) (G.faltasNivel a (h+2) S v d))]
    
end Erdos725.Articulo2.GrafoAristas
