import Erdos725Articulo2.ArbolRegularPotencias

open Finset
namespace Erdos725.Articulo2.GrafoAristas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Todos los niveles, hasta profundidad h, disponen de su número completo de hijos. -/
def nivelesCompletos (G : GrafoAristas V) (a : ℕ) : ℕ → Finset V → V → ℕ → Prop
  | 0, _, _, _ => True
  | r+1, S, v, d => (G.vecinos v ∩ S.erase v).card=d ∧
    ∀ w ∈ G.vecinos v ∩ S.erase v, G.nivelesCompletos a r (S.erase v) w (a-1)

theorem nivelesCompletos_rebaja (G : GrafoAristas V) (a h : ℕ) {S : Finset V} {v : V} {d : ℕ}
    (hc : G.nivelesCompletos a (h+1) S v d) : G.nivelesCompletos a h S v d := by
  induction h generalizing S v d with
  | zero => trivial
  | succ h ih =>
    exact ⟨hc.1,fun w hw => ih (hc.2 w hw)⟩

theorem nivelesCompletos_mono (G : GrafoAristas V) {a k r : ℕ} (hk : k≤r) {S : Finset V} {v : V} {d : ℕ}
    (hc : G.nivelesCompletos a r S v d) : G.nivelesCompletos a k S v d := by
  induction hk with
  | refl => exact hc
  | step _ ih => exact ih (G.nivelesCompletos_rebaja _ _ hc)

theorem vueltas_completas (G : GrafoAristas V) (a r : ℕ) (S : Finset V) (v : V) (d : ℕ)
    (hc : G.nivelesCompletos a r S v d) :
    G.vueltasRaiz r S v=vueltasRegulares a r d := by
  induction r using Nat.strong_induction_on generalizing S v d with
  | h r ih =>
    cases r with
    | zero => simp [vueltasRaiz,vueltasRegulares]
    | succ r =>
      rw [vueltasRaiz,vueltasRegulares]
      apply sum_congr rfl
      intro j _
      rw [ih j j.isLt S v d (G.nivelesCompletos_mono j.isLt.le hc)]
      congr 1
      rw [sum_congr rfl (fun w hw => ih (r-j.val) (by omega) _ _ _ (G.nivelesCompletos_mono (Nat.sub_le _ _) (hc.2 w hw)))]
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id,hc.1]

/-- Número de hijos ausentes a profundidad exacta h; los antecesores pertenecen
todos al árbol de caminos simples. -/
def faltasNivel (G : GrafoAristas V) (a : ℕ) : ℕ → Finset V → V → ℕ → ℕ
  | 0, _, _, _ => 0
  | 1, S, v, d => d-(G.vecinos v ∩ S.erase v).card
  | h+2, S, v, _ => ∑ w ∈ G.vecinos v ∩ S.erase v, G.faltasNivel a (h+1) (S.erase v) w (a-1)

/-- La corrección al alcanzar por primera vez un nivel incompleto es
exactamente el número de hijos que faltan en dicho nivel. -/
theorem primer_defecto (G : GrafoAristas V) {a : ℕ} (hg : ∀ u, (G.vecinos u).card ≤ a)
    (h : ℕ) (S : Finset V) (v : V) (d : ℕ) (hd : (G.vecinos v ∩ S.erase v).card ≤ d)
    (hc : G.nivelesCompletos a h S v d) :
    G.vueltasRaiz (h+1) S v + G.faltasNivel a (h+1) S v d=vueltasRegulares a (h+1) d := by
  induction h generalizing S v d with
  | zero => simpa [vueltasRaiz,vueltasRegulares,faltasNivel] using Nat.add_sub_of_le hd
  | succ h ih =>
    let T := G.vecinos v ∩ S.erase v
    let D := G.faltasNivel a (h+2) S v d
    let f (j : Fin (h+2)) := G.vueltasRaiz j.val S v *
      ∑ w ∈ T, G.vueltasRaiz (h+1-j.val) (S.erase v) w
    let g (j : Fin (h+2)) := vueltasRegulares a j.val d*((d)*vueltasRegulares a (h+1-j.val) (a-1))
    have hcard : T.card=d := hc.1
    have hmatch (j : Fin (h+2)) : f j + (if j=0 then D else 0) = g j := by
      by_cases hj : j=0
      · subst j
        change G.vueltasRaiz 0 S v * (∑ w ∈ T, G.vueltasRaiz (h+1-0) (S.erase v) w) +
          (if (0:Fin (h+2))=0 then D else 0) = vueltasRegulares a 0 d*(d*vueltasRegulares a (h+1-0) (a-1))
        rw [show G.vueltasRaiz 0 S v=1 by rw [vueltasRaiz],show vueltasRegulares a 0 d=1 by rw [vueltasRegulares]]
        simp only [one_mul,Nat.sub_zero,if_true]
        unfold D
        rw [faltasNivel]
        change (∑ w ∈ T, _) + (∑ w ∈ T, _) = _
        rw [← sum_add_distrib]
        have hsum (w : V) (hw : w ∈ T) := ih (S.erase v) w (a-1) (grado_al_borrar G hg S v w hw) (hc.2 w hw)
        rw [sum_congr rfl hsum]
        simp [hcard]
      · have hj0 : j.val≠0 := fun hh => hj (Fin.ext hh)
        have hjr : j.val≤h+1 := by omega
        have he := G.vueltas_completas a j.val S v d (G.nivelesCompletos_mono hjr hc)
        have hew (w : V) (hw : w ∈ T) := G.vueltas_completas a (h+1-j.val) (S.erase v) w (a-1)
          (G.nivelesCompletos_mono (by omega : h+1-j.val≤h) (hc.2 w hw))
        simp only [f,g,if_neg hj,add_zero,he,sum_congr rfl hew,sum_const,nsmul_eq_mul,Nat.cast_id,hcard]
    have hs := sum_congr (s₁:=univ) rfl (fun j _ => hmatch j)
    rw [sum_add_distrib] at hs
    simpa only [sum_ite_eq',mem_univ,if_true,f,g,vueltasRaiz,vueltasRegulares] using hs

end Erdos725.Articulo2.GrafoAristas
