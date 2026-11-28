import Erdos725Articulo2.InterferenciaLatinaE

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

variable {a n : ℕ}

private theorem en_orden_inverso {A B : Type*} [Fintype A] [Fintype B] (f : A×B→ℝ) :
    promedioFinE f=promedioFinE (fun y => promedioFinE (fun x => f (x,y))) := by
  rw [promedio_equivE (Equiv.prodComm A B),promedio_prodE]; rfl

/-- Variación de la probabilidad de ausencia de coincidencias al fijar una celda adicional.
Las otras filas siguen la ley independiente con sus propias prescripciones. -/
theorem paso_ley_latinaE (S : Fin a→Finset (Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) (r : Fin a) {u : Fin n}
    (hu : u∉S r) (hn : 4<n) (hc : ∀ i, (agregarMarcaE S r u i).card ≤ 4)
    (hcomp : compatiblesFilasE (agregarMarcaE S r u) ρ) :
    |leyLatinaMarcadaE S ρ-leyLatinaMarcadaE (agregarMarcaE S r u) ρ| ≤ (a:ℝ)*(4/((n-4:ℕ):ℝ)) := by
  classical
  let S' := agregarMarcaE S r u
  let T := FamiliaMarcadaE S' ρ
  let Z := OrigenLibreE (S r)
  haveI : Nonempty Z := ⟨⟨u,mem_compl.mpr hu⟩⟩
  let e := separarFamiliaE S ρ r hu
  let E (σ : Fin a→Equiv.Perm (Fin n)) : ℝ := if EsLatino σ then 1 else 0
  let f (p : T×Z) := E (fun j => ((e.symm p) j).val)
  let g (p : T×Z) := E (fun j => (p.1 j).val)
  let V (b : Fin a) (p : T×Z) := choquesIntercambioE (fun i => (p.1 i).val) r b u p.2.val
  let D := 1/((n-4:ℕ):ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hley (s : Fin a→Finset (Fin n)) : leyLatinaMarcadaE s ρ = promedioFinE (fun π : FamiliaMarcadaE s ρ => E (fun j => (π j).val)) := by
    unfold leyLatinaMarcadaE
    apply congrArg promedioFinE; funext π
    dsimp only [latinasMarcadasE,E]; split_ifs <;> rfl
  have hf : leyLatinaMarcadaE S ρ=promedioFinE f := (hley S).trans (promedio_equivE e _)
  have hg : promedioFinE g=leyLatinaMarcadaE S' ρ := by
    rw [promedio_prodE]
    simp only [g,promedio_constE]
    exact (hley S').symm
  have hp (p : T×Z) : |f p-g p| ≤ ∑ b, V b p := by
    obtain ⟨σ,z⟩ := p
    change |E (fun i => (((separarFamiliaE S ρ r hu).symm (σ,z)) i).val)-E (fun i => (σ i).val)| ≤ _
    rw [show (fun i => (((separarFamiliaE S ρ r hu).symm (σ,z)) i).val) = Function.update (fun j => (σ j).val) r ((Equiv.swap u z.val).trans (σ r).val) from funext (deshacer_familiaE S ρ r hu σ z)]
    exact diferencia_latina_por_choquesE (fun i => (σ i).val) r u z.val
  have hr : (S r).card ≤ 4 := by
    have hh := hc r; simp only [agregarMarcaE,Function.update_self,card_insert_of_notMem hu] at hh; omega
  have hden : 1/((n-(S r).card:ℕ):ℝ) ≤ D :=
    div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast (show 0<n-4 by omega)) (by exact_mod_cast (show n-4 ≤ n-(S r).card by omega))
  have hw (b : Fin a) : promedioFinE (V b) ≤ 4*D := by
    by_cases he : b=r
    · simp only [V,choquesIntercambioE,if_pos he,promedio_constE]; positivity
    have ht (x : Fin n) : promedioFinE (fun σ : T => if (σ r).val x=(σ b).val x then (1:ℝ) else 0) ≤ D :=
      probabilidad_choque_compatibleE S' ρ hcomp hc hn (Ne.symm he) x
    let A (p : T×Z) : ℝ := if (p.1 r).val u=(p.1 b).val u then 1 else 0
    let B (p : T×Z) : ℝ := if (p.1 r).val p.2.val=(p.1 b).val p.2.val then 1 else 0
    let P (p : T×Z) : ℝ := if (p.1 r).val p.2.val=(p.1 b).val u then 1 else 0
    let Q (p : T×Z) : ℝ := if (p.1 b).val p.2.val=(p.1 r).val u then 1 else 0
    have ha : promedioFinE A ≤ D := by
      rw [promedio_prodE]
      change promedioFinE (fun σ : T => promedioFinE (fun _ : Z => if (σ r).val u=(σ b).val u then (1:ℝ) else 0)) ≤ _
      simp only [promedio_constE]; exact ht u
    have hb : promedioFinE B ≤ D := by
      rw [en_orden_inverso]
      exact (promedio_monoE (fun z : Z => ht z.val)).trans_eq (promedio_constE _)
    have hvar (j k : Fin a) : promedioFinE (fun p : T×Z => if (p.1 j).val p.2.val=(p.1 k).val u then (1:ℝ) else 0) ≤ D := by
      rw [promedio_prodE]
      exact (promedio_monoE (fun σ : T => (promedio_origen_imagenE (S r) (σ j).val ((σ k).val u)).trans hden)).trans_eq (promedio_constE _)
    have hh : V b = fun p => A p+B p+P p+Q p := by funext p; simp only [V,choquesIntercambioE,if_neg he]; rfl
    rw [hh]
    simp only [promedio_sumaE]
    linarith only [ha,hb,hvar r b,hvar b r]
  have hh := (promedio_absE (fun p => f p-g p)).trans (promedio_monoE hp)
  rw [promedio_restaE,promedio_sumatorioE] at hh
  change |leyLatinaMarcadaE S ρ-leyLatinaMarcadaE S' ρ| ≤ _
  rw [hf,←hg]
  exact hh.trans ((sum_le_sum (s:=univ) (fun i _ => hw i)).trans_eq (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp only [D]; ring))

end Erdos725.Articulo2
