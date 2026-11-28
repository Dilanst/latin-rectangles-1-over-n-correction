import Erdos725Articulo2.ComposicionesExcesoDos

open Finset Matrix Erdos725.Articulo1.Diagramas
open private elegidos elegidos_dos dos_veces from Erdos725Articulo1.ExcesoConcreto
open private enumTipo from Erdos725Articulo1.GradosSoporte

namespace Erdos725.Articulo2

private theorem patas_en_soporte {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι→ℕ) (S : Finset ι)
    (h : ∀ x∉S, d x=0) : patasGrados d=(elegidos S).flatMap (fun i => List.replicate (d i) i) := by
  let l := (univ : Finset ι).toList
  change l.flatMap _=(l.filter (fun i => i∈S)).flatMap _
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a∈S
    · simpa [ha] using ih
    · simpa [ha,h a ha] using ih

private noncomputable def hazCincoTres {ι : Type*} (V : ι→ι→ℝ) (a b : ι) :=
  45*V a a^2*V a b*V b b+60*V a a*V a b^3

private theorem termino_mixto {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) (hs : Vᵀ=V)
    (d : ι→ℕ) (a b : ι) (hab : a≠b) (ha : d a=5) (hb : d b=3)
    (hrest : ∀ i∉({a,b}:Finset ι), d i=0) :
    pesoGrados d*wick V 4 (patasGrados d)=(1/15)*hazCincoTres V a b := by
  have hsub : (∏ i∈({a,b}:Finset ι), phi (d i))=∏ i, phi (d i) :=
    prod_subset (subset_univ _) (fun i _ hi => (hrest i hi) ▸ primeros_phi.1)
  have hp : pesoGrados d=1/15 := by
    unfold pesoGrados
    rw [←hsub]
    norm_num [hab,ha,hb,coeficientes_cinco_seis.1,primeros_phi.2.2.2.1]
  have hwick : wick V 4 (patasGrados d)=hazCincoTres V a b := by
    rw [patas_en_soporte d {a,b} hrest]
    rcases elegidos_dos a b hab with h|h
    · rw [h]; simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ha,hb]
      exact wick_cinco_tres V a b
    · rw [h]; simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ha,hb]
      apply (wick_permuta_patas V hs (by simp) (List.perm_append_comm ..)).trans
      exact wick_cinco_tres V a b
  rw [hp,hwick]

private theorem valencias_mixtas {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (hab : a≠b) :
    let d := gradosTipo (j:=2) tipoCincoTres {a,b}
    let e := gradosTipo (j:=2) tipoTresCinco {a,b}
    (d a=5 ∧ d b=3 ∧ e a=3 ∧ e b=5) ∨ (d a=3 ∧ d b=5 ∧ e a=5 ∧ e b=3) := by
  let S : Finset ι := {a,b}
  have hcard : S.card=2 := by simp [S,hab]
  have ha : a∈S := by simp [S]
  have hb : b∈S := by simp [S]
  let e := enumTipo S hcard
  let i := e ⟨a,ha⟩
  let j := e ⟨b,hb⟩
  have hn : i≠j := by
    intro h
    exact hab (congrArg Subtype.val (e.injective h))
  dsimp only
  change (gradosTipo (j:=2) tipoCincoTres S a=5 ∧ gradosTipo (j:=2) tipoCincoTres S b=3 ∧
    gradosTipo (j:=2) tipoTresCinco S a=3 ∧ gradosTipo (j:=2) tipoTresCinco S b=5) ∨ _
  have h2 : S.card=tipoCincoTres.length := hcard
  have h3 : S.card=tipoTresCinco.length := hcard
  change _ ∨ (gradosTipo (j:=2) tipoCincoTres S a=3 ∧ gradosTipo (j:=2) tipoCincoTres S b=5 ∧
    gradosTipo (j:=2) tipoTresCinco S a=5 ∧ gradosTipo (j:=2) tipoTresCinco S b=3)
  simp only [gradosTipo,dif_pos ha,dif_pos hb,dif_pos h2,dif_pos h3]
  change (tipoCincoTres.blocksFun i+2=5 ∧ tipoCincoTres.blocksFun j+2=3 ∧
    tipoTresCinco.blocksFun i+2=3 ∧ tipoTresCinco.blocksFun j+2=5) ∨ _
  change _ ∨ (tipoCincoTres.blocksFun i+2=3 ∧ tipoCincoTres.blocksFun j+2=5 ∧
    tipoTresCinco.blocksFun i+2=5 ∧ tipoTresCinco.blocksFun j+2=3)
  revert hn
  generalize i=i'
  generalize j=j'
  fin_cases i' <;> fin_cases j' <;> decide

/-- Las dos composiciones (5,3) y (3,5) dan una sola suma ordenada con
pesos 45 y 60 y extremos distintos. -/
theorem contribucion_cinco_tres {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) (hs : Vᵀ=V) :
    contribucionTipoDos V tipoCincoTres+contribucionTipoDos V tipoTresCinco=
      (1/15)*∑ a, ∑ b∈univ.erase a, (45*V a a^2*V a b*V b b+60*V a a*V a b^3) := by
  let term (c : Composition 4) (S : Finset ι) := pesoGrados (gradosTipo (j:=2) c S)*
    wick V 4 (patasGrados (gradosTipo (j:=2) c S))
  let w (S : Finset ι) := term tipoCincoTres S+term tipoTresCinco S
  have hh (a b : ι) (hab : a≠b) : w {a,b}=(1/15)*hazCincoTres V a b+(1/15)*hazCincoTres V b a := by
    have h0 (c : Composition 4) (i : ι) (hi : i∉({a,b}:Finset ι)) : gradosTipo (j:=2) c {a,b} i=0 := by
      simp [gradosTipo,hi]
    have hm (c : Composition 4) (ha : gradosTipo (j:=2) c {a,b} a=5) (hb : gradosTipo (j:=2) c {a,b} b=3) :
        term c {a,b}=(1/15)*hazCincoTres V a b := termino_mixto V hs _ _ _ hab ha hb (h0 c)
    have hm' (c : Composition 4) (hb : gradosTipo (j:=2) c {a,b} b=5) (ha : gradosTipo (j:=2) c {a,b} a=3) :
        term c {a,b}=(1/15)*hazCincoTres V b a :=
      termino_mixto V hs _ _ _ hab.symm hb ha (by simpa only [Finset.pair_comm b a] using h0 c)
    dsimp only [w]
    rcases valencias_mixtas a b hab with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩
    · rw [hm _ h1 h2,hm' _ h4 h3]
    · rw [hm' _ h2 h1,hm _ h3 h4,add_comm]
  have hsum := dos_veces w
  have hcom (f : ι→ι→ℝ) : (∑ a, ∑ b∈univ.erase a, f b a)=∑ a, ∑ b∈univ.erase a, f a b := by
    have he (i : ι) : univ.erase i=univ.filter (fun j => j≠i) := by ext; simp
    simp only [he,sum_filter]
    rw [sum_comm]; simp only [ne_comm]
  have hleft : (∑ a, ∑ b∈univ.erase a, w {a,b})=2*((1/15)*∑ a, ∑ b∈univ.erase a, hazCincoTres V a b) := by
    have hinner (a) : (∑ b∈univ.erase a, w {a,b})=
        ∑ b∈univ.erase a, ((1/15)*hazCincoTres V a b+(1/15)*hazCincoTres V b a) :=
      sum_congr rfl (fun b hb => hh _ _ (mem_erase.mp hb).1.symm)
    simp only [hinner,sum_add_distrib,←mul_sum]
    rw [hcom (hazCincoTres V)]
    ring
  change (∑ S∈univ.powersetCard 2, term tipoCincoTres S)+(∑ S∈univ.powersetCard 2, term tipoTresCinco S)=_
  rw [←sum_add_distrib]
  change (∑ S∈univ.powersetCard 2,w S)=(1/15)*∑ a, ∑ b∈univ.erase a, hazCincoTres V a b
  rw [hleft,nsmul_eq_mul] at hsum
  linarith

end Erdos725.Articulo2
