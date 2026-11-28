import Erdos725Articulo2.ExcesoDosFisico
import Erdos725Articulo2.EmparejamientosTresLazos
import Erdos725Articulo1.ExcesoConcreto
import Erdos725Articulo1.WickSimetrico

open Finset Matrix Erdos725.Articulo1.Diagramas
open private uniforme peso_uniforme patas_uniforme elegidos_uno elegidos_dos dos_veces from Erdos725Articulo1.ExcesoConcreto

namespace Erdos725.Articulo2

def tipoSeis : Composition 4 := ⟨[4],by simp,rfl⟩
def tipoCincoTres : Composition 4 := ⟨[3,1],by simp,rfl⟩
def tipoTresCinco : Composition 4 := ⟨[1,3],by simp,rfl⟩
def tipoCuatroCuatro : Composition 4 := ⟨[2,2],by simp,rfl⟩
def tipoCuatroTresTres : Composition 4 := ⟨[2,1,1],by simp,rfl⟩
def tipoTresCuatroTres : Composition 4 := ⟨[1,2,1],by simp,rfl⟩
def tipoTresTresCuatro : Composition 4 := ⟨[1,1,2],by simp,rfl⟩
def tipoCubicos : Composition 4 := ⟨[1,1,1,1],by simp,rfl⟩

noncomputable def contribucionTipoDos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι→ι→ℝ) (c : Composition 4) : ℝ :=
  ∑ s∈(univ : Finset ι).powersetCard c.length,
    pesoGrados (gradosTipo (j:=2) c s)*wick V (c.length+2) (patasGrados (gradosTipo (j:=2) c s))

private theorem ocho_composiciones : (univ : Finset (Composition 4))=
    {tipoSeis,tipoCincoTres,tipoTresCinco,tipoCuatroCuatro,tipoCuatroTresTres,
      tipoTresCuatroTres,tipoTresTresCuatro,tipoCubicos} := by
  symm; apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ,composition_card]
  decide

/-- Las cinco familias de valencias (ocho composiciones ordenadas) agotan
la clase física de exceso dos, para cualquier número de líneas. -/
theorem clase_dos_por_valencias {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ι→ι→ℝ) :
    let f := contribucionTipoDos V
    claseWickFisica V 2=f tipoSeis+(f tipoCincoTres+f tipoTresCinco)+f tipoCuatroCuatro+
      (f tipoCuatroTresTres+f tipoTresCuatroTres+f tipoTresTresCuatro)+f tipoCubicos := by
  change (∑ c : Composition 4, contribucionTipoDos V c)=_
  rw [ocho_composiciones]
  simp (disch := decide) only [sum_insert,sum_singleton]
  ring

/-- Cambiar el orden de las patas preserva el momento físico de una matriz simétrica. -/
theorem wick_permuta_patas {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) (hs : Vᵀ=V)
    {p : ℕ} {l t : List ι} (hl : l.length=2*p) (h : l.Perm t) : wick V p l=wick V p t := by
  obtain ⟨L,h1,hL⟩ := existe_funcional_wick V hs
  rw [←isserlis_par V L h1 hL p l hl,←isserlis_par V L h1 hL p t (h.length_eq.symm.trans hl)]
  exact congrArg L (h.map (MvPolynomial.X (R:=ℝ))).prod_eq

private theorem grados_uniformes_tipo {ι : Type*} [DecidableEq ι] (c : Composition 4)
    (k : ℕ) (hk : ∀ i, c.blocksFun i+2=k) (s : Finset ι) (hs : s.card=c.length) :
    gradosTipo (j:=2) c s=uniforme s k := by
  funext i
  by_cases hi : i∈s <;> simp [gradosTipo,hs,hi,uniforme,hk]

/-- Identificación exacta del sumando de seis patas en la clase física de A1. -/
theorem contribucion_seis {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ι→ι→ℝ) :
    contribucionTipoDos V tipoSeis=-(5/3)*∑ i, V i i^3 := by
  have one (a : ι) : pesoGrados (gradosTipo (j:=2) tipoSeis {a})*
      wick V (tipoSeis.length+2) (patasGrados (gradosTipo (j:=2) tipoSeis {a}))=-(5/3)*V a a^3 := by
    rw [grados_uniformes_tipo tipoSeis 6 (by intro i; fin_cases i; rfl) _ (by simp [tipoSeis,Composition.length]),
      peso_uniforme,patas_uniforme,elegidos_uno]
    change ((phi 6:ℝ)^({a}:Finset ι).card)*wick V 3 [a,a,a,a,a,a]=_
    rw [wick_seis,coeficientes_cinco_seis.2]
    norm_num; ring
  unfold contribucionTipoDos
  rw [show tipoSeis.length=1 from rfl,powersetCard_one,sum_map]
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => one i)

end Erdos725.Articulo2
