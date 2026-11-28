import Erdos725Articulo1.Codegrados

open Finset Filter MeasureTheory
open Erdos725.Articulo1
open scoped BigOperators

namespace Erdos725.Articulo2

/-- Cada columna lleva el conjunto de sus símbolos. -/
abbrev Soporte (n : ℕ) := Fin n → Finset (Fin n)

def soportesRegulares (a n : ℕ) : Finset (Soporte n) :=
  univ.filter fun G =>
    (∀ i, (G i).card = a) ∧
    (∀ s : Fin n, (univ.filter fun i => s ∈ G i).card = a)

def numeroSoportes (a n : ℕ) : ℕ := (soportesRegulares a n).card

/-- A(G) y F_b(G), con filas ordenadas [cuadrado.tex, 3–6]. -/
def realizaSoporte {n : ℕ} (a : ℕ) (G : Soporte n) : ℕ :=
  ((Lat a n).filter fun σ => ∀ i, Simbolos σ i = G i).card

def evitaSoporte {n : ℕ} (b : ℕ) (G : Soporte n) : ℕ :=
  ((Lat b n).filter fun σ => ∀ r i, σ r i ∉ G i).card

/-- El primer bloque fija la ley uniforme de los soportes [intro_b.tex, 2–7]. -/
noncomputable def Q (a b n : ℕ) : ℝ :=
  (L (a+b) n : ℝ) * numeroSoportes a n /
    ((L a n : ℝ) * (∑ G ∈ soportesRegulares a n, evitaSoporte b G : ℕ))

/-- Identidades finitas para el corte general y el corte de un cuadrado [cuadrado.tex, 7–17]. -/
def IdentidadesCorte : Prop :=
  (∀ a b n : ℕ, a+b ≤ n →
    L (a+b) n = ∑ G ∈ soportesRegulares a n, realizaSoporte a G * evitaSoporte b G) ∧
  (∀ a n : ℕ, a ≤ n → L a n = ∑ G ∈ soportesRegulares a n, realizaSoporte a G) ∧
  (∀ j n : ℕ, j ≤ n →
    Q (n-j) j n = (L n n : ℝ) * numeroSoportes j n / ((L (n-j) n : ℝ) * L j n))

def mitad (n : ℕ) : ℕ := n / 2

noncomputable def qCentral (n : ℕ) : ℝ := Q (n - mitad n) (mitad n) n

def C2 : Prop := Tendsto qCentral atTop (nhds 1)

def Sq : Prop :=
  Tendsto (fun n : ℕ => (L n n : ℝ) / (Real.exp (1/12) * Rprima (n-1) n))
    atTop (nhds 1) ∧
  Tendsto (fun n : ℕ => (L n n : ℝ) /
    (((n.factorial : ℝ) ^ (3*n) / ((n^2).factorial : ℝ)) *
      Real.exp (-(n : ℝ)/2 + 5/6))) atTop (nhds 1)

noncomputable def residuoCuadrado (n : ℕ) : ℝ :=
  Real.log (L n n : ℝ) - Real.log (Rprima (n-1) n) - 1/12

def TerminoFino : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * (residuoCuadrado n + 1 / (6*(n : ℝ))))
    atTop (nhds 0)

noncomputable def densidadCM (n j : ℕ) : ℝ :=
  let p := (j : ℝ) / n
  p * (1-p) / 2

/-- Factor que precede a la exponencial en la fórmula de Canfield y McKay. -/
noncomputable def factorCM (n j : ℕ) : ℝ :=
  (n.choose j : ℝ) ^ (2*n) / ((n^2).choose (j*n) : ℝ) * (1 - 1/(n : ℝ)) ^ (n-1)

/-- Δ definido por la igualdad exacta [cuadrado.tex, 26–34]. -/
noncomputable def deltaCM (n j : ℕ) : ℝ :=
  densidadCM n j * (n : ℝ)^2 *
    (Real.log ((numeroSoportes j n : ℝ) / factorCM n j) - 1/2)

/-- Especialización de Canfield–McKay, Teorema 1(b), en el corte central. -/
def HipCMCentral : Prop :=
  Tendsto (fun n : ℕ => deltaCM n (mitad n) / (densidadCM n (mitad n) * (n : ℝ)^2))
    atTop (nhds 0)

def CorteCentralFino : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * (qCentral n - 1)) atTop (nhds 0)

def DeltaCentralAcotada : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, |deltaCM n (mitad n)| ≤ K

/-- Proposición condicional [cuadrado.tex, 75–83]. -/
def ProposicionFina : Prop := CorteCentralFino → DeltaCentralAcotada → TerminoFino

/-! Entradas para el caso de dos filas y una. -/

def desarreglos (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ => ∀ i, σ i ≠ i

def filasAdmisibles {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun π : Equiv.Perm (Fin n) => ∀ i, π i ≠ i ∧ π i ≠ σ i).card

/-- Promedio con peso w elevado al número de ciclos del desarreglo. -/
noncomputable def mediaDesarreglos (n : ℕ) (w : ℝ) (f : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (∑ σ ∈ desarreglos n, w ^ σ.cycleType.card * f σ) /
    (∑ σ ∈ desarreglos n, w ^ σ.cycleType.card)

noncomputable def mediaCiclos (n l : ℕ) (w : ℝ) : ℝ :=
  mediaDesarreglos n w (fun σ => (σ.cycleType.count l : ℝ))

noncomputable def mediaFilas (n : ℕ) (w : ℝ) : ℝ :=
  mediaDesarreglos n w (fun σ => (filasAdmisibles σ : ℝ))

/-- Raíz mayor de Λ + 1/Λ = t−2, usada para t ≥ 4 [apoyo.tex, 16–18]. -/
noncomputable def raizCiclo (t : ℝ) : ℝ :=
  (t-2 + Real.sqrt ((t-2)^2-4)) / 2

noncomputable def pesoCiclos (m : ℕ) : ℝ :=
  ∫ t in Set.Ici (4 : ℝ), Real.exp (-t) * raizCiclo t ^ m

noncomputable def yCiclos (n k : ℕ) : ℝ := pesoCiclos (n-2*k) / pesoCiclos n

/-- Dos estimaciones del lema del peso [apoyo.tex, 34–40]. -/
def HipPesos21 : Prop :=
  ∃ n₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ n₀,
    |(n : ℝ)^4 * yCiclos n 2 -
      (1 + 6/(n : ℝ) + 21/(n : ℝ)^2 + 42/(n : ℝ)^3)| ≤ K/(n : ℝ)^4 ∧
    |(n : ℝ)^6 * yCiclos n 3 - (1 + 15/(n : ℝ))| ≤ K/(n : ℝ)^2

/-- Expansión tras tomar los dos promedios [apoyo.tex, 88–91]. -/
def HipMedias21 : Prop :=
  ∃ n₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ n₀, ∀ w : ℝ, w = 1 ∨ w = 1/2 →
    |mediaFilas n w / pesoCiclos n -
      (1 + yCiclos n 2 * mediaCiclos n 2 w + yCiclos n 3 * mediaCiclos n 3 w)| ≤ K/(n : ℝ)^8

/-- Las precisiones de los promedios de c₂ y c₃ que entran en D [apoyo.tex, 71–79]. -/
def HipCiclos21 : Prop :=
  ∃ n₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ n₀,
    |mediaCiclos n 2 1 - 1/2| ≤ K/(n : ℝ)^4 ∧
    |mediaCiclos n 3 1 - 1/3| ≤ K/(n : ℝ)^2 ∧
    |mediaCiclos n 2 (1/2) - (1 + 1/(n : ℝ) + 3/(4*(n : ℝ)^2))/4| ≤ K/(n : ℝ)^4 ∧
    |mediaCiclos n 3 (1/2) - (1 + 3/(2*(n : ℝ)))/6| ≤ K/(n : ℝ)^2

/-! Entradas para una fila añadida a un número fijo de filas. -/

/-- Cada par de columnas y cada par de símbolos comunes determina un ciclo. -/
def ciclosCuatro {n : ℕ} (G : Soporte n) : ℕ :=
  ∑ i : Fin n, ∑ j ∈ univ.filter (fun j => i < j), ((G i ∩ G j).card).choose 2

noncomputable def mediaUniforme {n : ℕ} (a : ℕ) (f : Soporte n → ℝ) : ℝ :=
  (∑ G ∈ soportesRegulares a n, f G) / numeroSoportes a n

noncomputable def mediaLatina {n : ℕ} (a : ℕ) (f : Soporte n → ℝ) : ℝ :=
  (∑ G ∈ soportesRegulares a n, (realizaSoporte a G : ℝ) * f G) / L a n

/-- Número de paseos de longitud l hasta la raíz desde una distancia h en el árbol a-regular. -/
def paseosArbol (a : ℕ) : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | l+1, 0 => a * paseosArbol a l 1
  | l+1, h+1 => paseosArbol a l h + (a-1) * paseosArbol a l (h+2)

noncomputable def psiArbol (a : ℕ) (t : ℝ) : ℝ :=
  Real.log t - ∑' q : ℕ, (paseosArbol a (2*(q+1)) 0 : ℝ) /
    (((q : ℝ)+1) * t^(q+1))

noncomputable def pesoUnaFila (a n : ℕ) : ℝ :=
  ∫ t in Set.Ici ((n : ℝ)/8), Real.exp (-t + (n : ℝ) * psiArbol a t)

noncomputable def yUnaFila (a n : ℕ) : ℝ :=
  (∫ t in Set.Ici ((n : ℝ)/8), t⁻¹^4 * Real.exp (-t + (n : ℝ) * psiArbol a t)) /
    pesoUnaFila a n

noncomputable def errorUnaFila (a n : ℕ) : ℝ :=
  (n : ℝ)/4 * Real.exp (8*(a : ℝ)) * (Real.exp 1 / 8)^n

/-- Uniformidad en G según el lema de expansión [apoyo_b.tex, 41–49]. -/
def HipExpansionUnaFila : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 128*a ≤ n →
    0 < pesoUnaFila a n ∧ |(n : ℝ)^4 * yUnaFila a n - 1| ≤ K/(n : ℝ) ∧
    ∀ G ∈ soportesRegulares a n,
      let R := (evitaSoporte 1 G : ℝ) / pesoUnaFila a n - 1 - (ciclosCuatro G : ℝ) * yUnaFila a n;
      -errorUnaFila a n ≤ R ∧ R ≤ K * ((ciclosCuatro G : ℝ)+1) / (n : ℝ)^5 + errorUnaFila a n

/-- Promedios bajo las dos leyes [apoyo_b.tex, 76–81]. -/
def HipMomentosCuatro : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ n₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ n₀,
    |mediaLatina (n := n) a (fun G => (ciclosCuatro G : ℝ)) -
      (((a : ℝ)-1)^4 + ((a : ℝ)-1))/4| ≤ K/(n : ℝ) ∧
    |mediaUniforme (n := n) a (fun G => (ciclosCuatro G : ℝ)) - ((a : ℝ)-1)^4/4| ≤ K/(n : ℝ)

end Erdos725.Articulo2
