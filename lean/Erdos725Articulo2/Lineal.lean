import Erdos725Articulo1.SucesoBueno
import Erdos725Articulo1.CoefResidual
import Erdos725Articulo1.WardInsercion
import Erdos725Articulo1.DeltaExacta
import Erdos725Articulo1.Fibras

open Finset Matrix
open Erdos725.Articulo1

namespace Erdos725.Articulo2

/-- Segundo coeficiente de fila [intro.tex:30–34]. -/
noncomputable def psiUno (x : ℝ) : ℝ := (gg x ^ 3 - 3 * gg x) / 12

/-- Las dos sumas con los extremos izquierdos [intro.tex:39–54]. -/
noncomputable def sumaPsi (n k : ℕ) : ℝ := ∑ m ∈ range k, psi ((m : ℝ) / n) / n

noncomputable def sumaFilaDos (n k : ℕ) : ℝ :=
  ∑ m ∈ range k, (psi ((m : ℝ) / n) / n + psiUno ((m : ℝ) / n) / (n : ℝ) ^ 2)

/-- Mayor norma de una fila o columna de D − U, expresada con supremos finitos [sublineal.tex:8–12]. -/
noncomputable def radioLineas {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  max (⨆ i, ∑ j, |D i j - U n i j|) (⨆ j, ∑ i, |D i j - U n i j|)

/-- Estimación cerca de U [sublineal_b.tex:1–7]. -/
def HipLestrellaCero : Prop :=
  ∀ M0 : ℝ, 1 ≤ M0 → ∃ K0 : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, K0 ≤ K →
    ∀ D : Matrix (Fin K) (Fin K) ℝ, D ∈ doublyStochastic ℝ (Fin K) →
    (∀ i j, D i j ≤ M0 / K) → 1 / (K : ℝ) ≤ radioLineas D → radioLineas D ≤ 1/4 →
    |calE D - fe D / K| ≤ C * radioLineas D / (K : ℝ)^2

/-- Estimación estática en media absoluta restringida [estatica_d.tex:1–8]. -/
def HipEstaticaSegundo : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ n0 : ℕ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ n m : ℕ, n0 ≤ n → 1 ≤ m → (m : ℝ) ≤ c*n →
    mediaLat m n (fun R =>
      let D := Normalizada R
      let g := gg ((m : ℝ)/n)
      let eps := CoefResidual.Eps (D - U n)
      if EsBueno c R then |calE D - f0 ((m : ℝ)/n)/n -
        (g^2/4 - g^3/2)/(n : ℝ)^2 + eps/(2*n : ℝ)| else 0) ≤ C/(n : ℝ)^((5 : ℝ)/2)

/-- Coeficiente estático medio [estatica.tex:3–7; estatica_d.tex:73–79]. -/
noncomputable def eDos (x : ℝ) : ℝ := -3 * (gg x)^2 / 4 - (gg x)^3 / 2

def HipMediaEDos : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ n0 : ℕ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ n m : ℕ, n0 ≤ n → 1 ≤ m → (m : ℝ) ≤ c*n →
    |mediaLat m n (fun R => if EsBueno c R then calE (Normalizada R) else 0) -
      f0 ((m : ℝ)/n)/n - eDos ((m : ℝ)/n)/(n : ℝ)^2| ≤ C/(n : ℝ)^((5 : ℝ)/2)

/-- R0 para una máscara regular. Los dos puntos menores existen junto a las cotas [base_c.tex:21–29]. -/
def HipR0 : Prop :=
  ∀ M0 γ : ℝ, 1 ≤ M0 → 0 < γ → γ ≤ 1 → ∃ n0 : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t d : ℕ, n0 ≤ t + 2 → ∀ (M : Fin (t+2) → Fin (t+2) → Prop) [DecidableRel M],
    MascaraRegularClase M d M0 γ →
    ∀ i j, M i j → ∀ u v, M (i.succAbove u) (j.succAbove v) →
    let N : ℝ := (t : ℝ)+2
    let W := matriz M
    let p := (1/(d : ℝ)) • W
    let e := (i,j)
    let f := (i.succAbove u,j.succAbove v)
    let U1 := matriz (MenorCasilla M i j)
    let U2 := matriz (MenorCasilla (MenorCasilla M i j) u v)
    |U2.permanent / W.permanent -
      (1-greenCasillas p e f+correccionWard p e+correccionWard p f)/(d : ℝ)^2| ≤ C/N^4 ∧
    ∃ p1 p2, PuntoTorre U1 p1 ∧ PuntoTorre U2 p2 ∧
      |errorTorre U1 p1 - errorTorre W p| + |errorTorre U2 p2 - errorTorre W p| ≤ C/N^2

end Erdos725.Articulo2
