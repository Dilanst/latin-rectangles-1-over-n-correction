import Erdos725Articulo2.Lineal
import Erdos725Articulo2.Cuadrado

open Erdos725.Articulo1 Filter

namespace Erdos725.Articulo2

/-- A′ comprende las dos desigualdades [intro.tex:35–43]. -/
def TeoremaAp : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ n0 : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ n k : ℕ, n0 ≤ n → 1 ≤ k → (k : ℝ) ≤ c * n →
    |Real.log ((L k n : ℝ) / Atilde k n) - sumaPsi n k| ≤ C * k / (n : ℝ)^2 ∧
    |Real.log ((L k n : ℝ) / Atilde k n) - phi ((k : ℝ) / n)| ≤ C * k / (n : ℝ)^2

/-- B conserva el factor exponencial y su resto dentro del exponente [intro.tex:44–55]. -/
def TeoremaB : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ n0 : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ n k : ℕ, n0 ≤ n → 1 ≤ k → (k : ℝ) ≤ c * n →
    |Real.log ((L k n : ℝ) / Atilde k n) - sumaFilaDos n k| ≤ C * k / (n : ℝ)^((5 : ℝ)/2) ∧
      ∃ e : ℝ, |e| ≤ C * k / (n : ℝ)^((5 : ℝ)/2) ∧
        (L k n : ℝ) = Rprima k n * Real.exp ((k : ℝ) / (12 * ((n : ℝ) - 1)) + e)

/-- S′ conserva la estimación uniforme y la especialización a k fijo [intro.tex:60–67]. -/
def TeoremaSp : Prop :=
  (∃ n0 : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, n0 ≤ n → 1 ≤ k → 4*k ≤ n →
    |Real.log ((L k n : ℝ) / Atilde k n) + (k : ℝ) * ((k : ℝ)-1) / (12*(n : ℝ)^2)|
      ≤ C * (k : ℝ)^3 / (n : ℝ)^3) ∧
  ∀ k : ℕ, 2 ≤ k → ∃ n0 : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n0 ≤ n →
    |Real.log ((L k n : ℝ) / Atilde k n) + (k : ℝ) * ((k : ℝ)-1) / (12*(n : ℝ)^2)|
      ≤ C / (n : ℝ)^3

/-- [intro.tex, 87–94] -/
def TeoremaC : Prop := C2 ↔ Sq

/-- [intro_b.tex, 9–14] -/
def TeoremaD : Prop :=
  ∃ n₀ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ n₀,
    |(n : ℝ)^4 * (Q 2 1 n - 1) -
      (1/4 + 5/(4*(n : ℝ)) + 179/(48*(n : ℝ)^2) + 51/(8*(n : ℝ)^3))| ≤ K/(n : ℝ)^4

/-- [intro_b.tex, 15–20] -/
def TeoremaE : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ nₐ : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n ≥ nₐ,
    |(n : ℝ)^4 * (Q a 1 n - 1) - ((a : ℝ)-1)/4| ≤ K/(n : ℝ)

/-- [intro.tex, 96–99] -/
def ConjeturaC2 : Prop := C2 ∧ TerminoFino

/-- [intro_b.tex, 32–34] -/
def ConjeturaAB : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    Tendsto (fun n : ℕ => (n : ℝ)^4 * (Q a b n - 1)) atTop (nhds ((b : ℝ)*((a : ℝ)-1)/4))

def ObjetivoC : Prop := Erdos725.Articulo1.CorolarioHM_a → HipCMCentral → TeoremaC

def ObjetivoD : Prop := HipPesos21 → HipMedias21 → HipCiclos21 → TeoremaD

def ObjetivoE : Prop := HipExpansionUnaFila → HipMomentosCuatro → TeoremaE

end Erdos725.Articulo2
