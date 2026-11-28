import Erdos725Articulo2.EscalaUniforme
import Erdos725Articulo2.E2Estatica
import Erdos725Articulo1.FilaLineal

open Erdos725.Articulo1

namespace Erdos725.Articulo2

noncomputable def wDos (x : ℝ) := -(gg x)/4+3*(gg x)^2/4+7*(gg x)^3/12

noncomputable def promedioBueno {m n : ℕ} (c : ℝ) (f : (Fin m → Equiv.Perm (Fin n)) → ℝ) : ℝ :=
  mediaLat m n (fun R => if EsBueno c R then f R else 0)

/-- fila.tex, prop:EW, en la ley del prefijo etiquetado. -/
def MediaEspectralSegunda : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
    N ≤ n → 1 ≤ m → (m : ℝ) ≤ c*n →
    |promedioBueno (m:=m) (n:=n) c Wfila - (gg ((m:ℝ)/n))^2/(2*n)
      - wDos ((m:ℝ)/n)/(n:ℝ)^2| ≤ C/(n:ℝ)^((5:ℝ)/2)

/-- fila.tex, prop:reduccion, incluido el complemento del suceso bueno. -/
def ReduccionExponencialSegunda : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
    N ≤ n → 1 ≤ m → (m : ℝ) ≤ c*n →
    |Real.log (mediaLat m n (fun R => Real.exp (Yfila R))) -
      promedioBueno (m:=m) (n:=n) c Wfila -
      promedioBueno (m:=m) (n:=n) c (fun R => calE (Normalizada R))| ≤ C/(n:ℝ)^((5:ℝ)/2)

theorem suma_coeficientes_segundos (x : ℝ) : wDos x + eDos x = psiUno x := by
  unfold wDos eDos psiUno; ring

theorem B_de_dos_medias (hE : HipMediaEDos) (hW : MediaEspectralSegunda)
    (hR : ReduccionExponencialSegunda) : TeoremaB := by
  apply B_de_cota_fila
  intro c hc0 hc
  obtain ⟨NE,E,hE0,he⟩ := hE c hc0 hc
  obtain ⟨NW,W,hW0,hw⟩ := hW c hc0 hc
  obtain ⟨NR,T,hT0,ht⟩ := hR c hc0 hc
  refine ⟨max NE (max NW NR),T+W+E,by positivity,?_⟩
  intro n m hn hn2 hmc
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp := Real.rpow_pos_of_pos hn0 ((5:ℝ)/2)
  by_cases hm0 : m=0
  · subst m
    have hf : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    simp [media_exp_Yfila (show 0<n by omega),L_uno,L_cero,factorD,f0,psi,psiUno,gg,hf]
    positivity
  have hm : 1 ≤ m := by omega
  let x := (m:ℝ)/n
  let A := promedioBueno (m:=m) (n:=n) c Wfila
  let P := promedioBueno (m:=m) (n:=n) c (fun R => calE (Normalizada R))
  let l := Real.log (mediaLat m n (fun R => Real.exp (Yfila R)))
  have ha : |A-(gg x)^2/(2*n)-wDos x/(n:ℝ)^2| ≤ W/(n:ℝ)^((5:ℝ)/2) := hw n m (by omega) hm hmc
  have hb : |P-f0 x/n-eDos x/(n:ℝ)^2| ≤ E/(n:ℝ)^((5:ℝ)/2) := he n m (by omega) hm hmc
  have hr : |l-A-P| ≤ T/(n:ℝ)^((5:ℝ)/2) := ht n m (by omega) hm hmc
  change |l-(psi x/n+psiUno x/(n:ℝ)^2)| ≤ _
  rw [← suma_coeficientes_segundos,show psi x=f0 x+(gg x)^2/2 from rfl]
  rw [show l-((f0 x+(gg x)^2/2)/n+(wDos x+eDos x)/(n:ℝ)^2) =
      (l-A-P)+(A-(gg x)^2/(2*n)-wDos x/(n:ℝ)^2)+(P-f0 x/n-eDos x/(n:ℝ)^2) by ring]
  apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
  exact (add_le_add (add_le_add hr ha) hb).trans_eq (by ring)

end Erdos725.Articulo2
