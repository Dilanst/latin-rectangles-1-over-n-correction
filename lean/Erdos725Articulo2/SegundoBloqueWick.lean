import Erdos725Articulo2.PerturbacionRestasWick

open Finset Erdos725.Articulo1 Erdos725.Articulo1.Diagramas Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

/-- Corrección de segundo orden del logaritmo para un propagador dado. -/
noncomputable def segundoBloqueWick {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ι→ι→ℝ) : ℝ :=
  claseWickFisica V 2-cubicaDiagonal V-(baseExceso V)^2/2

theorem perturbacion_segundo_bloque {a : ℝ} (ha : 1≤a) :
    ∃ K : ℝ, 0≤K ∧ ∀ {m n : ℕ} (_hn : 0<n) {ι : Type*} [Fintype ι] [DecidableEq ι],
    Fintype.card ι=2*n → ∀ (V W : Rect m n→ι→ι→ℝ) {δ : ℝ}, 0≤δ →
    (∀ R i j, |V R i j|≤a/n) → (∀ R i j, |W R i j|≤a/n) →
    (∀ i j, mediaRect (fun R => |V R i j-W R i j|)≤(a/n)*δ) →
    mediaRect (fun R => |segundoBloqueWick (V R)-segundoBloqueWick (W R)|)≤K*δ/(n:ℝ)^2 := by
  let J := 96*a^2*(2*a)^2
  let B := (3*a^2/2+10*a^3/3)*(3*a^2+10*a^3)
  have ha0 : 0≤a := by linarith
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨48*J^2+5*a^3+B,by positivity,?_⟩
  intro m n hn ι _ _ hc V W δ hδ hV hW hD
  have hcl := perturbacion_clase_dos hn hc V W ha hδ hV hW hD
  obtain ⟨hdi,hba⟩ := perturbacion_restas_wick hn hc V W ha0 hV hW hD
  have hp (R : Rect m n) : |segundoBloqueWick (V R)-segundoBloqueWick (W R)|≤
      |claseWickFisica (V R) 2-claseWickFisica (W R) 2|+|cubicaDiagonal (V R)-cubicaDiagonal (W R)|+
      |(baseExceso (V R))^2/2-(baseExceso (W R))^2/2| := by
    rw [show segundoBloqueWick (V R)-segundoBloqueWick (W R)=
      (claseWickFisica (V R) 2-claseWickFisica (W R) 2)-(cubicaDiagonal (V R)-cubicaDiagonal (W R))-
      ((baseExceso (V R))^2/2-(baseExceso (W R))^2/2) by dsimp [segundoBloqueWick]; ring]
    exact (abs_sub ..).trans (add_le_add (abs_sub ..) le_rfl)
  apply (mediaRect_monoF2 hp).trans
  rw [mediaRect_sumaF2,mediaRect_sumaF2]
  apply (add_le_add (add_le_add hcl hdi) hba).trans_eq
  dsimp only [B,J]; ring

end Erdos725.Articulo2
