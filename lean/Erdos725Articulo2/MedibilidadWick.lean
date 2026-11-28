import Erdos725Articulo2.ExcesoDosFisico

open Matrix Finset MeasureTheory Erdos725.Articulo1 Erdos725.Articulo1.Diagramas

namespace Erdos725.Articulo2

private theorem medible_lista {ι : Type*} (l : List ι) (f : ι → ℝ → ℝ) (hf : ∀i, Measurable (f i)) :
    Measurable (fun s => (l.map (fun i => f i s)).sum) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih => exact (hf a).add ih

theorem wick_medible {ι : Type*} (V : ℝ→ι→ι→ℝ) (hV : ∀i j, Measurable (fun s => V s i j))
    (p : ℕ) (l : List ι) : Measurable (fun s => wick (V s) p l) := by
  induction p generalizing l with
  | zero => cases l <;> exact measurable_const
  | succ p ih =>
    cases l with
    | nil => exact measurable_const
    | cons a l => exact medible_lista (eligeOcurrencia l) _ (fun x => (hV a x.1).mul (ih x.2))

theorem clase_wick_medible {ι : Type*} [Fintype ι] [DecidableEq ι] (V : ℝ→ι→ι→ℝ)
    (hv : ∀i j, Measurable (fun s => V s i j)) (j : ℕ) :
    Measurable (fun s => claseWickFisica (V s) j) := by
  apply Finset.measurable_sum
  intro c _
  apply Finset.measurable_sum
  intro t _
  exact measurable_const.mul (wick_medible V hv _ _)

private theorem matriz_inv_medible {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ℝ→Matrix ι ι ℝ)
    (hg : ∀i j, Measurable (fun s => G s i j)) (i j : ι) :
    Measurable (fun s => (G s)⁻¹ i j) := by
  have hd : Measurable (fun s => (G s).det) := by
    simp only [det_apply']
    fun_prop
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  apply hd.inv.mul
  simp only [adjugate_apply,det_apply']
  apply Finset.measurable_sum
  intro q _
  apply measurable_const.mul
  apply Finset.measurable_prod
  intro a _
  by_cases hqa : q a=j <;> simp [Matrix.updateRow_apply,hqa]
  first | exact measurable_const | apply hg

theorem covarianza_fisica_medible {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n ⊕ Fin n) :
    Measurable (fun s : ℝ => covFisica D s i j) := by
  let T := Propagador.simetrico D
  have hi := matriz_inv_medible (fun s : ℝ => 1+s • T) (fun i j => by
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; fun_prop)
  dsimp only [covFisica]
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.measurable_sum
  intro k _
  exact (measurable_id.mul measurable_const).mul (hi k j)

theorem base_wick_medible {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun s => baseExceso (covFisica D s)) := by
  have hv := covarianza_fisica_medible D
  unfold baseExceso
  apply Measurable.add
  · exact Finset.measurable_sum _ (fun i _ => measurable_const.mul ((hv i i).pow_const 2))
  · apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    exact (measurable_const.mul ((hv i j).pow_const 3)).add
      (((measurable_const.mul (hv i i)).mul (hv i j)).mul (hv j j))

theorem segundo_wick_medible {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (segundoWickFisico D) := by
  have hv := covarianza_fisica_medible D
  have he := clase_wick_medible (fun s => covFisica D s) hv 2
  unfold segundoWickFisico
  dsimp only
  exact (he.sub (Finset.measurable_sum _ (fun i _ =>
    measurable_const.mul ((hv i i).pow_const 3)))).sub (((base_wick_medible D).pow_const 2).div_const 2)

theorem prefactor_medible {n : ℕ} (σ : Fin n→ℝ) :
    Measurable (fun s : ℝ => (prefactorVentana σ s).re) := by
  unfold prefactorVentana raizEspectral
  fun_prop

end Erdos725.Articulo2
