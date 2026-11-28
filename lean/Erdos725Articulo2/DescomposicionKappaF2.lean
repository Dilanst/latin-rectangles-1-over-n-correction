import Erdos725Articulo2.SumaGreenKappaF2
import Erdos725Articulo2.GreenRegularF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

/-- Suma exacta de la entrada de Green sobre los dos conjuntos disjuntos de símbolos libres. -/
theorem descompone_green_kappaF2 (R : Rect (m+1) n) (r : Fin (m+1)) {i j : Fin n} (hij : i≠j)
    {M₀ γ : ℝ} (hγ : 0<γ) (hd : 3 ≤ n-m)
    (hcl : MascaraRegularClase (Residual (borrar r R)) (n-m) M₀ γ) :
    let S := borrar r R
    let b := Centrada S
    let F := libres S i j
    let H := libres S j i
    let w := ancho R r i j
    sumaGreenFilaF2 S i j = (escalaGreenF2 (n-m))⁻¹ *
      (w^2*(1/(n:ℝ)+CoefResidual.Izq b i j)+
        (∑ s ∈ F, ∑ t ∈ H, CoefResidual.Der b s t) -
        w*(∑ t ∈ H, CoefResidual.Q b i t) - w*(∑ s ∈ F, CoefResidual.Q b j s)) := by
  intro S b F H w
  have hm : m<n := by omega
  let p := (1/((n:ℝ)-m)) • matriz (Residual S)
  have hf (s : Fin n) (hs : s∈F) (t : Fin n) (ht : t∈H) :
      greenCasillas p (i,s) (j,t) = (escalaGreenF2 (n-m))⁻¹ *
        (1/(n:ℝ)+CoefResidual.Izq b i j+CoefResidual.Der b s t-
          CoefResidual.Q b i t-CoefResidual.Q b j s) := by
    have ht' : t ∈ Simbolos S i := (mem_sdiff.mp ht).1
    have hs' : s ∈ Simbolos S j := (mem_sdiff.mp hs).1
    have hst : s≠t := fun he => (mem_sdiff.mp ht).2 (he ▸ hs')
    have hbt : b i t = -1/(n:ℝ) := by dsimp only [b]; rw [centrada_entrada hm,if_pos ht']
    have hbs : b j s = -1/(n:ℝ) := by dsimp only [b]; rw [centrada_entrada hm,if_pos hs']
    have h := green_dos_celdas_F2 (by omega) hd (Residual S) hγ hcl i s j t
    rw [Nat.cast_sub hm.le] at h
    change greenCasillas p (i,s) (j,t)=_ at h
    change _=_ * (coincidencias (i,s) (j,t)-1/(n:ℝ)+CoefResidual.Izq b i j+
      CoefResidual.Der b s t-(b i t+CoefResidual.Q b i t)-(b j s+CoefResidual.Q b j s)) at h
    rw [h,hbt,hbs]
    simp only [coincidencias,hij,hst,if_false,zero_add,zero_sub]
    ring
  have hF : (F.card:ℝ)=w := ancho_card R r i j
  have hH : (H.card:ℝ)=w := (ancho_card R r j i).trans (ancho_sim R r j i)
  change (∑ s ∈ F, ∑ t ∈ H, greenCasillas p (i,s) (j,t)) = _
  rw [sum_congr rfl (fun s hs => sum_congr rfl fun t ht => hf s hs t ht)]
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,hF,hH]
  ring

/-- Cauchy sobre los subconjuntos dependientes del rectángulo, sin usar independencia. -/
theorem verdes_cauchyF2 (Y : Matrix (Fin n) (Fin n) ℝ) (F H : Finset (Fin n)) (i : Fin n) :
    (∑ s ∈ F, ∑ t ∈ H,Y s t)^2 ≤ (n:ℝ)^2*(∑ s,∑ t,(Y s t)^2) ∧
    (∑ t ∈ H,Y i t)^2 ≤ (n:ℝ)*(∑ s,∑ t,(Y s t)^2) := by
  have hz (a : Fin n) : (∑ t ∈ H,Y a t)^2 ≤ (n:ℝ)*(∑ t,(Y a t)^2) :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul
      (by exact_mod_cast ((card_le_univ H).trans_eq (Fintype.card_fin n)))
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) (by positivity) (Nat.cast_nonneg _))
  constructor
  · have h1 := (sum_le_sum (s:=F) fun a _ => hz a).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
    rw [← mul_sum] at h1
    calc
      _ ≤ (F.card:ℝ)*∑ s ∈ F,(∑ t ∈ H,Y s t)^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (n:ℝ)*((n:ℝ)*∑ s,∑ t,(Y s t)^2) := mul_le_mul
        (by exact_mod_cast ((card_le_univ F).trans_eq (Fintype.card_fin n))) h1 (by positivity) (Nat.cast_nonneg _)
      _ = _ := by ring
  · exact (hz i).trans (mul_le_mul_of_nonneg_left (single_le_sum (f:=fun s => ∑ t,(Y s t)^2)
      (fun _ _ => by positivity) (mem_univ i)) (Nat.cast_nonneg _))

end Erdos725.Articulo2
