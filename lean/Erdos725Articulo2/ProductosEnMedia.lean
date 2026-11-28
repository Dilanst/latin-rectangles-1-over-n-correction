import Erdos725Articulo2.PerturbacionClaseDos

open Finset Erdos725.Articulo1 Erdos725.Articulo1.Diagramas Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

private theorem cota_producto_lista {ι : Type*} (V : ι→ℝ) {M : ℝ} (hM : 0≤M)
    (hV : ∀ i, |V i|≤M) (l : List ι) : |(l.map V).prod|≤M^l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ',abs_mul]
    exact mul_le_mul (hV x) ih (abs_nonneg _) hM

theorem perturbacion_producto_lista {m n : ℕ} {ι : Type*} (V W : Rect m n→ι→ℝ)
    {M δ : ℝ} (hM : 0≤M) (hV : ∀ R i, |V R i|≤M) (hW : ∀ R i, |W R i|≤M)
    (hD : ∀ i, mediaRect (fun R => |V R i-W R i|)≤M*δ) (l : List ι) :
    mediaRect (fun R => |(l.map (V R)).prod-(l.map (W R)).prod|)≤l.length*M^l.length*δ := by
  induction l with
  | nil => simp [mediaRect]
  | cons x l ih =>
    have hpoint (R : Rect m n) :
        |V R x*(l.map (V R)).prod-W R x*(l.map (W R)).prod|≤
        M^l.length*|V R x-W R x|+M*|(l.map (V R)).prod-(l.map (W R)).prod| := by
      rw [show V R x*(l.map (V R)).prod-W R x*(l.map (W R)).prod=
        (l.map (V R)).prod*(V R x-W R x)+W R x*((l.map (V R)).prod-(l.map (W R)).prod) by ring]
      apply (abs_add_le ..).trans
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (cota_producto_lista _ hM (hV R) l) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hW ..) (abs_nonneg _))
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    apply (mediaRect_monoF2 hpoint).trans
    rw [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_escalarF2]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hD _) (pow_nonneg hM _))
      (mul_le_mul_of_nonneg_left ih hM)).trans_eq (by push_cast; ring)

theorem media_diferencia_escalar {m n : ℕ} (a : ℝ) (f g : Rect m n→ℝ) :
    mediaRect (fun R => |a*f R-a*g R|)=|a| * mediaRect (fun R => |f R-g R|) := by
  simp only [←mul_sub,abs_mul,mediaRect_escalarF2]

theorem media_diferencia_suma {m n : ℕ} (f f' g g' : Rect m n→ℝ) :
    mediaRect (fun R => |(f R+f' R)-(g R+g' R)|)≤
      mediaRect (fun R => |f R-g R|)+mediaRect (fun R => |f' R-g' R|) := by
  rw [←mediaRect_sumaF2]
  apply mediaRect_monoF2
  intro R
  rw [show (f R+f' R)-(g R+g' R)=(f R-g R)+(f' R-g' R) by ring]
  exact abs_add_le .. 

end Erdos725.Articulo2
