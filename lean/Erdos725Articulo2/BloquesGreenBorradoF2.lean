import Erdos725Articulo2.TrazaAlBorrarF2
import Erdos725Articulo2.ContraccionWardF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem frob_izq_le_F2 (b : Matrix (Fin n) (Fin n) ℝ) (hr : ‖b‖<1) :
    (∑ i, ∑ j, (CoefResidual.Izq b i j)^2) ≤ (CoefResidual.Gamma b)^2*CoefResidual.Eps b := by
  let B := CoefResidual.B b
  let G := CoefResidual.G b
  let A := CoefResidual.Izq b
  have hu : IsUnit (1-B).det := isUnit_iff_ne_zero.mpr (det_uno_menos_gram_pos b hr).ne'
  have h1 := Matrix.mul_nonsing_inv (1-B) hu
  have h2 := Matrix.nonsing_inv_mul (1-B) hu
  change (1-B)*G=1 at h1
  change G*(1-B)=1 at h2
  rw [sub_mul,one_mul] at h1
  rw [mul_sub,mul_one] at h2
  have hcomm : G*B=B*G := add_left_cancel ((sub_eq_iff_eq_add.mp h2).symm.trans (sub_eq_iff_eq_add.mp h1))
  have hgt : Gᵀ=G := by simp [G,CoefResidual.G,CoefResidual.B,Matrix.transpose_nonsing_inv]
  have hAt : Aᵀ=A := by
    change (b*G*bᵀ)ᵀ=b*G*bᵀ
    simp [hgt,Matrix.mul_assoc]
  have hf : (∑ i, ∑ j, (A i j)^2)=(Aᵀ*A).trace := by rw [sum_comm]; simp [Matrix.trace,Matrix.mul_apply,sq]
  change (∑ i, ∑ j, (A i j)^2)≤_
  rw [hf,hAt]
  have hid : A*A = b*(G*(B*G)*bᵀ) := by
    dsimp only [A,CoefResidual.Izq,G,B,CoefResidual.B]
    simp only [Matrix.mul_assoc]
  rw [hid,Matrix.trace_mul_comm,Matrix.mul_assoc]
  change (G*(B*G)*B).trace ≤ _
  rw [Matrix.trace_mul_comm _ B,← Matrix.mul_assoc G B, hcomm]
  have hform : B*(B*G*G)=B^2*G^2 := by simp [sq,Matrix.mul_assoc]
  rw [hform]
  exact (cotas_traza_resolvente b hr 2 2).2

theorem epsilon_borradaF2 {c : ℝ} (hc0 : 0<c) (hc : c<1) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : (m:ℝ)+1 ≤ c*n) (r : Fin (m+1)) :
    mediaRect (fun R : Rect (m+1) n => CoefResidual.Eps (Centrada (borrar r R))) ≤
      ((1/(1-c))^2+10*(1/(1-c))^4)/(n:ℝ) := by
  let M := 1/(1-c)
  have hM : 0≤M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  have hn0 : (0:ℝ)<n := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hc0.le hh,Nat.cast_nonneg (α:=ℝ) m]
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hs : m+1<n := by exact_mod_cast hmn.trans_lt hcn
  have hs' : m<n := by omega
  let d := (n:ℝ)-m
  let g := Razon m n
  have hd : 0<d := sub_pos.mpr (by exact_mod_cast hs')
  have hden : (n:ℝ) ≤ M*d := by
    dsimp [M,d]; rw [one_div,← div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hc)]; linarith
  have hg0 : 0≤g := div_nonneg (Nat.cast_nonneg _) hd.le
  have hg : g≤M := (div_le_iff₀ hd).mpr ((by exact_mod_cast hs'.le : (m:ℝ)≤n).trans hden)
  have hi : 1/d ≤ M/n := (div_le_div_iff₀ hd hn0).mpr (by linarith)
  let F (R : Rect (m+1) n) := Energia (borrar r R)
  have hF : mediaRect F ≤ 10*(n:ℝ)^3 := (le_abs_self _).trans (energia_borradaF2 hm hs r)
  have htr (R : Rect (m+1) n) : CoefResidual.Eps (Centrada (borrar r R)) = g^2/n+(1/d)^4*F R := by
    have hlat : EsLatino (borrar r R) := ((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1
    rw [CoefResidual.Eps,CoefResidual.B,traza_gram_cuadrado hlat hs']
    change _+ F R/d^4 = _; simp only [div_eq_mul_inv,inv_pow,one_mul]; ring
  simp_rw [htr]
  rw [mediaRect_sumaF2,mediaRect_constF2 hs.le,mediaRect_escalarF2]
  have hF0 : 0 ≤ mediaRect F := by unfold mediaRect F Energia; positivity
  calc
    _ ≤ M^2/n+(M/n)^4*(10*(n:ℝ)^3) := by gcongr
    _ = (M^2+10*M^4)/(n:ℝ) := by field_simp

end Erdos725.Articulo2
