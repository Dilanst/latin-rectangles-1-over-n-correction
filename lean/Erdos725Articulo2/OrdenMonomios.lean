import Erdos725Articulo2.SumasMenor

open Finset

namespace Erdos725.Articulo2

/-- Un factor con denominador K^p antes y después de suprimir líneas, y su
variación en los índices retenidos con una potencia adicional de K. -/
structure CotaRetenida {ι κ : Type*} (f : κ ↪ ι) (X : ι → ℝ) (Y : κ → ℝ)
    (K B : ℝ) (p : ℕ) : Prop where
  padre : ∀ i, |X i| ≤ B/K^p
  hijo : ∀ j, |Y j| ≤ B/K^p
  retenida : ∀ j, |X (f j)-Y j| ≤ B/K^(p+1)

namespace CotaRetenida

theorem producto {ι κ : Type*} {f : κ ↪ ι} {X U : ι → ℝ} {Y V : κ → ℝ}
    {K B C : ℝ} {p q : ℕ} (h : CotaRetenida f X Y K B p)
    (g : CotaRetenida f U V K C q) (hK : 0 < K) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    CotaRetenida f (fun i => X i*U i) (fun j => Y j*V j) K (2*B*C) (p+q) := by
  have aux {x y : ℝ} (hx : |x|≤B/K^p) (hy : |y|≤C/K^q) :
      |x*y| ≤ 2*B*C/K^(p+q) := by
    rw [abs_mul]
    apply (mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans
    rw [div_mul_div_comm,← pow_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg hB hC]
  refine ⟨fun i => aux (h.padre i) (g.padre i),fun j => aux (h.hijo j) (g.hijo j),?_⟩
  intro j
  rw [show X (f j)*U (f j)-Y j*V j =
    (X (f j)-Y j)*U (f j)+Y j*(U (f j)-V j) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul (h.retenida j) (g.padre _) (abs_nonneg _) (by positivity))
    (mul_le_mul (h.hijo j) (g.retenida j) (abs_nonneg _) (by positivity))).trans_eq
  rw [div_mul_div_comm,div_mul_div_comm,← pow_add,← pow_add,
    show p+1+q=p+q+1 by omega,show p+(q+1)=p+q+1 by omega]
  ring

theorem cambia_indices {ι κ τ μ : Type*} {f : κ ↪ ι} {g : μ ↪ τ}
    {X : ι → ℝ} {Y : κ → ℝ} {K B : ℝ} {p : ℕ} (h : CotaRetenida f X Y K B p)
    (a : τ → ι) (b : μ → κ) (hc : ∀ j, a (g j) = f (b j)) :
    CotaRetenida g (fun i => X (a i)) (fun j => Y (b j)) K B p :=
  ⟨fun i => h.padre _,fun j => h.hijo _,fun j => by simpa [hc] using h.retenida (b j)⟩

theorem suma {ι κ : Type*} {f : κ ↪ ι} {X U : ι → ℝ} {Y V : κ → ℝ}
    {K B C : ℝ} {p : ℕ} (h : CotaRetenida f X Y K B p) (g : CotaRetenida f U V K C p) :
    CotaRetenida f (fun i => X i+U i) (fun j => Y j+V j) K (B+C) p := by
  have add {x y A E z : ℝ} (hx : |x|≤A/z) (hy : |y|≤E/z) : |x+y| ≤ (A+E)/z :=
    (abs_add_le _ _).trans ((add_le_add hx hy).trans_eq (add_div ..).symm)
  refine ⟨fun i => add (h.padre i) (g.padre i),fun j => add (h.hijo j) (g.hijo j),?_⟩
  intro j
  rw [show X (f j)+U (f j)-(Y j+V j)=(X (f j)-Y j)+(U (f j)-V j) by ring]
  exact add (h.retenida j) (g.retenida j)

theorem negativo {ι κ : Type*} {f : κ ↪ ι} {X : ι → ℝ} {Y : κ → ℝ}
    {K B : ℝ} {p : ℕ} (h : CotaRetenida f X Y K B p) :
    CotaRetenida f (fun i => -X i) (fun j => -Y j) K B p := by
  refine ⟨fun i => by simpa only [abs_neg] using h.padre i,
    fun j => by simpa only [abs_neg] using h.hijo j,?_⟩
  intro j
  simpa only [neg_sub_neg,abs_sub_comm (Y j) (X (f j))] using h.retenida j

/-- Sumar una etiqueta libre consume una potencia de K. Este paso incorpora
tanto el cambio de las líneas retenidas como las líneas suprimidas. -/
theorem contraer {ι κ τ μ : Type} [Fintype ι] [Fintype κ] (f : κ ↪ ι) (g : μ ↪ τ)
    (X : τ × ι → ℝ) (Y : μ × κ → ℝ) {K B : ℝ} {p : ℕ}
    (hK : 0 < K) (hB : 0 ≤ B) (hp : (Fintype.card ι:ℝ) ≤ 2*K)
    (hq : (Fintype.card κ:ℝ) ≤ 2*K) (hd : (Fintype.card ι:ℝ)-(Fintype.card κ:ℝ) ≤ 4)
    (h : CotaRetenida (g.prodMap f) X Y K B (p+1)) :
    CotaRetenida g (fun i => ∑ a, X (i,a)) (fun j => ∑ b, Y (j,b)) K (6*B) p := by
  have aux {α : Type} [Fintype α] (u : α → ℝ) (hu : ∀ i, |u i|≤B/K^(p+1))
      (hn : (Fintype.card α:ℝ) ≤ 2*K) : |∑ i, u i| ≤ 6*B/K^p := by
    have ha := (abs_sum_le_sum_abs u univ).trans (sum_le_sum (fun i _ => hu i))
    simp only [sum_const,card_univ,nsmul_eq_mul] at ha
    apply (ha.trans (mul_le_mul_of_nonneg_right hn (by positivity))).trans
    rw [pow_succ]
    field_simp
    linarith
  refine ⟨fun i => aux _ (fun a => h.padre (i,a)) hp,fun j => aux _ (fun b => h.hijo (j,b)) hq,?_⟩
  intro j
  have hm := suma_por_inyeccion f (fun a => X (g j,a)) (fun b => Y (j,b))
    (fun b => h.retenida (j,b)) (fun a => h.padre (g j,a))
  apply (hm.trans (add_le_add (mul_le_mul_of_nonneg_right hq (by positivity))
    (mul_le_mul_of_nonneg_right hd (by positivity)))).trans_eq
  rw [pow_succ K (p+1)]
  field_simp
  ring

theorem escalar {ι κ : Type*} {f : κ ↪ ι} {X : ι → ℝ} {Y : κ → ℝ}
    {K B : ℝ} {p : ℕ} (h : CotaRetenida f X Y K B p) (a : ℝ) :
    CotaRetenida f (fun i => a*X i) (fun j => a*Y j) K (|a| * B) p := by
  have aux {x z : ℝ} (hx : |x| ≤ B/z) : |a*x| ≤ |a| * B/z := by
    rw [abs_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  refine ⟨fun i => aux (h.padre i),fun j => aux (h.hijo j),?_⟩
  intro j
  rw [← mul_sub]
  exact aux (h.retenida j)

theorem prefactor {ι κ : Type*} {f : κ ↪ ι} {X : ι → ℝ} {Y : κ → ℝ}
    {K k B : ℝ} {p : ℕ} (h : CotaRetenida f X Y K B (p+1))
    (hK : 0 < K) (hk : 0 ≤ k) (hc : k ≤ K) (hd : K-k ≤ 2) (hB : 0 ≤ B) :
    CotaRetenida f (fun i => K*X i) (fun j => k*Y j) K (3*B) p := by
  have aux {x u : ℝ} (hx : |x| ≤ B/K^(p+1)) (hu : 0 ≤ u) (hub : u ≤ K) :
      |u*x| ≤ 3*B/K^p := by
    rw [abs_mul,abs_of_nonneg hu]
    apply (mul_le_mul hub hx (abs_nonneg _) hK.le).trans
    rw [pow_succ]
    field_simp
    linarith
  refine ⟨fun i => aux (h.padre i) hK.le le_rfl,fun j => aux (h.hijo j) hk hc,?_⟩
  intro j
  rw [show K*X (f j)-k*Y j=K*(X (f j)-Y j)+(K-k)*Y j by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hK,abs_of_nonneg (sub_nonneg.mpr hc)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (h.retenida j) hK.le)
    (mul_le_mul hd (h.hijo j) (abs_nonneg _) (by norm_num))).trans_eq
  rw [pow_succ K (p+1)]
  field_simp
  ring

theorem sumar {ι κ : Type} [Fintype ι] [Fintype κ] (f : κ ↪ ι)
    (X : ι → ℝ) (Y : κ → ℝ) {K B : ℝ} {p : ℕ} (hK : 0 < K) (hB : 0 ≤ B)
    (hp : (Fintype.card ι:ℝ) ≤ 2*K) (hq : (Fintype.card κ:ℝ) ≤ 2*K)
    (hd : (Fintype.card ι:ℝ)-(Fintype.card κ:ℝ) ≤ 4) (h : CotaRetenida f X Y K B (p+1)) :
    CotaRetenida (Function.Embedding.refl Unit) (fun _ => ∑ a, X a) (fun _ => ∑ b, Y b) K (6*B) p := by
  let g := Function.Embedding.refl Unit
  apply contraer f g (fun i => X i.2) (fun j => Y j.2) hK hB hp hq hd
  exact h.cambia_indices Prod.snd Prod.snd (fun _ => rfl)

end CotaRetenida
end Erdos725.Articulo2
