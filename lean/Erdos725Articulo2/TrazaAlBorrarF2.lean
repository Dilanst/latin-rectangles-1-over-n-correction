import Erdos725Articulo2.MomentosAlBorrarF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

private theorem media_sum {ι : Type*} (u : Finset ι) (f : ι → Rect m n → ℝ) :
    mediaRect (fun R => ∑ i ∈ u, f i R) = ∑ i ∈ u, mediaRect (f i) := by
  unfold mediaRect
  rw [sum_comm,sum_div]

private theorem acota_sum (u : Finset (Fin n)) (f : Fin n → ℝ) {C : ℝ} (h0 : 0 ≤ C)
    (h : ∀ i ∈ u, |f i| ≤ C) : |∑ i ∈ u, f i| ≤ (n:ℝ)*C := by
  have hc : (u.card:ℝ) ≤ n := by exact_mod_cast ((card_le_univ u).trans_eq (Fintype.card_fin n))
  calc
    _ ≤ ∑ i ∈ u, |f i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ u, C := sum_le_sum h
    _ = (u.card:ℝ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc h0

/-- Energía cuadrática del menor bajo la ley inducida por el rectángulo inicial. -/
theorem energia_borradaF2 (hm : 1 ≤ m) (hmn : m+1<n) (r : Fin (m+1)) :
    |mediaRect (fun R : Rect (m+1) n => Energia (borrar r R))| ≤ 10*(n:ℝ)^3 := by
  let X (i j : Fin n) (R : Rect (m+1) n) := (codigoCentradoF2 (borrar r R) i j)^2
  have hμ (i j : Fin n) (hij : i≠j) : |mediaRect (X i j)| ≤ 2*(n:ℝ)+8 := by
    have hnn : 0 ≤ mediaRect (X i j) := by unfold mediaRect X; positivity
    rw [abs_of_nonneg hnn]
    exact segundo_codigo_borradoF2 r hij hm hmn
  change |mediaRect (fun R => ∑ i, ∑ j ∈ univ.erase i, X i j R)| ≤ _
  simp_rw [media_sum]
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1 ≤ n by omega)
  apply (acota_sum univ _ (C := (n:ℝ)*(2*n+8)) (by positivity) (fun i _ =>
    acota_sum (univ.erase i) _ (by positivity) (fun j hj => hμ i j (ne_of_mem_erase hj).symm))).trans
  nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (show 0≤(n:ℝ)-1 by linarith)]

/-- Cota para la traza cúbica de la máscara que efectivamente se observa al borrar una fila. -/
theorem traza_cubica_borradaF2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
      ∀ r : Fin (m+1), |mediaRect (fun R : Rect (m+1) n =>
        (((Centrada (borrar r R))ᵀ * Centrada (borrar r R))^3).trace)| ≤ C/(n:ℝ)^2 := by
  obtain ⟨N,C,hC,h⟩ := tercer_momento_borradoF2 hc0 hc
  let M := 1/(1-c)
  have hM : 0≤M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  refine ⟨max N 1, M^3+30*M^5+C*M^6,by positivity,?_⟩
  intro n m hn hm hmn r
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hcn : c*(n:ℝ) < n := by simpa using mul_lt_mul_of_pos_right hc hn0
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
  let W (R : Rect (m+1) n) := sumaCiclicaF2 (borrar r R)
  have hF : |mediaRect F| ≤ 10*(n:ℝ)^3 := energia_borradaF2 hm hs r
  let T (i j l : Fin n) (R : Rect (m+1) n) := productoCiclicoF2 (borrar r R) i j l
  have hW : |mediaRect W| ≤ C*(n:ℝ)^4 := by
    change |mediaRect (fun R => ∑ i, ∑ j ∈ univ.erase i, ∑ l ∈ (univ.erase i).erase j, T i j l R)| ≤ _
    simp_rw [media_sum]
    apply (acota_sum univ _ (C := (n:ℝ)*((n:ℝ)*(C*n))) (by positivity) (fun i _ =>
      acota_sum (univ.erase i) _ (by positivity) (fun j hj =>
      acota_sum ((univ.erase i).erase j) _ (by positivity) (fun l hl =>
        h n m ((le_max_left _ _).trans hn) hm hmn r i j l (ne_of_mem_erase hj).symm
          (ne_of_mem_erase hl).symm (ne_of_mem_erase (mem_of_mem_erase hl)).symm)))).trans_eq
    ring
  have ht (R : Rect (m+1) n) : (((Centrada (borrar r R))ᵀ*Centrada (borrar r R))^3).trace =
      g^3/(n:ℝ)^2+(3*g/n*(1/d)^4)*F R + (1/d)^6*W R := by
    rw [traza_gram_cubica (R := borrar r R)
      (((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1) hs']
    dsimp only [g,d,W,F]
    simp only [div_eq_mul_inv,one_mul,inv_pow]
    ring
  simp_rw [ht]
  rw [mediaRect_sumaF2,mediaRect_sumaF2,mediaRect_constF2 hs.le,mediaRect_escalarF2,mediaRect_escalarF2]
  calc
    _ ≤ |g^3/(n:ℝ)^2|+|(3*g/n*(1/d)^4)*mediaRect F|+|(1/d)^6*mediaRect W| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ = g^3/(n:ℝ)^2 + (3*g/n*(1/d)^4)*|mediaRect F| + (1/d)^6*|mediaRect W| := by
      rw [abs_of_nonneg (by positivity : 0 ≤ g^3/(n:ℝ)^2), abs_mul, abs_mul ((1/d)^6),
        abs_of_nonneg (by positivity : 0 ≤ 3*g/n*(1/d)^4), abs_of_nonneg (by positivity : 0 ≤ (1/d)^6)]
    _ ≤ M^3/(n:ℝ)^2+(3*M/n*(M/n)^4)*(10*(n:ℝ)^3)+(M/n)^6*(C*(n:ℝ)^4) := by gcongr
    _ = _ := by field_simp; ring

end Erdos725.Articulo2
