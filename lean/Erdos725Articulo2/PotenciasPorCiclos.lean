import Erdos725Articulo2.DefectoPorNiveles
import Erdos725Articulo2.PotenciasParaExpansion

open Finset
namespace Erdos725.Articulo2

private theorem suma_triangulo (r : ℕ) (x : ℝ) (c : ℕ → ℝ) :
    (∑ h ∈ range (r+1), x^(r-h)*(∑ j ∈ range (h+1), x^(h-j)*c j)) =
      ∑ j ∈ range (r+1), (r-j+1:ℕ)*x^(r-j)*c j := by
  have hr (h : ℕ) (hh : h ∈ range (r+1)) :
      (range (r+1)).filter (fun j => j≤h)=range (h+1) := by
    ext j
    simp only [mem_filter,mem_range] at *
    omega
  calc
    _ = ∑ h ∈ range (r+1), ∑ j ∈ range (r+1), if j≤h then x^(r-j)*c j else 0 := by
      apply sum_congr rfl
      intro h hh
      rw [← sum_filter,hr h hh,mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [← mul_assoc,← pow_add]
      congr 2
      have hj' := mem_range.mp hj
      have hh' := mem_range.mp hh
      omega
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have hf : (range (r+1)).filter (fun h => j≤h)=Icc j r := by ext h; simp; omega
      rw [← sum_filter,hf,sum_const,nsmul_eq_mul,Nat.card_Icc]
      rw [show r+1-j=r-j+1 by have hh := mem_range.mp hj; omega]
      ring

private theorem suma_pares {n : ℕ} (G : Soporte n) (r : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (r+1), f j*(grafoSoporte G).ciclosOrientados j) =
      ∑ l ∈ Icc 2 (r/2), f (2*l)*(grafoSoporte G).ciclosOrientados (2*l) := by
  let H := grafoSoporte G
  let T := (Icc 2 (r/2)).image (fun l => 2*l)
  have ht : T ⊆ range (r+1) := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    have hh := (mem_Icc.mp hl).2
    exact mem_range.mpr (by omega)
  have hz (j : ℕ) (hj : j ∈ range (r+1)) (hm : j ∉ T) : H.ciclosOrientados j=0 := by
    by_cases h0 : j<3
    · simp [GrafoAristas.ciclosOrientados,not_le.mpr h0]
    have hl : j/2<2 ∨ j≠2*(j/2) := by
      by_contra! he
      apply hm
      exact mem_image.mpr ⟨j/2,mem_Icc.mpr ⟨he.1,by have h := mem_range.mp hj; omega⟩,he.2.symm⟩
    have hp : j=2*(j/2)+1 := by omega
    conv_lhs => rw [hp]
    exact H.ciclosOrientados_impares ladoSoporte (lado_soporte_alterno G) _
  rw [← sum_subset ht (fun j hj hm => by rw [show (grafoSoporte G).ciclosOrientados j=0 from hz j hj hm,Nat.cast_zero,mul_zero])]
  change (∑ j ∈ (Icc 2 (r/2)).image (fun l => 2*l), _) = _
  rw [sum_image]
  exact fun i _ j _ h => by omega

/-- Cota refinada del lema de potencias mediante todos los ciclos simples pares,
contados sin orientación ni raíz. -/
theorem potencias_por_ciclos {a n : ℕ} (ha : 2≤a) {G : Soporte n} (hG : G ∈ soportesRegulares a n)
    (r : ℕ) (_hr : 5≤r) :
    let p := ((raicesMu G).map (fun θ => θ^r)).sum
    0 ≤ (n:ℝ)*paseosArbol a (2*r) 0-p ∧
      (n:ℝ)*paseosArbol a (2*r) 0-p ≤ 2*4^r*∑ l ∈ Icc 2 (r/2),
        (l:ℝ)*(r-2*l+1:ℕ)*(a:ℝ)^(r-2*l)*ciclosPares G l := by
  dsimp only
  refine ⟨(cola_potencias ha hG r).1,?_⟩
  let H := grafoSoporte G
  let c (k : ℕ) : ℝ := H.ciclosOrientados k
  let f (h : ℕ) (v : VerticeSoporte n) : ℝ := H.faltasNivel a h univ v a
  have hd (v : VerticeSoporte n) : (H.vecinos v).card=a := grados_grafo_soporte hG v
  have hF (h : ℕ) : (∑ v : VerticeSoporte n, f h v) ≤ ∑ j ∈ range (h+1), (a:ℝ)^(h-j)*c j := by
    dsimp only [f,c]
    exact_mod_cast H.faltas_acotadas_ciclos hd (soporte_sin_triangulos G) h
  have hrow (v : VerticeSoporte n) :
      (paseosArbol a (2*r) 0:ℝ)-H.vueltasRaiz r univ v ≤ ∑ h ∈ range (r+1), (4:ℝ)^r*(a:ℝ)^(r-h)*f h v := by
    rw [← vueltasRegulares_eq_paseosArbol]
    exact H.defecto_por_nivel (fun v => (hd v).le) r univ v (mem_univ _) a le_rfl (by rw [H.iniciales,hd])
  have hsum := sum_le_sum (s:=univ) (fun v _ => hrow v)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,sum_comm] at hsum
  have hl : (∑ h ∈ range (r+1), ∑ v : VerticeSoporte n, (4:ℝ)^r*(a:ℝ)^(r-h)*f h v) ≤
      4^r*∑ j ∈ range (r+1), (r-j+1:ℕ)*(a:ℝ)^(r-j)*c j := by
    rw [← suma_triangulo,mul_sum]
    apply sum_le_sum
    intro h _
    rw [← mul_sum,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF h) (by positivity)
  have hbound := hsum.trans hl
  have hp := suma_pares G r (fun j => (r-j+1:ℕ)*(a:ℝ)^(r-j))
  change (∑ j ∈ range (r+1), (r-j+1:ℕ)*(a:ℝ)^(r-j)*c j) = _ at hp
  rw [hp] at hbound
  have hs : (∑ l ∈ Icc 2 (r/2), (r-2*l+1:ℕ)*(a:ℝ)^(r-2*l)*((grafoSoporte G).ciclosOrientados (2*l):ℝ)) =
      4*∑ l ∈ Icc 2 (r/2), (l:ℝ)*(r-2*l+1:ℕ)*(a:ℝ)^(r-2*l)*ciclosPares G l := by
    rw [mul_sum]
    apply sum_congr rfl
    intro l hl
    have hn : (l:ℝ)≠0 := by exact_mod_cast (show l≠0 by have hh := (mem_Icc.mp hl).1; omega)
    dsimp [ciclosPares]
    field_simp
  rw [hs] at hbound
  rw [godsil_soporte ha hG]
  change (n:ℝ)*paseosArbol a (2*r) 0-(∑ v : VerticeSoporte n, (H.vueltasRaiz r univ v:ℝ))/2 ≤ _
  linarith only [hbound]

end Erdos725.Articulo2
