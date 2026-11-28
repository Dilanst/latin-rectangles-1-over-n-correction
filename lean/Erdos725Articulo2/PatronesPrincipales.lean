import Erdos725Articulo1.Matrices

open Finset Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2

private noncomputable def potenciaEntrada {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ∑ i, ∑ j, b i j ^k

theorem momentos_binarios {n m : ℕ} {R : Fin m → Equiv.Perm (Fin n)} (hR : EsLatino R) (hm : m<n) :
    let g := Razon m n
    let b := Centrada R
    (∑ i, ∑ j, b i j^2) = g ∧ (∑ i, ∑ j, b i j^3) = g*(g-1)/n ∧
      (∑ i, ∑ j, b i j^4) = (g^3-g^2+g)/(n:ℝ)^2 := by
  let g := Razon m n
  let b := Centrada R
  have hn : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hd : (n:ℝ)-m≠0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne')
  have h2 : potenciaEntrada b 2=g := by
    have hh := traza_gram hR hm
    rw [trace_mul_comm] at hh
    simpa only [potenciaEntrada,b,g,trace,diag_apply,mul_apply,transpose_apply,sq] using hh
  have h3 : potenciaEntrada b 3=g*(g-1)/n := by
    rw [potenciaEntrada,suma_cubos hR hm]
    dsimp [g,Razon]
    field_simp
    ring
  have e4 (i j) : b i j^4 = ((g-1)/n)*b i j^3 + (g/(n:ℝ)^2)*b i j^2 := by
    dsimp only [b]
    rw [centrada_entrada hm]
    split_ifs <;> dsimp only [g] <;> field_simp <;> ring
  have h4 : potenciaEntrada b 4=(g^3-g^2+g)/(n:ℝ)^2 := by
    unfold potenciaEntrada
    simp only [e4,sum_add_distrib,←mul_sum]
    change (g-1)/n*potenciaEntrada b 3+g/(n:ℝ)^2*potenciaEntrada b 2=_
    rw [h2,h3]; ring
  exact ⟨h2,h3,h4⟩

/-- Aproximación de la covarianza con diagonal d y bloque cruzado sb. -/
noncomputable def nucleoPrincipal {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (s d : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks (diagonal (fun _ => d)) (s • b) (s • bᵀ) (diagonal (fun _ => d))

private theorem diagonal_principal {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (s d : ℝ) (a : Fin n ⊕ Fin n) :
    nucleoPrincipal b s d a a = d := by cases a <;> simp [nucleoPrincipal]

private theorem haces_principales {n : ℕ} (b : Matrix (Fin n) (Fin n) ℝ) (s d : ℝ)
    {k : ℕ} (hk : k≠0) :
    (∑ a, ∑ t, nucleoPrincipal b s d a t ^ k) = 2*n*d^k + 2*s^k*potenciaEntrada b k := by
  have hdiag (i : Fin n) : (∑ j, (diagonal (fun _ : Fin n => d) i j)^k) = d^k := by
    rw [sum_eq_single i]
    · simp
    · intro j _ h; simp [Ne.symm h,hk]
    · simp
  simp only [Fintype.sum_sum_type,nucleoPrincipal,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,hdiag,smul_apply,smul_eq_mul,mul_pow,
    transpose_apply,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sum_comm (f:=fun i j : Fin n => b j i^k)]
  dsimp only [potenciaEntrada]; ring

/-- Contribución ponderada de los cuatro emparejamientos conexos supervivientes
de tres lazos. Los dos vértices pueden llevar la misma línea. -/
noncomputable def cuatroPatrones {ι : Type*} [Fintype ι] (V : ι→ι→ℝ) : ℝ :=
  -(5/2)*(∑ a, V a a^3)+(3/4)*(∑ a, ∑ t, V a t^4)+
    (9/4)*(∑ a, ∑ t, V a a*V a t^2*V t t)+4*(∑ a, ∑ t, V a a*V a t^3)

noncomputable def polTresLazos (g s : ℝ) : ℝ :=
  (3/2)*(g-g^2+g^3)*s^4+8*g^2*(1-g)*s^5+(19/2)*g^3*s^6

/-- En la máscara binaria estos cuatro patrones dan el polinomio de tres
lazos, con su corrección diagonal completa de orden n⁻³. -/
theorem cuatro_patrones_principales {m n : ℕ} {R : Fin m → Equiv.Perm (Fin n)}
    (hR : EsLatino R) (hm : m<n) (s : ℝ) :
    let g := Razon m n
    cuatroPatrones (nucleoPrincipal (Centrada R) s (-(s^2)*g/n)) =
      polTresLazos g s/(n:ℝ)^2 + 14*g^4*s^8/(n:ℝ)^3 := by
  let g := Razon m n
  let b := Centrada R
  let d := -(s^2)*g/n
  let V := nucleoPrincipal b s d
  dsimp only
  change cuatroPatrones V = _
  have hd (a) : V a a=d := diagonal_principal b s d a
  have hh (k : ℕ) (hk : k≠0) : (∑ a, ∑ t, V a t^k) = _ := haces_principales b s d hk
  have hc : (∑ a : Fin n ⊕ Fin n, d^3) = 2*n*d^3 := by
    simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,nsmul_eq_mul]; ring
  have hmixed (a t) : d*V a t^2*d=d^2*V a t^2 := by ring
  obtain ⟨h2,h3,h4⟩ := momentos_binarios hR hm
  change potenciaEntrada b 2=g at h2
  change potenciaEntrada b 3=g*(g-1)/n at h3
  change potenciaEntrada b 4=(g^3-g^2+g)/(n:ℝ)^2 at h4
  unfold cuatroPatrones
  simp only [hd,hmixed,←mul_sum,hc,hh 2 (by decide),hh 3 (by decide),hh 4 (by decide),h2,h3,h4]
  dsimp only [d,polTresLazos]
  change _ = (3/2*(g-g^2+g^3)*s^4+8*g^2*(1-g)*s^5+19/2*g^3*s^6)/(n:ℝ)^2+14*g^4*s^8/(n:ℝ)^3
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  field_simp
  ring

end Erdos725.Articulo2
