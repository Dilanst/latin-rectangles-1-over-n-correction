import Erdos725Articulo2.MasaMarcasLatinasE

open Finset Filter Topology Erdos725.Articulo1

namespace Erdos725.Articulo2

variable {a n : ℕ}

theorem bayes_marcas_latinasE (P : Finset (Fin a×Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) (han : a ≤ n) :
    proporcion (muestraMarcadaE P ρ) (Lat a n) =
      masaMarcasE P ρ*leyLatinaMarcadaE (columnasMarcadasE P) ρ / leyLatinaMarcadaE (fun _ => ∅) ρ := by
  let M := muestraMarcadaE P ρ
  have hp : 0<M.card := card_pos.mpr ⟨ρ,mem_filter.mpr ⟨mem_univ _,fun _ _ _ => rfl⟩⟩
  have he : leyLatinaMarcadaE (fun _ => ∅) ρ = proporcion (Lat a n) univ := by
    rw [masa_latina_libreE,proporcion,inter_univ,card_univ]
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_perm,Nat.cast_pow]
    rfl
  rw [proporcion_latina_condicionadaE,he,masaMarcasE]
  simp only [proporcion,inter_univ]
  exact condicion_finita univ M (Lat a n) (subset_univ _) (subset_univ _) hp (L_pos a n han)

theorem cuatro_entradas_latinasE (a : ℕ) (ha : 1 ≤ a) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N ≤ n → ∀ (P : Finset (Fin a×Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)),
      P.card=4 → compatiblesFilasE (columnasMarcadasE P) ρ →
      |(n:ℝ)^4*proporcion (muestraMarcadaE P ρ) (Lat a n)-1| ≤ C/n := by
  let δ := Real.exp (-(a:ℝ)*((a:ℝ)-1)/2)/2
  have hd : 0<δ := half_pos (Real.exp_pos _)
  have hlim := (erdos_kaplansky_fijo a ha).eventually (Ioi_mem_nhds (a:=δ) (by dsimp [δ]; linarith [Real.exp_pos (-(a:ℝ)*((a:ℝ)-1)/2)]))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlim
  refine ⟨N+a+8,120+512*a/δ,by positivity,?_⟩
  intro n hn P ρ hP hcomp
  have h8 : 8 ≤ n := by omega
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let p := leyLatinaMarcadaE (fun _ => ∅) ρ
  let q := (n:ℝ)^4*masaMarcasE P ρ
  let b := leyLatinaMarcadaE (columnasMarcadasE P) ρ
  have hpd : δ ≤ p := by dsimp only [p]; rw [masa_latina_libreE]; exact le_of_lt (hN n (by omega))
  have hp : 0<p := hd.trans_le hpd
  obtain ⟨hlo,hhi,he⟩ := masa_cuatro_relativaE P ρ h8 hP
  change 1 ≤ q at hlo
  change q ≤ 16 at hhi
  change |q-1| ≤ _ at he
  have hbp := acoplamiento_cuatro_latinoE P ρ (by omega) hP.le hcomp
  rw [hP,Nat.cast_ofNat,Nat.cast_sub (by omega : 4 ≤ n),Nat.cast_ofNat] at hbp
  have hbp' : |b-p| ≤ (32*(a:ℝ))/n := by
    have hn8 : (8:ℝ) ≤ n := by exact_mod_cast h8
    have hd4 : 0<(n:ℝ)-4 := by linarith
    refine hbp.trans ?_
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ hd4 hn0]
    nlinarith only [mul_le_mul_of_nonneg_right hn8 (Nat.cast_nonneg (α:=ℝ) a)]
  have hmain : (n:ℝ)^4*proporcion (muestraMarcadaE P ρ) (Lat a n)-1 = (q-1)+(q/p)*(b-p) := by
    rw [bayes_marcas_latinasE P ρ (by omega)]
    change (n:ℝ)^4*(masaMarcasE P ρ*b/p)-1=_
    dsimp only [q]
    field_simp; ring
  rw [hmain]
  have hqp : |q/p| ≤ 16/δ := by
    rw [abs_of_nonneg (div_nonneg (by linarith) hp.le)]
    exact div_le_div₀ (by norm_num) hhi hd hpd
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact (add_le_add he (mul_le_mul hqp hbp' (abs_nonneg _) (by positivity))).trans_eq (by field_simp; ring)

end Erdos725.Articulo2
