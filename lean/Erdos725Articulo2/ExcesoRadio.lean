import Erdos725Articulo2.WickRadio

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas
namespace Erdos725.Articulo2

private theorem suma_pesos_soportes {n : ℕ} (hn : 0<n) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (hM : 1≤M) (h : ∀ i j, D i j ≤ M/n)
    (hr : radioLineas D≤1/4) {s : ℝ} (hs : |s| ≤ 3/2) (v : ℕ) :
    let ι := Fin n ⊕ Fin n
    let V := covFisica D s
    (∑ T∈(univ:Finset ι).powersetCard v, ∑ i∈T, ∑ j∈T, |V i j|) ≤
      (2*(n:ℝ))^(v-1)*((8*M+6)*radioLineas D) := by
  let ι := Fin n ⊕ Fin n
  let V := covFisica D s
  let ρ := radioLineas D
  have hρ : 0≤ρ := (sum_nonneg fun _ _ => abs_nonneg _).trans (fila_radio D ⟨0,hn⟩)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have he (i j : ι) : |V i j| ≤ mayoranteRadio D i j := by
    have hx := nucleo_radio_complejo hn hD hM h hr
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hs : ‖(s:ℂ)‖≤3/2) i j
    dsimp only at hx
    rw [nucleo_real_a_complejo] at hx
    simpa only [Matrix.map_apply,Complex.ofRealHom_eq_coe,Complex.norm_real,Real.norm_eq_abs] using hx
  have hcard : Fintype.card ι=2*n := by simp [ι,two_mul]
  have hsum {y : ℝ} (f : ι→ℝ) (hF : ∀ i, f i≤y) : ∑ i, f i ≤ (2*(n:ℝ))*y := by
    exact (sum_le_sum fun i _ => hF i).trans_eq (by simp [hcard])
  have hdiag : (∑ i, |V i i|) ≤ 8*M*ρ := (hsum _ fun i => (he i i).trans (diagonal_radio hn hD hM h hr i)).trans_eq
    (by dsimp [ρ]; field_simp; ring)
  have hall : (∑ i, ∑ j, |V i j|) ≤ 2*(n:ℝ)*(3*ρ) :=
    hsum _ fun i => (sum_le_sum fun j _ => he i j).trans (suma_mayorante_radio hn hD hM h hr i)
  have hi := suma_incidencias_dos (fun i j => |V i j|) (fun _ _ => abs_nonneg _) v
  rw [hcard,Nat.cast_mul,Nat.cast_ofNat] at hi
  apply hi.trans
  by_cases hv : 2≤v
  · rw [if_pos hv]
    apply (add_le_add (mul_le_mul_of_nonneg_left hdiag (by positivity))
      (mul_le_mul_of_nonneg_left hall (by positivity))).trans
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hv
    rw [show v-1=k+1 by omega,show v-2=k by omega,pow_succ]
    dsimp only [ρ]
    nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg (by positivity : (0:ℝ)≤2*n) k) hn0.le) hρ]
  · rw [if_neg hv,add_zero]
    exact (mul_le_mul_of_nonneg_left hdiag (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by dsimp only [ρ]; linarith only [hρ] : 8*M*ρ ≤ (8*M+6)*ρ) (by positivity))

private noncomputable def costoTipoRadio (M : ℝ) (v : ℕ) :=
  (numeroParesWick (v+2):ℝ)*(3*M)^(v+1)*(2:ℝ)^(v-1)*(8*M+6)

theorem exceso_fisico_radio {n : ℕ} (hn : 0<n) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D ∈ doublyStochastic ℝ (Fin n)) {M : ℝ} (hM : 1≤M) (h : ∀ i j, D i j ≤ M/n)
    (hr : radioLineas D≤1/4) {s : ℝ} (hs : |s| ≤ 3/2) :
    |claseWickFisica (covFisica D s) 2| ≤
      (∑ c : Composition 4, costoTipoRadio M c.length)*radioLineas D/(n:ℝ)^2 := by
  classical
  let u := 3*(M/(n:ℝ))
  let V := covFisica D s
  have hu : 0≤u := by dsimp [u]; positivity [show 0≤M by linarith]
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hV (i j : Fin n⊕Fin n) : |V i j| ≤ u := by
    have hx := nucleo_radio_complejo hn hD hM h hr
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hs : ‖(s:ℂ)‖≤3/2) i j
    dsimp only at hx
    rw [nucleo_real_a_complejo] at hx
    apply le_trans _ (serie_entrada_radio hn hD hM h hr i j).2
    simpa only [Matrix.map_apply,Complex.ofRealHom_eq_coe,Complex.norm_real,Real.norm_eq_abs] using hx
  rw [claseWickFisica]
  apply (abs_sum_le_sum_abs ..).trans
  rw [sum_mul,sum_div]
  apply sum_le_sum; intro c _
  let v := c.length
  let S := (univ:Finset (Fin n⊕Fin n)).powersetCard v
  let W := (numeroParesWick (v+2):ℝ)*u^(v+1)
  have hW : 0≤W := by dsimp only [W]; positivity
  let f (T : Finset (Fin n⊕Fin n)) := ∑ i∈T, ∑ j∈T, |V i j|
  have hT (T : Finset (Fin n⊕Fin n)) (hT : T∈S) :
      |pesoGrados (gradosTipo (j:=2) c T)*wick V (v+2) (patasGrados (gradosTipo (j:=2) c T))| ≤ W*f T := by
    have hc : T.card=c.length := (mem_powersetCard.mp hT).2
    have hlen := (longitud_patas _).trans (suma_grados_tipo (j:=2) c T hc)
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right (peso_grados_le _) (abs_nonneg _)).trans
    rw [one_mul]
    exact wick_radio_soporte V T hu hV (v+1) _ hlen (patas_en_tipo c T hc)
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum hT).trans _)
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (suma_pesos_soportes hn D hD hM h hr hs v) hW).trans_eq
  have hlen : 0<v := by
    by_contra! hh
    change c.blocks.length ≤ 0 at hh
    have h0 : c.blocks=[] := List.length_eq_zero_iff.mp (show c.blocks.length=0 by omega)
    have h4 := c.blocks_sum; rw [h0] at h4; contradiction
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
  dsimp only [W,u,costoTipoRadio,v] at *
  rw [hk]; simp only [Nat.succ_sub_one]
  rw [show 3*(M/(n:ℝ))=(3*M)/n by ring,div_pow,mul_pow]
  simp only [pow_succ]; field_simp; ring

end Erdos725.Articulo2
