import Erdos725Articulo2.EnergiaRegresionF2
import Erdos725Articulo2.TrazaAlBorrarF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila
open scoped Matrix.Norms.L2Operator

namespace Erdos725.Articulo2

theorem energia_media_casillasF2 (hR0 : HipR0) {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m:ℝ)+1 ≤ c*n →
      ∀ r : Fin (m+1), mediaRect (fun R : Rect (m+1) n => energiaCasillasF2 (borrar r R)) ≤ C/(n:ℝ)^2 := by
  let ρ := (2:ℝ)^(-(4:ℝ)⁻¹)
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let G := (1-ρ^2)⁻¹
  have hr2 : 0<1-ρ^2 := by nlinarith [mul_pos (sub_pos.mpr hρ) (show 0<1+ρ by linarith)]
  have hG : 0 ≤ G := (inv_pos.mpr hr2).le
  let M := 1/(1-c)
  have hM : 1 ≤ M := (le_div_iff₀ (sub_pos.mpr hc)).mpr (by linarith)
  obtain ⟨N,C,hC,h⟩ := energia_theta_de_R0F2 hR0 hM (sub_pos.mpr hρ) (by linarith)
  obtain ⟨NT,T,hT,ht⟩ := traza_cubica_borradaF2 hc0 hc
  obtain ⟨NL,hL⟩ := exists_nat_ge (40/(1-c)^2)
  obtain ⟨ND,hD⟩ := exists_nat_ge (3*M)
  have ha : 0<2*(radioBueno c)^2 := by dsimp [radioBueno]; have hp := sub_pos.mpr hc; positivity
  obtain ⟨NB,hB⟩ := cola_polinomio_exponencial ha 1 6
  refine ⟨N+NT+NL+ND+NB+2,200*G^2*T+C+1,by positivity,?_⟩
  intro n m hn hm hmn r
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hcn : c*(n:ℝ)<n := by simpa using mul_lt_mul_of_pos_right hc hn0
  have hs : m+1<n := by exact_mod_cast hmn.trans_lt hcn
  have hL' : 40/(1-c)^2 ≤ n := hL.trans (by exact_mod_cast (show NL ≤ n by omega))
  have hd : 0 < (n:ℝ)-m := sub_pos.mpr (by exact_mod_cast (show m<n by omega))
  have hdn : ((n-m:ℕ):ℝ)=(n:ℝ)-m := Nat.cast_sub (by omega)
  have hden : (n:ℝ)/((n:ℝ)-m) ≤ M := (div_le_div_iff₀ hd (sub_pos.mpr hc)).mpr (by linarith)
  have hdeg : 3 ≤ n-m := by
    have hD' := hD.trans (show (ND:ℝ)≤n by exact_mod_cast (show ND≤n by omega))
    have hden' := (div_le_iff₀ hd).mp hden
    have h3 : (3:ℝ) ≤ (n:ℝ)-m := by nlinarith [show 0<M by linarith]
    exact_mod_cast (hdn ▸ h3 : (3:ℝ) ≤ ((n-m:ℕ):ℝ))
  let b (R : Rect (m+1) n) := Centrada (borrar r R)
  let t (R : Rect (m+1) n) := (((b R)ᵀ*b R)^3).trace
  let I (R : Rect (m+1) n) : ℝ := if EsBueno c R.val then 0 else 1
  have ht0 (R) : 0 ≤ t R := ((gram_semidefinida (b R)).pow 3).trace_nonneg
  have hpoint (R : Rect (m+1) n) : energiaCasillasF2 (borrar r R) ≤
      (200*G^2)*t R + C/(n:ℝ)^2 + (n:ℝ)^4 * I R := by
    by_cases hb : EsBueno c R.val
    · simp only [I,hb,if_true,mul_zero,add_zero]
      let S := borrar r R
      have hlat : EsLatino S := ((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1
      have hh := clase_buena_quitar_fila hc hL' hmn (mem_filter.mp R.property).2 hb r
      have hap : ‖b R‖≤ρ := hh.2.1
      have hcl : MascaraRegularClase (Residual S) (n-m) M (1-ρ) := by
        refine ⟨residual_fila hlat,residual_columna hlat,?_,?_⟩
        · rwa [hdn]
        · rw [hdn,sub_sub_cancel]; exact hap
      have he : energiaCasillasF2 S ≤ 200*(CoefResidual.Gamma (b R))^2*t R+C/(n:ℝ)^2 := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2≤n by omega)
        rw [Nat.add_comm] at hk
        subst n
        rw [energiaCasillas_eq_fisicaF2 S (by omega)]
        have hy := h k (k+2-m) (by omega) hdeg (Residual S) hcl
        simp only [hdn] at hy
        simpa only [Nat.cast_add,Nat.cast_ofNat,b,t,S,Centrada,CoefResidual.B] using hy
      have hρsq : ‖b R‖^2 ≤ ρ^2 := pow_le_pow_left₀ (norm_nonneg _) hap 2
      have hγ : CoefResidual.Gamma (b R) ≤ G :=
        inv_anti₀ hr2 (by linarith)
      have hg0 : 0 ≤ CoefResidual.Gamma (b R) := inv_nonneg.mpr (by linarith)
      exact he.trans (by gcongr; exact ht0 R)
    · simp only [I,hb,if_false,mul_one]
      have he := energiaCasillas_crudaF2 (borrar r R) (by omega) (by omega)
      linarith [mul_nonneg (by positivity : 0 ≤ 200*G^2) (ht0 R), div_nonneg hC (sq_nonneg (n:ℝ))]
  have hmT := ht n m (by omega) hm hmn r
  change |mediaRect t| ≤ _ at hmT
  have hmt := (le_abs_self _).trans hmT
  have hmI := prob_no_bueno hc hL' (show 1 ≤ m+1 by omega) (by exact_mod_cast hmn)
  rw [media_subtipo] at hmI
  change mediaRect I ≤ _ at hmI
  have htail : (n:ℝ)^4 * mediaRect I ≤ 1/(n:ℝ)^2 := by
    apply (mul_le_mul_of_nonneg_left hmI (by positivity : 0 ≤ (n:ℝ)^4)).trans
    have hb := hB n (by omega)
    rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast,one_mul] at hb
    convert hb using 1
    ring_nf
  have hμ := mediaRect_monoF2 hpoint
  simp only [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hs.le] at hμ
  refine hμ.trans ?_
  calc
    _ ≤ (200*G^2)*(T/(n:ℝ)^2)+C/(n:ℝ)^2+1/(n:ℝ)^2 := by gcongr
    _ = _ := by ring

end Erdos725.Articulo2
