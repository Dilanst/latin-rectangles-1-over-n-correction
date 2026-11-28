import Erdos725Articulo2.MayoranteRestoDos
import Erdos725Articulo2.EscalasGramFisico
import Erdos725Articulo2.MediaFilaCuarto
import Erdos725Articulo2.CotasExponentesFisicos

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas Erdos725.Articulo1.CoefResidual
open scoped Matrix.Norms.L2Operator
open private diag_gram_derecha norm_trans from Erdos725Articulo1.CoefResidual

namespace Erdos725.Articulo2

/-- Polinomio de dos lazos con su corrección aleatoria lineal en ε. -/
noncomputable def polDosLazos (n : ℕ) (g e s : ℝ) :=
  (-(3/2)*s^4*g^2+(2/3)*s^3*g*(g-1))/n-
    2*g^3*s^6/(3*(n:ℝ)^2)+e/n*(-3*g*s^6+2*(g-1)*s^5)

noncomputable def errorDiagramasDos {n : ℕ} (b : Mat n) : ℝ :=
  ((B b)^3).trace/n+Eps b/(n:ℝ)^2+cubosFueraDiagonal (B b)+cubosFueraDiagonal (B bᵀ)

private theorem fuera0 {n : ℕ} (b : Mat n) : 0≤cubosFueraDiagonal b :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split_ifs <;> positivity))

set_option maxHeartbeats 1800000 in
/-- Estimación uniforme del resto de dos lazos antes de promediar:
aparece la traza cúbica dividida por n, ε/n² y los cubos fuera de las diagonales. -/
theorem dos_lazos_uniformes {M H : ℝ} (hM : 1≤M) (hH : 0≤H) :
    ∃ C : ℝ, 0≤C ∧ ∀ {m n : ℕ} {R : Fin m → Equiv.Perm (Fin n)}, EsLatino R → m<n →
      Razon m n≤M → ∀ s : ℝ, |s|≤2 → ‖s • Centrada R‖ < 1 →
      Gamma (s • Centrada R)≤H → ‖s • Centrada R‖/(1-‖s • Centrada R‖)≤H →
      |(coefFisico (Normalizada R) s).re/n-polDosLazos n (Razon m n) (Eps (Centrada R)) s|≤
        C*errorDiagramasDos (Centrada R) := by
  let A := 4*M+17*H+64
  have hM0 : 0≤M := by linarith
  have hA : 0≤A := by dsimp [A]; positivity
  obtain ⟨C,hC,hbound⟩ := mayorante_resto_dos hA
  refine ⟨C+1280*M*H,by positivity,?_⟩
  intro m n R hR hmn hgM s hs hr hG hw
  let b := Centrada R
  let x := s • b
  let g := Razon m n
  let e := Eps b
  let y := ((B b)^3).trace
  let v := s^2*g/n
  let u := 2*M/n
  have hn : 0<(n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hmn)
  have hg : 0≤g := div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr (by exact_mod_cast hmn)).le
  have hv : 0≤v := by dsimp [v]; positivity
  have hu : 0≤u := by dsimp [u]; positivity
  have hA₁ : 4*M≤A := by dsimp [A]; linarith
  have hA₂ : 16*H≤A := by dsimp [A]; linarith
  have hA₃ : 64≤A := by dsimp [A]; linarith
  have hAH : H≤A := by dsimp [A]; linarith
  have hs2 : s^2≤4 := by simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans_eq (by norm_num)
  have hs4 : (s^2)^2≤16 := (pow_le_pow_left₀ (sq_nonneg _) hs2 2).trans_eq (by norm_num)
  have hs6 : (s^2)^3≤64 := (pow_le_pow_left₀ (sq_nonneg _) hs2 3).trans_eq (by norm_num)
  have hrt : ‖xᵀ‖ < 1 := (norm_trans x).trans_lt hr
  have hGt : Gamma xᵀ=Gamma x := by simp only [Gamma,norm_trans]
  have hGT : Gamma xᵀ≤H := hGt ▸ hG
  have he0 : 0≤e := by
    obtain ⟨σ,X,Y,hXY,hX,hY,hσ,_⟩ := factorizacion_espectral_polar b
    dsimp [e,Eps,B]; rw [traza_potencias_factores _ X Y σ hXY hX hY]
    exact sum_nonneg (fun i _ => pow_nonneg (hσ i).1 _)
  have hy0 : 0≤y := by
    obtain ⟨σ,X,Y,hXY,hX,hY,hσ,_⟩ := factorizacion_espectral_polar b
    dsimp [y,B]; rw [traza_potencias_factores _ X Y σ hXY hX hY]
    exact sum_nonneg (fun i _ => pow_nonneg (hσ i).1 _)
  have htp (p : ℕ) : ((B xᵀ)^(p+1)).trace=((B x)^(p+1)).trace := traza_gram_transpuesta x p
  have hEp : Eps x=(s^2)^2*e := traza_gram_escalada b s 2
  have hYp : ((B x)^3).trace=(s^2)^3*y := traza_gram_escalada b s 3
  have hT (z : Mat n) (hz : ‖z‖ < 1) : Eps z≤T z ∧ T z≤Gamma z*Eps z := by
    simpa only [pow_one] using cotas_traza_resolvente z hz 2 1
  have hEpt : Eps xᵀ=Eps x := htp 1
  have hEx0 : 0≤Eps x := by rw [hEp]; exact mul_nonneg (sq_nonneg _) he0
  have hTx0 := hEx0.trans (hT x hr).1
  have hTxt0 : 0≤T xᵀ := ((hEpt ▸ hEx0) : 0≤Eps xᵀ).trans (hT xᵀ hrt).1
  have hTxA : T x ≤ A*e := by
    calc
      _ ≤ Gamma x*Eps x := (hT x hr).2
      _ ≤ H*(16*e) := by rw [hEp]; exact mul_le_mul hG (mul_le_mul_of_nonneg_right hs4 he0) (mul_nonneg (sq_nonneg _) he0) hH
      _ ≤ _ := by rw [←mul_assoc,mul_comm H]; exact mul_le_mul_of_nonneg_right hA₂ he0
  have hTxtA : T xᵀ≤A*e := by
    have h := (hT xᵀ hrt).2
    rw [hGt,hEpt,hEp] at h
    have hh := mul_le_mul hG (mul_le_mul_of_nonneg_right hs4 he0) (mul_nonneg (sq_nonneg _) he0) hH
    exact h.trans (hh.trans ((by rw [←mul_assoc,mul_comm H]; exact mul_le_mul_of_nonneg_right hA₂ he0) : H*(16*e)≤A*e))
  obtain ⟨hz3,h43,_⟩ := traza_cuatro_le_tres x hr
  have hz4 := (potencias_gram_acotadas x hr.le (j:=4) (by decide)).1
  have hyA : ((B x)^3).trace≤A*y := by rw [hYp]; exact mul_le_mul_of_nonneg_right (hs6.trans hA₃) hy0
  have ht3 : ((B xᵀ)^3).trace=((B x)^3).trace := htp 2
  have ht4 : ((B xᵀ)^4).trace=((B x)^4).trace := htp 3
  have hz3' : 0≤((B xᵀ)^3).trace := by rw [ht3]; exact hz3
  have hz4' : 0≤((B xᵀ)^4).trace := by rw [ht4]; exact hz4
  have hyA' : ((B xᵀ)^3).trace≤A*y := by rw [ht3]; exact hyA
  have hy4A : ((B x)^4).trace≤A*y := h43.trans hyA
  have hy4A' : ((B xᵀ)^4).trace≤A*y := by rw [ht4]; exact hy4A
  have hf (z : Mat n) : cubosFueraDiagonal (B (s • z))≤A*cubosFueraDiagonal (B z) := by
    rw [fuera_diagonal_escalada]
    apply mul_le_mul_of_nonneg_right _ (fuera0 _)
    exact (by convert hs6 using 1; ring : s^6≤64).trans hA₃
  have hf' : cubosFueraDiagonal (B xᵀ)≤A*cubosFueraDiagonal (B bᵀ) := by
    simpa only [x,transpose_smul] using hf bᵀ
  have hvA : v≤A*(1/n) := by
    dsimp [v]; rw [←div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right ((mul_le_mul hs2 hgM hg (by norm_num)).trans hA₁) hn.le
  have huA : u≤A*(1/n) := by
    dsimp [u]; rw [←div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  have hrest := hbound x hv hu (one_div_nonneg.mpr hn.le) he0 hy0 (fuera0 (B b)) (fuera0 (B bᵀ))
    hr hvA huA (hw.trans hAH) (hG.trans hAH) (hGT.trans hAH) hTx0 hTxt0 hTxA hTxtA
    hz3 hz3' hyA hyA' hz4 hz4' hy4A hy4A' (hf b) hf'
  have hentries (i j) : |x i j|≤u := by
    have hbase : |b i j|≤M/n := by
      dsimp only [b]; rw [centrada_entrada hmn]
      split_ifs
      · rw [abs_div,abs_neg,abs_one,abs_of_nonneg hn.le]; exact div_le_div_of_nonneg_right hM hn.le
      · rw [abs_of_nonneg (div_nonneg hg hn.le)]; exact div_le_div_of_nonneg_right hgM hn.le
    change |s*b i j|≤_
    rw [abs_mul]
    exact (mul_le_mul hs hbase (abs_nonneg _) (by norm_num)).trans_eq (by dsimp [u]; ring)
  have hdiag (i) : B x i i=v := by
    rw [gram_escalado_fisico b s,smul_apply,smul_eq_mul,diag_gram_derecha hR hmn]
    dsimp only [v,g]; ring
  have hrow (i) : (x*xᵀ) i i=v := by
    have ht : B xᵀ = (s^2) • B bᵀ := by simpa only [x,transpose_smul] using gram_escalado_fisico bᵀ s
    have hh (i) : B bᵀ i i=g/n := by simpa only [B,transpose_transpose] using gram_diagonal hR hmn i
    change (x*xᵀ) i i=_
    rw [show x*xᵀ=B xᵀ by simp [B],ht,smul_apply,smul_eq_mul,hh]; dsimp only [v]; ring
  have hrem := (resto_dos_lazos_cuadratico (Nat.zero_lt_of_lt hmn) x hr hv (q:=s^2*g) rfl hu hentries hrow hdiag).trans hrest
  let a := -3*s^2*g+2*s*(g-1)
  have ha : |a|≤20*M := by
    have hgabs : |g-1|≤M+1 := (abs_sub _ _).trans (by rw [abs_of_nonneg hg,abs_one]; linarith)
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg s),abs_of_nonneg hg,
      abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [mul_le_mul hs2 hgM hg (by norm_num),mul_le_mul hs hgabs (abs_nonneg _) (by norm_num),hM]
  have hterror := traza_resolvente_dos_lazos x hr
  have hTD : |T x-(s^2)^2*e|≤H*64*y := by
    rw [←hEp,abs_of_nonneg hterror.1]
    rw [hYp] at hterror
    exact hterror.2.trans ((mul_le_mul hG (mul_le_mul_of_nonneg_right hs6 hy0) (mul_nonneg (by positivity) hy0) hH).trans_eq (by ring))
  have hAE : |a*(T x-(s^2)^2*e)/n|≤1280*M*H*(y/n) := by
    rw [abs_div,abs_mul,abs_of_nonneg hn.le]
    exact (div_le_div_of_nonneg_right (mul_le_mul ha hTD (abs_nonneg _) (by positivity)) hn.le).trans_eq (by ring)
  have hform := dos_lazos_escalados hR hmn s hr
  have hid : (coefFisico (Normalizada R) s).re/n-polDosLazos n g e s =
      (Rem x (s^2*g)/n+2/3*n*v^3)+a*(T x-(s^2)^2*e)/n := by
    rw [hform]; dsimp [polDosLazos,v,a,x,b,g,e]; field_simp; ring
  rw [hid]
  apply (abs_add_le ..).trans ((add_le_add hrem hAE).trans _)
  have hh : y/n≤errorDiagramasDos b := by
    dsimp only [errorDiagramasDos,y]; linarith only [div_nonneg he0 (sq_nonneg (n:ℝ)),fuera0 (B b),fuera0 (B bᵀ)]
  calc
    _ ≤ C*errorDiagramasDos b+1280*M*H*errorDiagramasDos b := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left hh (by positivity))
      apply le_of_eq; dsimp only [errorDiagramasDos,e,y]; ring
    _ = _ := by ring

end Erdos725.Articulo2
