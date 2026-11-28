import Erdos725Articulo1.GammaTaylor

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

private noncomputable def mGamma (K l : ℕ) : ℝ := (K:ℝ)^l*(K-l).factorial/K.factorial

private theorem momento_paso {K l : ℕ} (hl : l<K) :
    mGamma K (l+1) = mGamma K l*K/((K:ℝ)-l) := by
  have ht : K-l=K-(l+1)+1 := by omega
  have hf : (K-l).factorial=(K-l)*(K-(l+1)).factorial := by
    conv_lhs => rw [ht,Nat.factorial_succ]
    rw [← ht]
  have hd : 0<(K:ℝ)-l := sub_pos.mpr (by exact_mod_cast hl)
  simp only [mGamma,hf,Nat.cast_mul,Nat.cast_sub hl.le,pow_succ]
  field_simp

private theorem formula_centrada {K j : ℕ} (hj : j≤K) :
    mediaGamma K (fun t => ((K:ℝ)/t-1)^j) =
      ∑ l ∈ range (j+1), ((-1:ℝ)^(j-l)*j.choose l)*mGamma K l := by
  have bin (x : ℝ) : (x-1)^j = ∑ l ∈ range (j+1), ((-1:ℝ)^(j-l)*j.choose l)*x^l := by
    rw [sub_eq_add_neg,add_pow]
    exact sum_congr rfl (fun i _ => by ring)
  simp_rw [bin]
  exact mediaGamma_polinomio _ _ (fun l hl => by have := mem_range.mp hl; omega)

/-- Dos momentos centrados adicionales que se necesitan al promediar hasta
segundo orden. El quinto es firmado y el sexto es el sexto absoluto. -/
theorem momentos_gamma_cinco_seis {K : ℕ} (hK : 6≤K) :
    let N := (K:ℝ)
    mediaGamma K (fun t => (N/t-1)^5)=(40*N+96)/((N-1)*(N-2)*(N-3)*(N-4)) ∧
    mediaGamma K (fun t => (N/t-1)^6)=(15*N^2+430*N+600)/((N-1)*(N-2)*(N-3)*(N-4)*(N-5)) := by
  let N := (K:ℝ)
  have hN : 6≤N := by dsimp [N]; exact_mod_cast hK
  have hn₀ : 0<N := by linarith
  have hn₁ : 0<N-1 := by linarith
  have hn₂ : 0<N-2 := by linarith
  have hn₃ : 0<N-3 := by linarith
  have hn₄ : 0<N-4 := by linarith
  have hn₅ : 0<N-5 := by linarith
  have h0 : mGamma K 0=1 := by simp [mGamma,Nat.factorial_ne_zero]
  have h1 : mGamma K 1=1 := by
    rw [momento_paso (l:=0) (by omega),h0]
    simp [show (K:ℝ)≠0 from hn₀.ne']
  have h2 : mGamma K 2=N/(N-1) := by rw [momento_paso (l:=1) (by omega),h1]; norm_num [N]
  have h3 : mGamma K 3=N^2/((N-1)*(N-2)) := by
    rw [momento_paso (l:=2) (by omega),h2]; push_cast; change _*N/(N-2)=_; field_simp
  have h4 : mGamma K 4=N^3/((N-1)*(N-2)*(N-3)) := by
    rw [momento_paso (l:=3) (by omega),h3]; push_cast; change _*N/(N-3)=_; field_simp
  have h5 : mGamma K 5=N^4/((N-1)*(N-2)*(N-3)*(N-4)) := by
    rw [momento_paso (l:=4) (by omega),h4]; push_cast; change _*N/(N-4)=_; field_simp
  have h6 : mGamma K 6=N^5/((N-1)*(N-2)*(N-3)*(N-4)*(N-5)) := by
    rw [momento_paso (l:=5) (by omega),h5]; push_cast; change _*N/(N-5)=_; field_simp
  have μ5 := formula_centrada (K:=K) (j:=5) (by omega)
  have μ6 := formula_centrada (K:=K) (j:=6) (by omega)
  norm_num [sum_range_succ,Nat.choose,h0,h1,h2,h3,h4,h5,h6] at μ5 μ6
  exact ⟨μ5.trans (by change _=(40*N+96)/((N-1)*(N-2)*(N-3)*(N-4)); field_simp; ring),
    μ6.trans (by change _=(15*N^2+430*N+600)/((N-1)*(N-2)*(N-3)*(N-4)*(N-5)); field_simp; ring)⟩

/-- Presupuesto uniforme O(K⁻³) para los dos momentos. -/
theorem cotas_gamma_cinco_seis {K : ℕ} (hK : 10≤K) :
    |mediaGamma K (fun t => ((K:ℝ)/t-1)^5)|+
      mediaGamma K (fun t => ((K:ℝ)/t-1)^6)≤3000/(K:ℝ)^3 := by
  obtain ⟨h5,h6⟩ := momentos_gamma_cinco_seis (show 6≤K by omega)
  rw [h5,h6]
  let N := (K:ℝ)
  have hn : 10≤N := by dsimp [N]; exact_mod_cast hK
  have hn0 : 0<N := by linarith
  have hi (i : ℝ) (h : i≤5) : N/2 ≤ N-i := by linarith
  change |(40*N+96)/((N-1)*(N-2)*(N-3)*(N-4))| +
    (15*N^2+430*N+600)/((N-1)*(N-2)*(N-3)*(N-4)*(N-5)) ≤ 3000/N^3
  have h1 := hi 1 (by norm_num)
  have h2 := hi 2 (by norm_num)
  have h3 := hi 3 (by norm_num)
  have h4 := hi 4 (by norm_num)
  have h5' := hi 5 (by norm_num)
  have hp : 0<N/2 := by positivity
  have hp1 : 0<N-1 := hp.trans_le h1
  have hp2 : 0<N-2 := hp.trans_le h2
  have hp3 : 0<N-3 := hp.trans_le h3
  have hp4 : 0<N-4 := hp.trans_le h4
  have hp5 : 0<N-5 := hp.trans_le h5'
  rw [abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
  have hc5 : 40*N+96≤50*N := by linarith
  have hc6 : 15*N^2+430*N+600≤64*N^2 := by
    nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hn),sq_nonneg (N-10)]
  calc
    _ ≤ 50*N/((N/2)*(N/2)*(N/2)*(N/2)) +64*N^2/((N/2)*(N/2)*(N/2)*(N/2)*(N/2)) := by gcongr
    _ = 2848/N^3 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

end Erdos725.Articulo2
