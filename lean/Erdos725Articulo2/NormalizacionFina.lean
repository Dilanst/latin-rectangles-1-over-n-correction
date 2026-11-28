import Erdos725Articulo2.SumasLineales
import Erdos725Articulo1.Normalizaciones

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

noncomputable def alphaUno (x : ℝ) : ℝ := 1/(4*(1-x)^2)-1/(12*(1-x)^3)-1/12

theorem alphaUno_add_psiUno {x : ℝ} (hx : x<1) : alphaUno x+psiUno x=1/12 := by
  unfold alphaUno psiUno gg
  field_simp [(sub_pos.mpr hx).ne']
  ring

private theorem suma_potencias_tres (n : ℕ) :
    (∑ r ∈ range n, (r:ℝ))=n*((n:ℝ)-1)/2 ∧
    (∑ r ∈ range n, (r:ℝ)^2)=n*((n:ℝ)-1)*(2*n-1)/6 ∧
    (∑ r ∈ range n, (r:ℝ)^3)=(n*((n:ℝ)-1)/2)^2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [sum_range_succ,ih.1,ih.2.1,ih.2.2,Nat.cast_succ]
    exact ⟨by ring,by ring,by ring⟩

private theorem resto_log_cuarto {x : ℝ} (h0 : 0≤x) (h1 : x≤1/2) :
    |Real.log (1-x)+x+x^2/2+x^3/3| ≤ 2*x^4 := by
  have h := Real.abs_log_sub_add_sum_range_le (x:=x) (by rw [abs_of_nonneg h0]; linarith) 3
  norm_num [sum_range_succ,abs_of_nonneg h0] at h
  have hh : x^4/(1-x) ≤ 2*x^4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_nonneg h0 4) (show 0≤1-2*x by linarith)]
  convert h.trans hh using 2
  ring

noncomputable def aporteEscala (n i : ℕ) : ℝ :=
  (∑ r ∈ range n, Real.log (1-(r:ℝ)/(n*((n:ℝ)-i))))+
    n/(2*((n:ℝ)-i))-1/2-((n:ℝ)-1)/2*Real.log (1-1/(n:ℝ))

theorem escala_suma_exacta (n k : ℕ) (hn : 2≤n) (hk : k≤n) :
    Real.log (Atilde k n/Rprima k n)=∑ i ∈ range k, aporteEscala n i := by
  have har : (∑ i ∈ range k, (n:ℝ)/(2*((n:ℝ)-i)))=
      n*((harmonic n:ℝ)-(harmonic (n-k):ℝ))/2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hd : (n:ℝ)-k ≠ 0 := (sub_pos.mpr (by exact_mod_cast (show k<n by omega))).ne'
      have hs : n-k=n-(k+1)+1 := by omega
      have hh : (harmonic (n-k):ℝ)=(harmonic (n-(k+1)):ℝ)+((n:ℝ)-k)⁻¹ := by
        conv_lhs => rw [hs,harmonic_succ]
        push_cast
        rw [Nat.cast_sub (by omega : k+1≤n)]
        push_cast
        ring_nf
      rw [sum_range_succ,ih (by omega),hh]
      field_simp
      ring
  rw [log_Atilde_div_Rprima n k hn hk]
  simp only [aporteEscala,sum_sub_distrib,sum_add_distrib,har,sum_const,card_range,nsmul_eq_mul]
  ring

private theorem resto_suma_log (n : ℕ) (N q : ℝ) (hN : N=n) (hpos : 0<N) (hq : 0≤q)
    (hqn : q/N≤1/2) :
    let t := 1/N
    |(∑ r ∈ range n, Real.log (1-(r:ℝ)*q/N^2)) + q*(1-t)/2+
      q^2*t*(1-t)*(2-t)/12+q^3*t^2*(1-t)^2/12| ≤ 2*q^4/N^3 := by
  let z := fun r : ℕ => (r:ℝ)*(q/N^2)
  have hz (r : ℕ) (hr : r∈range n) : z r ≤ q/N := by
    have hR : (r:ℝ) ≤ N := by rw [hN]; exact_mod_cast (mem_range.mp hr).le
    calc
      _ ≤ N*(q/N^2) := mul_le_mul_of_nonneg_right hR (by positivity)
      _ = _ := by field_simp
  have hh := suma_potencias_tres n
  rw [← hN] at hh
  have h1 : ∑ r ∈ range n, z r = q*(1-1/N)/2 := by
    simp only [z,← sum_mul,hh.1]; field_simp
  have h2 : ∑ r ∈ range n, z r^2/2 = q^2*(1/N)*(1-1/N)*(2-1/N)/12 := by
    simp only [z,mul_pow,← sum_div,← sum_mul,hh.2.1]; field_simp; ring
  have h3 : ∑ r ∈ range n, z r^3/3 = q^3*(1/N)^2*(1-1/N)^2/12 := by
    simp only [z,mul_pow,← sum_div,← sum_mul,hh.2.2]; field_simp; ring
  have hsum : ∀ r : ℕ, (r:ℝ)*q/N^2=z r := fun r => by dsimp [z]; ring
  dsimp only
  rw [← h1,← h2,← h3]
  simp only [hsum,← sum_add_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _r ∈ range n, 2*(q/N)^4 := by
      refine sum_le_sum (fun r hr => ?_)
      have hz0 : 0≤z r := by dsimp [z]; positivity
      exact (resto_log_cuarto hz0 ((hz r hr).trans hqn)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 (hz r hr) 4) (by norm_num))
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,← hN]; field_simp

theorem escala_error_fila (n i : ℕ) (hn : 2 ≤ n) (hi : i+2 ≤ n)
    {M : ℝ} (hM : 1 ≤ M) (hc : (n:ℝ) ≤ M*((n:ℝ)-i)) :
    |aporteEscala n i-alpha ((i:ℝ)/n)/n-alphaUno ((i:ℝ)/n)/(n:ℝ)^2| ≤
      (2*M^4+M^3+M^2+2)/(n:ℝ)^3 := by
  let N := (n:ℝ)
  let d := N-i
  let q := N/d
  let t := 1/N
  have hN : 2≤N := by dsimp [N]; exact_mod_cast hn
  have hn0 : 0<N := by linarith
  have hd2 : 2≤d := by
    have hreal : (i:ℝ)+2 ≤ n := by exact_mod_cast hi
    dsimp [d,N]; linarith
  have hd : 0<d := by linarith
  have hq0 : 0≤q := div_nonneg hn0.le hd.le
  have hqM : q≤M := (div_le_iff₀ hd).mpr hc
  have hqn : q/N≤1/2 := by dsimp [q]; rw [div_div,div_le_iff₀ (mul_pos hd hn0)]; nlinarith
  have ht : 0≤t := by dsimp [t]; positivity
  have ht' : t≤1/2 := (div_le_iff₀ hn0).mpr (by linarith)
  have hsub : 1-(i:ℝ)/N = d/N := by dsimp [d]; field_simp
  let V := ∑ r ∈ range n, Real.log (1-(r:ℝ)/(N*d))
  let B := V+q*(1-t)/2+q^2*t*(1-t)*(2-t)/12+q^3*t^2*(1-t)^2/12
  let E := Real.log (1-t)+t+t^2/2+t^3/3
  have hB : |B| ≤ 2*q^4/N^3 := by
    have hraw := resto_suma_log n N q rfl hn0 hq0 hqn
    change |V+_+_+_|≤_
    have hz (r : ℕ) : (r:ℝ)*q/N^2=r/(N*d) := by dsimp [q]; field_simp
    simpa only [hz,V,t] using hraw
  have hE := resto_log_cuarto ht ht'
  have hE' : |(N-1)/2*E| ≤ t^3 := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0≤(N-1)/2)]
    calc
      _ ≤ (N/2)*(2*t^4) := mul_le_mul (by linarith) hE (abs_nonneg _) (by positivity)
      _ = _ := by dsimp [t]; field_simp
  let P := -q^2/12+q^3*(2-t)/12-1/6
  have hP : |P| ≤ M^3+M^2+1 := by
    dsimp [P]
    have h2 := pow_le_pow_left₀ hq0 hqM 2
    have h3 := pow_le_pow_left₀ hq0 hqM 3
    have hu : q^3*(2-t) ≤ M^3*2 := mul_le_mul h3 (by linarith) (by linarith) (by positivity)
    have hl : 0≤q^3*(2-t) := mul_nonneg (pow_nonneg hq0 3) (by linarith)
    exact abs_le.mpr ⟨by nlinarith [pow_nonneg (by linarith : 0≤M) 3,sq_nonneg M],
      by nlinarith [sq_nonneg M,sq_nonneg q]⟩
  have heq : aporteEscala n i-alpha ((i:ℝ)/n)/n-alphaUno ((i:ℝ)/n)/(n:ℝ)^2 =
      B-(N-1)/2*E+t^3*P := by
    change V+N/(2*d)-1/2-(N-1)/2*Real.log (1-t)-alpha ((i:ℝ)/N)/N-alphaUno ((i:ℝ)/N)/N^2=_
    unfold alpha alphaUno
    rw [hsub]
    dsimp only [B,E,P,q,t]
    field_simp
    ring
  rw [heq]
  have h4 := pow_le_pow_left₀ hq0 hqM 4
  calc
    _ ≤ |B|+|(N-1)/2*E|+|t^3*P| :=
      (abs_add_le ..).trans (add_le_add (abs_sub ..) le_rfl)
    _ ≤ 2*M^4/N^3+t^3+t^3*(M^3+M^2+1) := by
      rw [abs_mul (t^3),abs_of_nonneg (pow_nonneg ht 3)]
      gcongr
      exact hB.trans (by gcongr)
    _ = _ := by dsimp [t,N]; ring

end Erdos725.Articulo2
