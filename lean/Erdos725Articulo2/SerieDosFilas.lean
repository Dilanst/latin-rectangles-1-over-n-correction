import Erdos725Articulo2.Enunciados
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Topology Erdos725.Articulo1

namespace Erdos725.Articulo2

private noncomputable def pD (t : ℝ) := 1/4+5*t/4+179*t^2/48+51*t^3/8
private noncomputable def y2D (t u : ℝ) := 1+6*t+21*t^2+42*t^3+u*t^4
private noncomputable def y3D (t u : ℝ) := 1+15*t+u*t^2
private noncomputable def denD (s : Fin 9 → ℝ) :=
  let t := s 0
  y2D t (s 1)*((1+t+3*t^2/4)/4+s 5*t^4)+
    t^2*y3D t (s 2)*((1+3*t/2)/6+s 6*t^2)+s 8*t^4
private noncomputable def restoD (s : Fin 9 → ℝ) :=
  let t := s 0
  (-291:ℝ)/16-63*t/8+s 1*(1/4-t/4-3*t^2/16)+s 2*(1/6-t/4)+
    y2D t (s 1)*(s 3-s 5)+y3D t (s 2)*(s 4-s 6)+s 7 - s 8 - pD t*denD s

private theorem identidad_serie_D (s : Fin 9 → ℝ) :
    let t := s 0
    let a := 1+t^4*y2D t (s 1)*(1/2+s 3*t^4)+t^6*y3D t (s 2)*(1/3+s 4*t^2)+s 7*t^8
    let b := 1+t^4*denD s
    a-b-b*t^4*pD t = t^8*restoD s := by
  dsimp [denD, restoD, pD, y2D, y3D]
  ring

private theorem cota_polinomios_D (K : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ s : Fin 9 → ℝ, (∀ i, |s i| ≤ K) → |denD s| ≤ C ∧ |restoD s| ≤ C := by
  have hc : Continuous denD := by unfold denD y2D y3D; fun_prop
  have hr : Continuous restoD := by unfold restoD pD y2D y3D; fun_prop
  let lo : Fin 9 → ℝ := fun _ => -K
  let hi : Fin 9 → ℝ := fun _ => K
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=lo) (b:=hi)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=lo) (b:=hi)).exists_bound_of_continuousOn hr.continuousOn
  refine ⟨max 1 (max C D), le_max_left _ _, ?_⟩
  intro s hs
  have hm : s ∈ Set.Icc lo hi := ⟨fun i => (abs_le.mp (hs i)).1, fun i => (abs_le.mp (hs i)).2⟩
  exact ⟨(hC s hm).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hD s hm).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private theorem extrae_D {x z N C : ℝ} (hn : 0 < N) (p : ℕ)
    (h : |x-z| ≤ C/N^p) : ∃ e : ℝ, |e| ≤ C ∧ x = z+e*(1/N)^p := by
  refine ⟨(x-z)*N^p, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (pow_pos hn _)]
    exact (le_div_iff₀ (pow_pos hn _)).mp h
  · rw [mul_assoc, ← mul_pow, mul_one_div_cancel hn.ne', one_pow, mul_one]; ring

set_option maxHeartbeats 800000 in
theorem conclusion_D_de_medias (hQ : ∀ n ≥ 3, Q 2 1 n = mediaFilas n 1 / mediaFilas n (1/2))
    (hP : HipPesos21) (hM : HipMedias21) (hC : HipCiclos21) : TeoremaD := by
  obtain ⟨n₁,C₁,h₁,P⟩ := hP
  obtain ⟨n₂,C₂,h₂,M⟩ := hM
  obtain ⟨n₃,C₃,h₃,H⟩ := hC
  let K := 1+C₁+C₂+C₃
  obtain ⟨D,hD,hB⟩ := cota_polinomios_D K
  obtain ⟨N,hN⟩ := exists_nat_ge (2*D)
  refine ⟨max 3 (max N (max n₁ (max n₂ n₃))),2*D,by linarith,?_⟩
  intro n hn
  have hn3 : 3 ≤ n := by omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have ht := one_div_pos.mpr hn0
  let t := 1/(n:ℝ)
  have ht1 : t ≤ 1 := (div_le_one hn0).mpr hn'
  have hD2 : 2*D ≤ (n:ℝ) := hN.trans (by exact_mod_cast (show N ≤ n by omega))
  obtain ⟨p₂,p₃⟩ := P n (by omega)
  obtain ⟨a₂,a₃,b₂,b₃⟩ := H n (by omega)
  obtain ⟨u,hu,eu⟩ := extrae_D hn0 4 p₂
  obtain ⟨v,hv,ev⟩ := extrae_D hn0 2 p₃
  have p2 : yCiclos n 2 = t^4*y2D t u := by
    dsimp [y2D,t]; field_simp at eu ⊢; linarith
  have p3 : yCiclos n 3 = t^6*y3D t v := by
    dsimp [y3D,t]; field_simp at ev ⊢; linarith
  obtain ⟨a,ha,ea⟩ := extrae_D hn0 4 a₂
  obtain ⟨b,hb,eb⟩ := extrae_D hn0 2 a₃
  obtain ⟨f,hf,ef⟩ := extrae_D hn0 4 b₂
  obtain ⟨g,hg,eg⟩ := extrae_D hn0 2 b₃
  obtain ⟨z,hz,ez⟩ := extrae_D hn0 8 (M n (by omega) 1 (Or.inl rfl))
  obtain ⟨w,hw,ew⟩ := extrae_D hn0 8 (M n (by omega) (1/2) (Or.inr rfl))
  let s : Fin 9 → ℝ := ![t,u,v,a,b,f,g,z,w]
  have hs : ∀ i, |s i| ≤ K := by
    intro i
    have hat : |t| ≤ 1 := (abs_of_pos ht).trans_le ht1
    fin_cases i <;> simp [s, Matrix.cons_val, K] <;> linarith
  obtain ⟨hden,hrest⟩ := hB s hs
  let A := mediaFilas n 1 / pesoCiclos n
  let B := mediaFilas n (1/2) / pesoCiclos n
  have hident := identidad_serie_D s
  have hA : A = 1+t^4*y2D t u*(1/2+a*t^4)+t^6*y3D t v*(1/3+b*t^2)+z*t^8 := by
    dsimp [A]; rw [ez, p2, p3, ea, eb]
  have hB' : B = 1+t^4*denD s := by
    dsimp [B]; rw [ew, p2, p3, ef, eg]
    simp [denD,s,Matrix.cons_val,t]; ring
  have htd : t^4*|denD s| ≤ 1/2 := calc
    _ ≤ t*D := mul_le_mul (show t^4 ≤ t by calc
      t^4 = t^3*t := by ring
      _ ≤ 1*t := mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht1) ht.le
      _ = t := one_mul _) hden (abs_nonneg _) (by linarith)
    _ ≤ _ := by dsimp [t]; rw [one_div_mul_eq_div, div_le_iff₀ hn0]; linarith
  have hBp : 1/2 ≤ B := by
    rw [hB']; linarith [mul_le_mul_of_nonneg_left (neg_abs_le (denD s)) (pow_nonneg ht.le 4)]
  have hBn : 0 < B := by linarith
  have hZ : pesoCiclos n ≠ 0 := by intro h; simp [B,h] at hBn
  have hhQ : Q 2 1 n = A/B := by rw [hQ n hn3]; dsimp [A,B]; field_simp
  have hAB : A-B-B*t^4*pD t = t^8*restoD s := by
    simpa only [hA,hB',s,Matrix.cons_val_zero,Matrix.cons_val_succ] using hident
  have hDz : |A-B-B*t^4*pD t| ≤ t^8*D := by rw [hAB,abs_mul,abs_of_pos (pow_pos ht _)]; gcongr
  have hquot : (n:ℝ)^4*(Q 2 1 n-1)-pD t = (A-B-B*t^4*pD t)*(n:ℝ)^4/B := by
    rw [hhQ]; dsimp [t]; field_simp [hBn.ne']
  have hgoal : |(n:ℝ)^4*(Q 2 1 n-1)-pD t| ≤ 2*D/(n:ℝ)^4 := by
    rw [hquot,abs_div,abs_of_pos hBn,abs_mul,abs_of_pos (pow_pos hn0 _),div_le_div_iff₀ hBn (pow_pos hn0 4)]
    calc
      _ ≤ t^8*D*(n:ℝ)^4*(n:ℝ)^4 := by gcongr
      _ = D := by dsimp [t]; field_simp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hBp (by linarith : 0≤2*D)]
  convert hgoal using 2; dsimp [pD,t]; ring

end Erdos725.Articulo2
