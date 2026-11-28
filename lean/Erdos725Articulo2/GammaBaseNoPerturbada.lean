import Erdos725Articulo2.MediaGammaTaylorSeis
import Erdos725Articulo2.TaylorBaseGamma
import Erdos725Articulo2.LogWickFisico

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

private theorem aproximar_momentos {N : ℝ} (hN : 10≤N) :
    |1/(N-1)-1/N-1/N^2| ≤ 2/N^3 ∧
    |4/((N-1)*(N-2))-4/N^2| ≤ 48/N^3 ∧
    |3*(N+6)/((N-1)*(N-2)*(N-3))-3/N^2| ≤ 312/N^3 := by
  let x := N-10
  have hx : 0≤x := sub_nonneg.mpr hN
  rw [show N=x+10 by dsimp [x]; ring]
  rw [show x+10-1=x+9 by ring,show x+10-2=x+8 by ring,show x+10-3=x+7 by ring]
  have h7 : 0<x+7 := by positivity
  have h8 : 0<x+8 := by positivity
  have h9 : 0<x+9 := by positivity
  have h10 : 0<x+10 := by positivity
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    field_simp <;> rw [←sub_nonneg] <;> ring_nf <;> positivity

/-- Media de cualquier polinomio de grado cinco contra la ley gamma centrada. -/
theorem media_polinomio_gamma_cinco {K : ℕ} (hK : 10≤K) (a : ℕ→ℝ) {A : ℝ}
    (ha : ∀i, |a i|≤A) :
    |(∑ i ∈ range 6, a i*mediaGamma K (fun t => ((K:ℝ)/t-1)^i)) -a 0-a 2/K-
      (a 2+4*a 3+3*a 4)/(K:ℝ)^2| ≤ (3362*A)/(K:ℝ)^3 := by
  let N := (K:ℝ)
  let μ (i : ℕ) := mediaGamma K (fun t => (N/t-1)^i)
  have hn : 10≤N := by dsimp [N]; exact_mod_cast hK
  have hn0 : 0<N := by linarith
  have h0 : μ 0=1 := by
    simpa [μ,N,Nat.factorial_ne_zero] using momento_gamma K 0 (Nat.zero_le _)
  obtain ⟨h1,h2,h3,h4⟩ := momentos_gamma_centrados K (by omega)
  have h1' : μ 1=0 := by simpa only [μ,N,pow_one] using h1
  have h6pos : 0≤μ 6 := by
    have hh := (momentos_gamma_cinco_seis (show 6≤K by omega)).2
    change 0 ≤ mediaGamma K _
    rw [hh]
    change 0≤ (15*N^2+430*N+600)/((N-1)*(N-2)*(N-3)*(N-4)*(N-5))
    have p1 : 0<N-1 := by linarith
    have p2 : 0<N-2 := by linarith
    have p3 : 0<N-3 := by linarith
    have p4 : 0<N-4 := by linarith
    have p5 : 0<N-5 := by linarith
    positivity
  have hb5 : |μ 5|≤3000/N^3 :=
    (le_add_of_nonneg_right h6pos).trans (cotas_gamma_cinco_seis hK)
  obtain ⟨hb2,hb3,hb4⟩ := aproximar_momentos hn
  have ha' := (abs_nonneg _).trans (ha 0)
  have hbnd (i : ℕ) (v c : ℝ) (hv : |v|≤c/N^3) : |a i*v|≤c*A/N^3 := by
    rw [abs_mul]
    exact (mul_le_mul (ha i) hv (abs_nonneg _) ha').trans_eq (by ring)
  change |(∑ i ∈ range 6, a i*μ i)-a 0-a 2/N-(a 2+4*a 3+3*a 4)/N^2|≤_
  have hh2 : μ 2=1/(N-1) := h2
  have hh3 : μ 3=4/((N-1)*(N-2)) := h3
  have hh4 : μ 4=3*(N+6)/((N-1)*(N-2)*(N-3)) := h4
  rw [←hh2] at hb2
  rw [←hh3] at hb3
  rw [←hh4] at hb4
  let d₂ := a 2*(μ 2-1/N-1/N^2)
  let d₃ := a 3*(μ 3-4/N^2)
  let d₄ := a 4*(μ 4-3/N^2)
  let d₅ := a 5*μ 5
  have he : (∑ i ∈ range 6, a i*μ i)-a 0-a 2/N-(a 2+4*a 3+3*a 4)/N^2 =d₂+d₃+d₄+d₅ := by
    simp only [sum_range_succ,sum_range_zero,h0,h1',d₂,d₃,d₄,d₅]; ring
  rw [he]
  apply (abs_add_le ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)) le_rfl).trans
  exact (add_le_add (add_le_add (add_le_add (hbnd 2 _ _ hb2) (hbnd 3 _ _ hb3)) (hbnd 4 _ _ hb4))
    (hbnd 5 _ _ hb5)).trans_eq (by dsimp [N]; ring)

/-- Esperanza no perturbada restringida a la ventana, cuya integral sin corte
diverge en general para g positivo. -/
noncomputable def mediaBaseGamma (K : ℕ) (g δ : ℝ) : ℝ :=
  mediaGamma K (fun t => let u := (K:ℝ)/t-1
    if |u|≤δ then Real.exp (g*u+g*u^2/2) else 0)

/-- Logaritmo de la media gamma central de un desarrollo de Taylor normalizado
en cero, uniforme sobre todas las funciones con el mismo presupuesto. -/
theorem log_media_taylor_gamma {T δ : ℝ} (ht : 0≤T) (hδ : 0<δ) :
    ∃ k0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ K : ℕ, k0≤K → ∀ (f : ℝ→ℝ) (a : ℕ→ℝ), Measurable f →
      (∀ i, |a i|≤T) → a 0=1 →
      (∀ u, |u|≤δ → |f u-∑ i ∈ range 6, a i*u^i|≤2*T*u^6) →
      let y := mediaGamma K (fun t => if |(K:ℝ)/t-1|≤δ then f ((K:ℝ)/t-1) else 0)
      0<y ∧ |Real.log y-a 2/K-(a 2+4*a 3+3*a 4-(a 2)^2/2)/(K:ℝ)^2|≤C/(K:ℝ)^3 := by
  let E := 3000*(2*T+6*(2*T)*(1+1/δ)^6)+3362*T
  let B := 8*T
  have hb : 0≤B := by dsimp [B]; positivity
  have he : 0≤E := by dsimp [E]; positivity
  obtain ⟨k,hk⟩ := exists_nat_ge (2*(T+(B+E)))
  refine ⟨max 10 k,2*(T+(B+E))^3+E+(B+E)*(2*T+(B+E))/2,by positivity,?_⟩
  intro K hK f a hf ha h0 hrest
  have hn : 10≤K := by omega
  have hInt := media_taylor_seis hn f hf a
    (show 0≤2*T by positivity) hδ (fun i _ => (ha i).trans (by linarith)) hrest
  have hpoly := media_polinomio_gamma_cinco hn a ha
  rw [show a 0=1 from h0] at hpoly
  let y := mediaGamma K (fun t => if |(K:ℝ)/t-1|≤δ then f ((K:ℝ)/t-1) else 0)
  let b := a 2+4*a 3+3*a 4
  have hR : |y-1-a 2/K-b/(K:ℝ)^2|≤E/(K:ℝ)^3 := by
    let S := ∑ i ∈ range 6, a i*mediaGamma K (fun t => ((K:ℝ)/t-1)^i)
    have hh : y-1-a 2/K-b/(K:ℝ)^2=(y-S)+(S-1-a 2/K-b/(K:ℝ)^2) := by ring
    rw [hh]
    exact (abs_add_le ..).trans ((add_le_add hInt hpoly).trans_eq (by dsimp [E]; ring))
  have hbnd : |b|≤B := by
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) le_rfl).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<3)]
    dsimp only [B]
    linarith only [ha 2,ha 3,ha 4]
  exact log_media_orden_dos (by exact_mod_cast (show 1≤K by omega)) hb he
    (hk.trans (show (k:ℝ)≤K by exact_mod_cast (show k≤K by omega))) (ha 2) hbnd hR

/-- Cálculo de log A de la integral estática a segundo orden, uniformemente en g. -/
theorem log_media_base_gamma {M δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/2) :
    ∃ k0 : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ K : ℕ, k0≤K → ∀ g : ℝ, |g|≤M →
      0 < mediaBaseGamma K g δ ∧
      |Real.log (mediaBaseGamma K g δ)-(g+g^2)/(2*K)-
        (g/2+11*g^2/4+7*g^3/6)/(K:ℝ)^2| ≤ C/(K:ℝ)^3 := by
  obtain ⟨k,C,hC,hT⟩ := log_media_taylor_gamma (Real.exp_pos (3*M/2)).le hδ
  refine ⟨k,C,hC,?_⟩
  intro K hK g hg
  obtain ⟨ha,hrest⟩ := taylor_base_gamma hg
  obtain ⟨h0,_,h2,h3,h4⟩ := coeficientes_base_gamma g
  have h := hT K hK (fun u => Real.exp (g*u+g*u^2/2)) _ (by fun_prop) ha h0
    (fun u hu => hrest u (hu.trans hδ'))
  refine ⟨h.1,?_⟩
  have he := h.2
  change |Real.log (mediaBaseGamma K g δ)-coefBaseGamma g 2/K-
    (coefBaseGamma g 2+4*coefBaseGamma g 3+3*coefBaseGamma g 4-(coefBaseGamma g 2)^2/2)/(K:ℝ)^2|≤_ at he
  rw [h2,h3,h4] at he
  convert he using 2
  ring

end Erdos725.Articulo2
