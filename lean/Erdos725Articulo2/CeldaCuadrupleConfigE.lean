import Erdos725Articulo2.CuatroMarcasPuntosE
import Erdos725Articulo2.EtiquetasConfiguracionE

open Finset

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem relativa_simple_cuatroE (g : Fin m→Fin n) {A : ℕ} (hg : ∀ v, (univ.filter fun x => g x=v).card ≤ A)
    (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) (hm : 8 ≤ m) (hc : S.card=4) (hs : marcasSimplesE g S ρ)
    {δ : ℝ} (hδ : 0<δ) (hlibre : δ ≤ proporcion (muestrasSimplesEtiquetasE g) univ) :
    |(m:ℝ)^4*proporcion (permutacionesPrescritas S ρ) (muestrasSimplesEtiquetasE g)-1| ≤
      (120+512*(A:ℝ)*(A+1)/δ)/m := by
  let P := permutacionesPrescritas S ρ
  let T := muestrasSimplesEtiquetasE g
  let b := mediaSimpleMarcadaE g S ρ
  let p := proporcion T univ
  let q := (m:ℝ)^4*proporcion P univ
  have h0 : mediaSimpleMarcadaE g ∅ ρ=p := by
    rw [probabilidad_simple_condicionadaE]; simp [permutacionesPrescritas,p,T]
  have hpp : 0<p := hδ.trans_le hlibre
  have hm8 : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0<(m:ℝ) := by linarith
  have h4 : 0<(m:ℝ)-4 := by linarith
  have hT : 0<T.card := by
    by_contra! h
    have hT0 : T.card=0 := by omega
    change 0<proporcion T univ at hpp
    simp [proporcion,hT0] at hpp
  have hP : 0<P.card := card_pos.mpr ⟨ρ,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  have heq : proporcion P T=proporcion P univ*b/p := by
    dsimp only [b,p]; rw [probabilidad_simple_condicionadaE]
    simp only [proporcion,inter_univ]
    exact condicion_finita univ P T (subset_univ _) (subset_univ _) hP hT
  obtain ⟨h1,h2,h3⟩ := masa_inicial_cuatro_puntosE S ρ hc hm
  change 1 ≤ q at h1; change q ≤ 16 at h2; change |q-1| ≤ _ at h3
  have hx := cuatro_pasos_simplesE g hg S ρ (by omega) hc.le hs
  rw [hc,Nat.cast_ofNat,h0,Nat.cast_sub (by omega : 4 ≤ m),Nat.cast_ofNat] at hx
  let U := (A:ℝ)*(A+1)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hbp : |b-p| ≤ 32*U/m := hx.trans (by
    rw [show 4*(4*((A:ℝ)*(((A:ℝ)+1)/((m:ℝ)-4))))=16*U/((m:ℝ)-4) by dsimp only [U]; ring,
      div_le_div_iff₀ h4 hm0]
    nlinarith only [mul_le_mul_of_nonneg_right hm8 hU])
  have hratio : |q/p| ≤ 16/δ := by
    rw [abs_of_nonneg (div_nonneg (by linarith) hpp.le)]
    exact div_le_div₀ (by norm_num) h2 hδ hlibre
  change |(m:ℝ)^4*proporcion P T-1| ≤ _
  rw [heq,show (m:ℝ)^4*(proporcion P univ*b/p)-1=(q-1)+(q/p)*(b-p) by dsimp only [q]; field_simp; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact (add_le_add h3 (mul_le_mul hratio hbp (abs_nonneg _) (by positivity))).trans_eq (by dsimp [U]; field_simp; ring)

theorem cuatro_config_etiquetasE (hO : HipONeilSimpleE) (a : ℕ) (ha : 2 ≤ a) :
    ∃ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, N ≤ n → ∀ (S : Finset (Fin (n*a))) (ρ : Equiv.Perm (Fin (n*a))),
      S.card=4 → marcasSimplesE (grupoPuntoE n a) S ρ →
      |((n:ℝ)*a)^4*proporcion (permutacionesPrescritas S ρ) (muestrasSimplesEtiquetasE (grupoPuntoE n a))-1| ≤ K/n := by
  obtain ⟨δ,hδ,N,hN⟩ := hO a ha
  let K := 120+512*(a:ℝ)*(a+1)/δ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨N+8,K,hK,?_⟩
  intro n hn S ρ h4 hc
  have hm : 8 ≤ n*a := (show 8 ≤ n by omega).trans (Nat.le_mul_of_pos_right n (by omega))
  have ht := proporcion_equivE (etiquetaConfigE n a) (configuracionesSimplesE a n) univ
    (muestrasSimplesEtiquetasE (grupoPuntoE n a)) univ
    (fun x => by simpa only [configuracionesSimplesE,muestrasSimplesEtiquetasE,mem_filter,mem_univ,true_and] using (simple_bajo_etiquetaE x).symm)
    (fun _ => by simp)
  have h := relativa_simple_cuatroE (grupoPuntoE n a) (A:=a) (fun y => (card_grupo_puntoE y).le) S ρ hm h4 hc hδ ((hN n (by omega)).trans_eq ht)
  rw [Nat.cast_mul] at h
  exact h.trans (div_le_div_of_nonneg_left hK (by exact_mod_cast (show 0<n by omega))
    (by exact_mod_cast Nat.le_mul_of_pos_right n (by omega : 0<a)))

end Erdos725.Articulo2
