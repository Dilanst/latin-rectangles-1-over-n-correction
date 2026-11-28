import Erdos725Articulo2.CambioCentrado
import Erdos725Articulo2.TercerMomentoF2

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

private theorem codigo_uno_F2 {n : ℕ} (σ : Fin 1 → Equiv.Perm (Fin n)) (i j : Fin n) (h : i≠j) :
    Codigo σ i j = 0 := by
  simp [Codigo, Simbolos, h]

theorem producto_uno_F2 {n : ℕ} (hn : 1≤n) (i j k : Fin n) (hij : i≠j) (hjk : j≠k) (hik : i≠k) :
    |mediaLat 1 n (fun R => productoCiclicoF2 R i j k)| ≤ n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hi : |(1:ℝ)/n| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact (div_le_one (by linarith)).mpr hn'
  simp only [productoCiclicoF2,codigoCentradoF2,codigo_uno_F2 _ _ _ hij,codigo_uno_F2 _ _ _ hjk,
    codigo_uno_F2 _ _ _ hik.symm,Nat.cast_zero,Nat.cast_one,one_pow,zero_sub]
  rw [media_subtipo]
  change |mediaRect (fun _ : Rect 1 n => _)| ≤ _
  rw [mediaRect_constF2 hn,abs_mul,abs_mul,abs_neg]
  exact (calc
    _ ≤ (1:ℝ)*1*1 := by gcongr
    _ ≤ _ := by linarith)

theorem traza_cubica_uniforme_F2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ, N ≤ n → 1 ≤ m → (m : ℝ) ≤ c*n →
      |mediaLat m n (fun R => (((Centrada R)ᵀ*Centrada R)^3).trace)| ≤ C/(n:ℝ)^2 := by
  obtain ⟨N,C,hC,htr⟩ := tercer_momento_Zbar_F2 hc0 hc
  let M := 1/(1-c)
  have hM : 0≤M := (one_div_pos.mpr (sub_pos.mpr hc)).le
  refine ⟨max 3 N,M^3+9*M^5+(C+10)*M^6,by positivity,?_⟩
  intro n m hn hm hmn
  have hn3 : 3≤n := (le_max_left _ _).trans hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hsmall : c*(n:ℝ) < n := by simpa using mul_lt_mul_of_pos_right hc hn'
  have hmn' : m<n := by exact_mod_cast hmn.trans_lt hsmall
  have hd : (n:ℝ) ≤ M*((n:ℝ)-m) := by
    dsimp [M]; rw [one_div,← div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hc)]; linarith
  let I : Fin n := ⟨0,by omega⟩
  let J : Fin n := ⟨1,by omega⟩
  let K : Fin n := ⟨2,by omega⟩
  have hij : I ≠ J := by intro h; have ht := congrArg Fin.val h; norm_num [I,J] at ht
  have hik : I ≠ K := by intro h; have ht := congrArg Fin.val h; norm_num [I,K] at ht
  have hjk : J ≠ K := by intro h; have ht := congrArg Fin.val h; norm_num [J,K] at ht
  apply cota_media_traza_gram_cubica hm hmn' I J K hij hik hjk hM (by linarith) hd
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  by_cases ht : t=0
  · subst t
    exact (producto_uno_F2 (by omega) I J K hij hjk hik).trans (by nlinarith)
  · apply cota_producto_de_reposicion (by omega) hmn' I J K hij hjk hik
    exact htr n t ((le_max_right _ _).trans hn) (by omega) (by exact_mod_cast hmn) I J K hij hjk hik

end Erdos725.Articulo2
