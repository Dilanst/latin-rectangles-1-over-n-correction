import Erdos725Articulo2.PasoSimplicidadE
import Erdos725Articulo2.Prescripciones

open Finset

namespace Erdos725.Articulo2

variable {m n : ℕ}

theorem cuatro_pasos_simplesE (g : Fin m→Fin n) {A : ℕ} (hg : ∀ v, (univ.filter fun x => g x=v).card ≤ A)
    (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) (hm : 4 < m) (hc : S.card ≤ 4) (hcomp : marcasSimplesE g S ρ) :
    |mediaSimpleMarcadaE g S ρ-mediaSimpleMarcadaE g ∅ ρ| ≤ (S.card:ℝ)*(4*((A:ℝ)*(((A:ℝ)+1)/((m-4:ℕ):ℝ)))) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
    have h := paso_simple_configE g hg S ρ hu hm hc hcomp
    have hh := ih ((card_le_card (subset_insert _ _)).trans hc)
      (fun x hx y hy hxy hg' => hcomp x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy hg')
    rw [abs_sub_comm] at h
    exact (abs_sub_le _ (mediaSimpleMarcadaE g S ρ) _).trans ((add_le_add h hh).trans_eq (by rw [card_insert_of_notMem hu,Nat.cast_succ]; ring))

theorem card_perm_prescritaE (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) :
    (permutacionesPrescritas S ρ).card=(m-S.card).factorial := by
  induction S using Finset.induction_on with
  | empty => simp [permutacionesPrescritas,Fintype.card_perm]
  | @insert u S hu ih =>
    have h := Fintype.card_congr (separarPasoE S ρ hu)
    change Fintype.card ↥(permutacionesPrescritas S ρ)=_ at h
    simp only [Fintype.card_prod,PermMarcadaE,Fintype.card_coe,OrigenLibreE,card_compl,Fintype.card_fin] at h
    have hs : S.card < m := by simpa using Finset.card_lt_univ_of_notMem hu
    have he : m-S.card=(m-(S.card+1))+1 := by omega
    rw [card_insert_of_notMem hu]
    apply Nat.eq_of_mul_eq_mul_right (show 0 < m-S.card by omega)
    rw [←h,ih]
    conv_lhs => rw [he,Nat.factorial_succ]
    rw [←he,mul_comm]

noncomputable def muestrasSimplesEtiquetasE (g : Fin m→Fin n) : Finset (Equiv.Perm (Fin m)) := by
  classical exact univ.filter (simpleParticionE g)

theorem probabilidad_simple_condicionadaE (g : Fin m→Fin n) (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) :
    mediaSimpleMarcadaE g S ρ=proporcion (muestrasSimplesEtiquetasE g) (permutacionesPrescritas S ρ) := by
  classical
  let P := permutacionesPrescritas S ρ
  rw [mediaSimpleMarcadaE,promedioFinE,Fintype.card_coe]
  change (∑ π∈P.attach, (if simpleParticionE g π.val then (1:ℝ) else 0))/(P.card:ℝ)=_
  rw [Finset.sum_attach P (fun π => if simpleParticionE g π then (1:ℝ) else 0),sum_boole]
  unfold proporcion
  have he : P.filter (simpleParticionE g)=muestrasSimplesEtiquetasE g ∩ P := by
    ext π; simp [muestrasSimplesEtiquetasE,P,and_comm]
  rw [he]

theorem masa_inicial_cuatro_puntosE (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)) (h4 : S.card=4) (hm : 8 ≤ m) :
    let q := (m:ℝ)^4*proporcion (permutacionesPrescritas S ρ) univ
    1 ≤ q ∧ q ≤ 16 ∧ |q-1| ≤ 120/(m:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ m by omega)
  intro q
  have hk4 : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  have hk0 : 0<(k:ℝ) := by linarith
  let M := 4+(k:ℝ)
  have hM : 0<M := by dsimp [M]; positivity
  let d := ((k:ℝ)+1)*(k+2)*(k+3)*(k+4)
  have hd : 0<d := by dsimp [d]; positivity
  have hrepr : q=M^4/d := by
    dsimp only [q,proporcion]; rw [inter_univ,card_perm_prescritaE,h4,card_univ,Fintype.card_perm,Fintype.card_fin]
    rw [show 4+k-4=k by omega,show 4+k=k+4 by omega]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    dsimp [M,d]; have hf : 0<(k.factorial:ℝ) := by positivity
    field_simp; ring
  have hi : d ≤ M^4 := by dsimp [d,M]; nlinarith only [hk0,mul_pos hk0 hk0,pow_pos hk0 3]
  have hlow : (k:ℝ)^4 ≤ d := by dsimp [d]; nlinarith only [hk0,mul_pos hk0 hk0,pow_pos hk0 3]
  let x := M/k
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : 1 ≤ x := (le_div_iff₀ hk0).mpr (by dsimp only [M]; linarith)
  have hx2 : x ≤ 2 := (div_le_iff₀ hk0).mpr (by dsimp only [M]; linarith)
  have hq1 : 1 ≤ q := by rw [hrepr,le_div_iff₀ hd,one_mul]; exact hi
  have hq2 : q ≤ x^4 := by rw [hrepr]; dsimp [x]; rw [div_pow]; exact div_le_div_of_nonneg_left (by positivity) (pow_pos hk0 4) hlow
  have hs : x^3+x^2+x+1 ≤ 15 := by linarith only [pow_le_pow_left₀ hx hx2 3,pow_le_pow_left₀ hx hx2 2,hx2]
  have he : x-1 ≤ 8/M := by dsimp only [x]; rw [div_sub_one hk0.ne',div_le_div_iff₀ hk0 hM]; dsimp only [M]; linarith
  refine ⟨hq1,hq2.trans ((pow_le_pow_left₀ hx hx2 4).trans_eq (by norm_num)),?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hq1),Nat.cast_add,Nat.cast_ofNat]
  change q-1 ≤ 120/M
  exact (sub_le_sub_right hq2 1).trans ((show x^4-1=(x-1)*(x^3+x^2+x+1) by ring).le.trans
    ((mul_le_mul he hs (by positivity) (by positivity)).trans_eq (by ring)))

end Erdos725.Articulo2
