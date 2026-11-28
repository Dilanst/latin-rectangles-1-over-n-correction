import Erdos725Articulo2.MarcasLatinasCuatroE

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

variable {a n : ℕ}

theorem muestra_vaciaE (ρ : Fin a→Equiv.Perm (Fin n)) : muestraMarcadaE ∅ ρ=univ := by
  ext R; simp [muestraMarcadaE,columnasMarcadasE]

theorem masa_latina_libreE (ρ : Fin a→Equiv.Perm (Fin n)) :
    leyLatinaMarcadaE (fun _ => ∅) ρ=(L a n:ℝ)/(n.factorial:ℝ)^a := by
  have he : columnasMarcadasE (∅ : Finset (Fin a×Fin n))=fun _ => ∅ := by funext i; simp [columnasMarcadasE]
  rw [←he,proporcion_latina_condicionadaE,muestra_vaciaE,proporcion,inter_univ,card_univ]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_perm,Nat.cast_pow]
  rfl

private theorem card_muestra (P : Finset (Fin a×Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) :
    (muestraMarcadaE P ρ).card=Fintype.card (FamiliaMarcadaE (columnasMarcadasE P) ρ) := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (familia_equiv_muestraE P ρ)).symm

theorem insertar_card_muestraE (P : Finset (Fin a×Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) (r : Fin a) (u : Fin n) (hu : (r,u)∉P) :
    (muestraMarcadaE P ρ).card=(muestraMarcadaE (insert (r,u) P) ρ).card*(n-(columnasMarcadasE P r).card) := by
  have h := Fintype.card_congr (separarFamiliaE (columnasMarcadasE P) ρ r (u:=u) (fun hx => hu (mem_filter.mp hx).2))
  simpa only [Fintype.card_prod,card_origen_libreE,←columna_insertarE,←card_muestra] using h

noncomputable def masaMarcasE (P : Finset (Fin a×Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) :=
  proporcion (muestraMarcadaE P ρ) univ

theorem insertar_masa_marcasE (P : Finset (Fin a×Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) (r : Fin a) (u : Fin n) (hu : (r,u)∉P) :
    masaMarcasE P ρ=masaMarcasE (insert (r,u) P) ρ*((n-(columnasMarcadasE P r).card:ℕ):ℝ) := by
  unfold masaMarcasE proporcion
  simp only [inter_univ]
  rw [insertar_card_muestraE P ρ r u hu,Nat.cast_mul,mul_div_right_comm]

/-- Probabilidad sin condicionamiento de una prescripción cualquiera de hasta cuatro celdas. -/
theorem cotas_masa_marcasE (P : Finset (Fin a×Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) (hn : 4<n) (hcard : P.card ≤ 4) :
    (1/(n:ℝ))^P.card ≤ masaMarcasE P ρ ∧ masaMarcasE P ρ ≤ (1/((n-4:ℕ):ℝ))^P.card := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn4 : 0<((n-4:ℕ):ℝ) := by exact_mod_cast (show 0<n-4 by omega)
  induction P using Finset.induction_on with
  | empty =>
    simp [masaMarcasE,muestra_vaciaE,proporcion]
  | @insert p P hp ih =>
    obtain ⟨r,u⟩ := p
    have hP := (card_le_card (subset_insert (r,u) P)).trans hcard
    obtain ⟨h1,h2⟩ := ih hP
    let d : ℝ := (n-(columnasMarcadasE P r).card:ℕ)
    have h : (columnasMarcadasE P r).card ≤ 4 := (card_columnasMarcadasE P r).trans hP
    have hlow : ((n-4:ℕ):ℝ) ≤ d := by dsimp [d]; exact_mod_cast (show n-4 ≤ n-(columnasMarcadasE P r).card by omega)
    have hd : 0<d := hn4.trans_le hlow
    have hhi : d ≤ (n:ℝ) := by dsimp [d]; exact_mod_cast Nat.sub_le n _
    have he := insertar_masa_marcasE P ρ r u hp
    change masaMarcasE P ρ=masaMarcasE (insert (r,u) P) ρ*d at he
    rw [card_insert_of_notMem hp,pow_succ,pow_succ,show masaMarcasE (insert (r,u) P) ρ=masaMarcasE P ρ*(1/d) by rw [he]; field_simp]
    exact ⟨mul_le_mul h1 (div_le_div_of_nonneg_left zero_le_one hd hhi) (by positivity) ((by positivity : 0 ≤ (1/(n:ℝ))^P.card).trans h1),
      mul_le_mul h2 (div_le_div_of_nonneg_left zero_le_one hn4 hlow) (by positivity) (by positivity)⟩

theorem masa_cuatro_relativaE (P : Finset (Fin a×Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)) (hn : 8 ≤ n) (hP : P.card=4) :
    let q := (n:ℝ)^4*masaMarcasE P ρ
    1 ≤ q ∧ q ≤ 16 ∧ |q-1| ≤ 120/(n:ℝ) := by
  intro q
  obtain ⟨hl,hh⟩ := cotas_masa_marcasE P ρ (by omega) hP.le
  rw [hP] at hl hh
  have hn8 : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hd : 0<(n:ℝ)-4 := by linarith
  rw [Nat.cast_sub (by omega : 4 ≤ n),Nat.cast_ofNat] at hh
  let x := (n:ℝ)/((n:ℝ)-4)
  have hx : 0 ≤ x := div_nonneg hn0.le hd.le
  have hx1 : 1 ≤ x := (le_div_iff₀ hd).mpr (by linarith)
  have hx2 : x ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
  have hq : 1 ≤ q := (show (1:ℝ)=(n:ℝ)^4*(1/(n:ℝ))^4 by field_simp).le.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hq' : q ≤ x^4 := (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ)^4)).trans_eq (by dsimp [x]; field_simp)
  have hs : x^3+x^2+x+1 ≤ 15 := by
    linarith only [pow_le_pow_left₀ hx hx2 3,pow_le_pow_left₀ hx hx2 2,hx2]
  have he : x-1 ≤ 8/(n:ℝ) := by
    dsimp only [x]; rw [div_sub_one hd.ne',div_le_div_iff₀ hd hn0]; linarith
  refine ⟨hq,hq'.trans ((pow_le_pow_left₀ hx hx2 4).trans_eq (by norm_num)),?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hq)]
  calc
    q-1 ≤ x^4-1 := by linarith
    _ = (x-1)*(x^3+x^2+x+1) := by ring
    _ ≤ (8/(n:ℝ))*15 := mul_le_mul he hs (by positivity) (by positivity)
    _ = _ := by ring

end Erdos725.Articulo2
