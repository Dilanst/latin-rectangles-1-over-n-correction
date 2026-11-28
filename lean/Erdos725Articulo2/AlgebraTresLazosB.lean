import Erdos725Articulo2.PrincipalesUnoDosVertices
import Erdos725Articulo2.RestasNucleoPrincipal
import Erdos725Articulo2.EntradaTresLazosB

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas Erdos725.Articulo1.CoefResidual

namespace Erdos725.Articulo2

def CotaHacesTresCuatroB : Prop :=
  ∀ M : ℝ, 1≤M → ∃ C : ℝ, 0≤C ∧ ∀ {m n : ℕ} {R : Fin m→Equiv.Perm (Fin n)},
    2≤n → EsLatino R → m<n → Razon m n≤M → ∀ s : ℝ, |s|≤2 →
    let g := Razon m n
    let d := -s^2*g/n
    let H := 2*s^3*g*(g-1)/n
    let f := contribucionTipoDos (nucleoPrincipal (Centrada R) s d)
    |f tipoCuatroTresTres+f tipoTresCuatroTres+f tipoTresTresCuatro-(-1/72)*18*(2*n)*d^2*H|+
    |f tipoCubicos-(1/1944)*(108*H^2+1944*2*s^6*((g-1)/n)^2*Eps (Centrada R))|≤C/(n:ℝ)^3

private noncomputable def U (g s : ℝ) := -(3/2)*s^4*g^2+(2/3)*s^3*g*(g-1)
private noncomputable def Vc (g s : ℝ) := (5/3)*s^6*g^3
private noncomputable def A (g s : ℝ) := -(9/16)*s^8*g^4+U g s*Vc g s
private noncomputable def Bc (g s : ℝ) := -(Vc g s)^2/2
private noncomputable def Cc (g s : ℝ) := 2*s^6*(g-1)^2

private theorem identidad_tres_B {m n : ℕ} {R : Fin m→Equiv.Perm (Fin n)} (hR : EsLatino R)
    (hmn : m<n) (s : ℝ) :
    let N := (n:ℝ)
    let g := Razon m n
    let d := -s^2*g/N
    let H := 2*s^3*g*(g-1)/N
    let V := nucleoPrincipal (Centrada R) s d
    let f := contribucionTipoDos V
    let e := Eps (Centrada R)
    let e3 := f tipoCuatroTresTres+f tipoTresCuatroTres+f tipoTresTresCuatro-(-1/72)*18*(2*N)*d^2*H
    let e4 := f tipoCubicos-(1/1944)*(108*H^2+1944*2*s^6*((g-1)/N)^2*e)
    segundoBloqueWick V-polTresLazos g s/N^2=e3+e4+(A g s/N^3+Bc g s/N^4+Cc g s*e/N^2) := by
  dsimp only
  have h123 := principales_uno_dos_vertices hR hmn s
  have hrest := (restas_nucleo_principal hR hmn s).2.2
  rw [hrest,clase_dos_por_valencias,h123]
  have hN : (n:ℝ)≠0 := by exact_mod_cast (Nat.zero_lt_of_lt hmn).ne'
  dsimp only [A,Bc,Cc,U,Vc,polTresLazos]
  field_simp
  ring

theorem cota_bloque_de_haces_B (h : CotaHacesTresCuatroB) {M : ℝ} (hM : 1≤M) :
    ∃ C : ℝ, 0≤C ∧ ∀ {m n : ℕ} {R : Fin m→Equiv.Perm (Fin n)}, 2≤n → EsLatino R →
      m<n → Razon m n≤M → ∀ s : ℝ, |s|≤2 →
      let g := Razon m n
      let V := nucleoPrincipal (Centrada R) s (-s^2*g/n)
      |segundoBloqueWick V-polTresLazos g s/(n:ℝ)^2|≤ C/(n:ℝ)^3+C*Eps (Centrada R)/(n:ℝ)^2 := by
  obtain ⟨K,hK,hκ⟩ := h M hM
  let F (p : ℝ×ℝ) := |A p.1 p.2|+|Bc p.1 p.2|+|Cc p.1 p.2|
  have hc : Continuous F := by dsimp only [F,A,Bc,Cc,U,Vc]; fun_prop
  obtain ⟨q,hq⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=M)).prod
    (isCompact_Icc (a:=(-2:ℝ)) (b:=2))).bddAbove_image hc.continuousOn
  let D := max q 0
  have hD : 0≤D := le_max_right .. 
  refine ⟨K+2*D,by positivity,?_⟩
  intro m n R hn hR hmn hM' s hs
  let g := Razon m n
  let N := (n:ℝ)
  let e := Eps (Centrada R)
  have hN : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hN0 : 0<N := by linarith
  have he : 0≤e := by
    obtain ⟨σ,X,Y,hXY,hX,hY,hσ,_⟩ := factorizacion_espectral_polar (Centrada R)
    dsimp only [e,Eps,B]
    rw [traza_potencias_factores _ X Y σ hXY hX hY]
    exact sum_nonneg (fun i _ => pow_nonneg (hσ i).1 _)
  have hg : 0≤g := by dsimp [g,Razon]; exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hmn.le))
  have hF : |A g s|+|Bc g s|+|Cc g s|≤D := (hq ⟨(g,s),⟨⟨hg,hM'⟩,abs_le.mp hs⟩,rfl⟩).trans (le_max_left ..)
  have hA : |A g s|≤D := by linarith only [hF,abs_nonneg (Bc g s),abs_nonneg (Cc g s)]
  have hB : |Bc g s|≤D := by linarith only [hF,abs_nonneg (A g s),abs_nonneg (Cc g s)]
  have hC : |Cc g s|≤K+2*D := by linarith only [hF,hK,hD,abs_nonneg (A g s),abs_nonneg (Bc g s)]
  have hBD : |Bc g s|/N^4≤D/N^3 :=
    div_le_div₀ (by positivity) hB (by positivity) (pow_le_pow_right₀ hN (by decide))
  have hsmall : |A g s/N^3+Bc g s/N^4+Cc g s*e/N^2|≤
      2*D/N^3+(K+2*D)*e/N^2 := by
    apply ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
    rw [abs_div,abs_div,abs_div,abs_mul,abs_of_nonneg he]
    simp only [abs_of_pos (pow_pos hN0 _)]
    have ha := div_le_div_of_nonneg_right hA (pow_nonneg hN0.le 3)
    have hcc := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC he) (pow_nonneg hN0.le 2)
    exact (add_le_add (add_le_add ha hBD) hcc).trans_eq (by ring)
  have hboth := hκ hn hR hmn hM' s hs
  dsimp only
  rw [identidad_tres_B hR hmn s]
  exact ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans hboth) hsmall)).trans_eq (by ring)

end Erdos725.Articulo2
