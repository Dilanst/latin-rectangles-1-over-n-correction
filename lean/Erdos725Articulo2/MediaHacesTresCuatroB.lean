import Erdos725Articulo2.AlgebraTresLazosB
import Erdos725Articulo2.ReemplazoClaseFisica
import Erdos725Articulo2.MediaDosLazosFisicos

open Finset Matrix Erdos725.Articulo1 Erdos725.Articulo1.Diagramas Erdos725.Articulo1.CoefResidual
open Erdos725.Articulo1.VarianzaFila
open private razon_le from Erdos725Articulo1.Entrada

namespace Erdos725.Articulo2

theorem tres_lazos_de_haces_B (h : CotaHacesTresCuatroB) : TresLazosVentanaB polTresLazos := by
  intro c hc0 hc
  let M := max 1 (c/(1-c))
  let Q := 2*c^4/(1-c)^4+18/(1-c)^8
  have hQ : 0≤Q := by dsimp [Q]; positivity
  obtain ⟨A,hA,hA'⟩ := cota_bloque_de_haces_B h (M:=M) (le_max_left ..)
  obtain ⟨k,L,hL,hL'⟩ := reemplazo_segundo_wick_fisico hc0 hc
  refine ⟨max k 2,L+A*(Q+2),by positivity,?_⟩
  intro n m hn hm hmc s hs
  have hnn : 2≤n := by omega
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have hmn : m<n := by exact_mod_cast hmc.trans_lt (show c*(n:ℝ)<n by nlinarith [mul_pos (sub_pos.mpr hc) hn0])
  have hg : Razon m n≤M := (razon_le hc hmc hmn).trans (le_max_right ..)
  let e (R : Rect m n) := Eps (Centrada R.val)
  have h4 := segundo_epsilon_uniforme hm hmn c hc hmc
  rw [media_subtipo] at h4
  change mediaRect (fun R => (e R)^2)≤Q/(n:ℝ)^2 at h4
  have hpt (R : Rect m n) : e R≤(n:ℝ)*(e R)^2+1/n := by
    apply (mul_le_mul_iff_of_pos_right hn0).mp
    have he := sq_nonneg ((n:ℝ)*e R-1)
    field_simp
    nlinarith only [he,sq_nonneg ((n:ℝ)*e R)]
  have he := mediaRect_monoF2 hpt
  rw [mediaRect_sumaF2,mediaRect_escalarF2,mediaRect_constF2 hmn.le] at he
  have he' : mediaRect e≤(Q+1)/n := he.trans ((add_le_add
    (mul_le_mul_of_nonneg_left h4 hn0.le) le_rfl).trans_eq (by field_simp))
  let x (R : Rect m n) := segundoWickFisico (Normalizada R.val) (s R)
  let y (R : Rect m n) := segundoBloqueWick (nucleoPrincipal (Centrada R.val) (s R) (-(s R)^2*Razon m n/n))
  let p (R : Rect m n) := polTresLazos (Razon m n) (s R)/(n:ℝ)^2
  let r (R : Rect m n) := if EsBueno c R.val then |x R-y R| else 0
  have ha (R : Rect m n) : |s R|≤2 := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hs R)
    have hh := ventana_modelo_B.2
    apply abs_le.mpr
    constructor <;> linarith
  have hpoint (R : Rect m n) : (if EsBueno c R.val then |x R-p R| else 0)≤
      r R+(A/(n:ℝ)^3+(A/(n:ℝ)^2)*e R) := by
    have hbound := hA' hnn (mem_filter.mp R.property).2 hmn hg (s R) (ha R)
    change |y R-p R|≤A/(n:ℝ)^3+A*e R/(n:ℝ)^2 at hbound
    have h0 : 0≤A/(n:ℝ)^3+A*e R/(n:ℝ)^2 := (abs_nonneg _).trans hbound
    dsimp only [r]
    split_ifs with hgood
    · exact (abs_sub_le (x R) (y R) (p R)).trans (add_le_add le_rfl (hbound.trans_eq (by ring)))
    · linarith only [show 0≤A/(n:ℝ)^3+(A/(n:ℝ)^2)*e R from h0.trans_eq (by ring)]
  have hraw := mediaRect_monoF2 hpoint
  simp only [mediaRect_sumaF2,mediaRect_constF2 hmn.le,mediaRect_escalarF2] at hraw
  have hreplace : mediaRect r≤L/(n:ℝ)^((5:ℝ)/2) := hL' n m (by omega) hm hmc s hs
  have hsub := mul_le_mul_of_nonneg_left he' (show 0≤A/(n:ℝ)^2 by positivity)
  have hcomp : (n:ℝ)^((5:ℝ)/2)≤(n:ℝ)^3 := by
    rw [←Real.rpow_natCast _ 3]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hrate := div_le_div_of_nonneg_left (show 0≤A*(Q+2) by positivity)
    (Real.rpow_pos_of_pos hn0 _) hcomp
  change mediaRect (fun R => if EsBueno c R.val then |x R-p R| else 0)≤_
  apply hraw.trans
  apply (add_le_add hreplace (add_le_add le_rfl hsub)).trans
  rw [show A/(n:ℝ)^3+A/(n:ℝ)^2*((Q+1)/n)=A*(Q+2)/(n:ℝ)^3 by ring]
  exact (add_le_add le_rfl hrate).trans_eq (by ring)

end Erdos725.Articulo2
