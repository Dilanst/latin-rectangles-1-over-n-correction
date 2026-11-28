import Erdos725Articulo2.MediaTrianguloF2
import Erdos725Articulo2.XiAgudaF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila
namespace Erdos725.Articulo2
variable {m n : ℕ}

private theorem salto_en_fibra (r : Fin (m+1)) (R T : Rect (m+1) n) {i j : Fin n} (h : i≠j)
    (he : borrar r T=borrar r R) :
    deltaCodigoF2 i j R T=cambioParF2 r i j R-cambioParF2 r i j T := by
  have h1 := diferencia_codigo (mem_filter.mp R.property).2 r h
  have h2 := diferencia_codigo (mem_filter.mp T.property).2 r h
  change r.removeNth T.val=r.removeNth R.val at he
  rw [he] at h2
  dsimp only [deltaCodigoF2,Zbar,cambioParF2]
  linarith

private theorem proyecta_saltos (r : Fin (m+1)) (i j k : Fin n) (hjk : j≠k) (hik : i≠k) :
    let z := (familiaBorradaF2 r n).centrado
    mediaRect (fun R => prom (borrar r) (fun T => z i j R*deltaCodigoF2 j k R T*deltaCodigoF2 k i R T) R) =
    2*mediaRect (fun R => z i j R*covFibraF2 (borrar r) (cambioParF2 r j k) (cambioParF2 r k i) R) := by
  let w := (familiaBorradaF2 r n).centrado i j
  let u := borrar (n:=n) r
  let a := cambioParF2 (n:=n) r j k
  let b := cambioParF2 (n:=n) r k i
  have hw (R T : Rect (m+1) n) (he : u R=u T) : w R=w T := by
    change (Codigo (u R) i j:ℝ)-_=(Codigo (u T) i j:ℝ)-_
    rw [he]
  have he (R : Rect (m+1) n) :
      prom u (fun T => w R*deltaCodigoF2 j k R T*deltaCodigoF2 k i R T) R =
      w R*prom u (fun T => (a R-a T)*(b R-b T)) R := by
    rw [← prom_escalarF2]
    apply prom_congr_fibraF2
    intro T hT
    rw [salto_en_fibra r R T hjk hT,salto_en_fibra r R T hik.symm hT]
    dsimp only [a,b]
    ring
  change mediaRect (fun R => prom u (fun T => w R*deltaCodigoF2 j k R T*deltaCodigoF2 k i R T) R) = _
  simp only [he,mediaRect,suma_covarianza_reposicionF2 u a b w hw]
  change (∑ R, w R*(2*covFibraF2 u a b R))/ _ = 2*((∑ R,w R*covFibraF2 u a b R)/_)
  have hp (R) : w R*(2*covFibraF2 u a b R)=2*(w R*covFibraF2 u a b R) := by ring
  simp only [hp,←mul_sum,mul_div_assoc]

/-- Valor principal de cada término mixto de la identidad exacta W. -/
theorem termino_mixto_principalF2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0≤C ∧ ∀ n m : ℕ, N≤n → 1 ≤ m → (m:ℝ)+1 ≤ c*n → ∀ i j k : Fin n,
      i≠j → j≠k → i≠k → let x := ((m:ℝ)+1)/n
      |mediaParReposicion (fun R T : Rect (m+1) n => Zbar R i j*deltaCodigoF2 j k R T*deltaCodigoF2 k i R T)
         -2*(x*(1-x))^2| ≤ C/Real.sqrt n := by
  obtain ⟨N,C,hC,hq⟩ := covarianza_ponderada_principalF2 hc0 hc
  refine ⟨max 4 N,2*C+576,by positivity,?_⟩
  intro n m hn hm hmc i j k hij hjk hik
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs : m+1<n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0] : c*n<n)
  let x := ((m:ℝ)+1)/n
  let v := (x*(1-x))^2
  let H (R T : Rect (m+1) n) := Zbar R i j*deltaCodigoF2 j k R T*deltaCodigoF2 k i R T
  let M := (m:ℝ)+1
  have hM : 0<M := by dsimp [M]; positivity
  let f (r : Fin (m+1)) := mediaRect (fun R => prom (borrar r) (H R) R)
  have hb (r : Fin (m+1)) : |f r-2*v|≤(2*C+576)/Real.sqrt n := by
    let z := (familiaBorradaF2 r n).centrado i j
    let A := mediaRect (fun R => z R*covFibraF2 (borrar r) (cambioParF2 r j k) (cambioParF2 r k i) R)
    let B := mediaRect (fun R => prom (borrar r) (restoIncrementosF2 r i j k R) R)
    have hA : |A-v| ≤ C/Real.sqrt n := hq n m (by omega) hm hmc r i j k hij hjk hik
    have hB : |B| ≤ 576/Real.sqrt n := tres_incrementos_promediadosF2 r i j k hij hjk hik hm hs (by omega)
    have he (R T) : H R T=z R*deltaCodigoF2 j k R T*deltaCodigoF2 k i R T+restoIncrementosF2 r i j k R T := by
      dsimp only [H,z,restoIncrementosF2]; ring
    have hid : f r=2*A+B := by
      change mediaRect (fun R => prom (borrar r) (fun T => H R T) R) = _
      simp only [he,prom_sumaF2,mediaRect_sumaF2]
      exact congrArg (·+B) (proyecta_saltos r i j k hjk hik)
    rw [hid,show 2*A+B-2*v=2*(A-v)+B by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num)) hB).trans_eq (by ring)
  have hsplit : mediaParReposicion H= (∑ r, f r)/M := by
    simp only [mediaParReposicion,mediaRect,promedioFilaF2,f,←sum_div,div_div,M]
    rw [sum_comm,mul_comm ((m:ℝ)+1)]
  change |mediaParReposicion H-2*v| ≤ _
  rw [hsplit, show (∑ r, f r)/M-2*v=(∑ r, (f r-2*v))/M by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]; dsimp [M]; field_simp]
  rw [abs_div,abs_of_pos hM,div_le_iff₀ hM]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s:=univ) fun r _ => hb r).trans_eq (by simp [M,mul_comm]))

/-- El residuo de regresión multiplicado por dos codegrados tiene media O(1/n). -/
theorem xi_por_dos_agudoF2 {c : ℝ} (hc0 : 0<c) (hc : c<1) :
    ∃ N C, 0≤C ∧ ∀ n m : ℕ, N≤n → 1 ≤ m → (m:ℝ)+1 ≤ c*n → ∀ i j a b d e : Fin n,
      i≠j → a≠b → d≠e →
      |mediaRect (fun R : Rect (m+1) n => xi R i j*Zbar R a b*Zbar R d e)| ≤ C/(n:ℝ) := by
  obtain ⟨N,C,hC,hξ⟩ := segundo_xi_agudoF2 R0 hc0 hc
  refine ⟨max 1 N,Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  intro n m hn hm hmc i j a b d e hij hab hde
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs : m+1<n := by exact_mod_cast hmc.trans_lt (by nlinarith [mul_pos (sub_pos.mpr hc) hn0] : c*n<n)
  have h4 (u v : Fin n) (huv : u≠v) : mediaRect (fun R : Rect (m+1) n => (Zbar R u v)^4) ≤ (n:ℝ)^2 := by
    obtain ⟨hp,hp',_⟩ := cuarto_codigo_uniforme u v huv (show 1 ≤ m+1 by omega) hs
    rw [media_subtipo] at hp
    simpa only [Nat.cast_succ,add_sub_cancel_right,Zbar,centro,mediaRect] using hp.trans hp'
  have hp (R : Rect (m+1) n) : (Zbar R a b*Zbar R d e)^2 ≤ (1/2)*((Zbar R a b)^4+(Zbar R d e)^4) := by
    nlinarith [sq_nonneg ((Zbar R a b)^2-(Zbar R d e)^2)]
  have hprod := mediaRect_monoF2 hp
  rw [mediaRect_escalarF2,mediaRect_sumaF2] at hprod
  have hp2 : mediaRect (fun R : Rect (m+1) n => (Zbar R a b*Zbar R d e)^2) ≤ (n:ℝ)^2 :=
    hprod.trans (by linarith only [h4 a b hab,h4 d e hde])
  have hh (f g : Rect (m+1) n → ℝ) : (mediaRect (fun R => f R*g R))^2 ≤
      mediaRect (fun R => (f R)^2)*mediaRect (fun R => (g R)^2) := by
    unfold mediaRect
    rw [div_pow,div_mul_div_comm,← sq]
    exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq ..) (sq_nonneg _)
  simp only [mul_assoc (xi _ _ _)]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  apply (hh (fun R => xi R i j) (fun R => Zbar R a b*Zbar R d e)).trans
  refine (mul_le_mul (hξ n m (by omega) hm hmc i j hij) hp2 (by unfold mediaRect; positivity) (by positivity)).trans_eq ?_
  rw [div_pow,Real.sq_sqrt hC]
  field_simp

end Erdos725.Articulo2
