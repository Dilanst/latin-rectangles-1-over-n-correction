import Erdos725Articulo2.CeldasCubicasF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

section Proyeccion
variable {A I : Type*} [Fintype A] [DecidableEq I] (u : A → I)

theorem prom_congr_fibraF2 (x : A) {f g : A → ℝ} (h : ∀ y, u y = u x → f y = g y) :
    prom u f x = prom u g x := by
  unfold prom; congr 1
  exact sum_congr rfl fun y hy => h y (mem_filter.mp hy).2

theorem prom_sumaF2 (x : A) (f g : A → ℝ) :
    prom u (fun y => f y + g y) x = prom u f x + prom u g x := by simp [prom,sum_add_distrib,add_div]

theorem prom_restaF2 (x : A) (f g : A → ℝ) :
    prom u (fun y => f y - g y) x = prom u f x - prom u g x := by simp [prom,sum_sub_distrib,sub_div]

theorem prom_escalarF2 (x : A) (a : ℝ) (f : A → ℝ) :
    prom u (fun y => a*f y) x = a*prom u f x := by simp [prom,← mul_sum,mul_div_assoc]

noncomputable def covFibraF2 (f g : A → ℝ) (x : A) :=
  prom u (fun y => f y*g y) x - prom u f x * prom u g x

private theorem prom_producto_diferencias (f g : A → ℝ) (x : A) :
    prom u (fun y => (f x-f y)*(g x-g y)) x =
      f x*g x - f x*prom u g x - g x*prom u f x + prom u (fun y => f y*g y) x := by
  have h (y : A) : (f x-f y)*(g x-g y) = f x*g x-f x*g y-g x*f y+f y*g y := by ring
  simp only [h,prom_sumaF2,prom_restaF2,prom_escalarF2,prom_constante]

/-- Integrar las dos reposiciones independientes de la misma fibra da dos veces su covarianza. -/
theorem suma_covarianza_reposicionF2 (f g w : A → ℝ) (hw : ∀ x y, u x = u y → w x = w y) :
    (∑ x, w x * prom u (fun y => (f x-f y)*(g x-g y)) x) =
      ∑ x, w x * (2*covFibraF2 u f g x) := by
  let H (x : A) := w x * prom u (fun y => (f x-f y)*(g x-g y)) x
  have hh : ∑ x, H x = ∑ x, prom u H x := by
    simpa only [one_mul,prom_constante] using (prom_adjunto u (fun _ => 1) H).symm
  change ∑ x, H x = _
  rw [hh]
  apply sum_congr rfl
  intro x _
  have hs {y : A} (hy : u y = u x) (q : A → ℝ) : prom u q y = prom u q x := by
    simp only [prom,fibra_eq u hy]
  have he : prom u H x =
      prom u (fun y => w x * (f y*g y - (prom u g x)*f y -
          (prom u f x)*g y + prom u (fun t => f t*g t) x)) x := by
    apply prom_congr_fibraF2
    intro y hy
    simp only [H,prom_producto_diferencias,hw y x hy, hs hy]
    ring
  rw [he]
  simp only [prom_escalarF2,prom_sumaF2,prom_restaF2,prom_constante,covFibraF2]
  ring

theorem covFibra_sumasF2 (f g s t : A → ℝ) (x : A) :
    covFibraF2 u (fun z => f z+g z) (fun z => s z+t z) x =
      covFibraF2 u f s x + covFibraF2 u f t x + covFibraF2 u g s x + covFibraF2 u g t x := by
  simp only [covFibraF2,add_mul,mul_add,prom_sumaF2]
  ring
end Proyeccion

variable {m n : ℕ}

private theorem prom_dos_chi (R : Rect (m+1) n) (r : Fin (m+1)) {a b d e : Fin n}
    (hab : a ≠ b) (hde : d ≠ e) :
    prom (borrar r) (fun T => chi T.val r a b*chi T.val r d e) R =
      masaDosF2 (borrar r R) a (libres (borrar r R) a b) d (libres (borrar r R) d e) := by
  rw [masaDosF2,← prom_indicador]
  apply prom_congr_fibraF2
  intro T he
  rw [chi_diferencia (mem_filter.mp T.property).2 r hab, chi_diferencia (mem_filter.mp T.property).2 r hde]
  change (if _ ∈ libres (borrar r T) a b then _ else _) * (if _ ∈ libres (borrar r T) d e then _ else _) = _
  rw [he]
  simp only [mem_filter,mem_univ,true_and]
  split_ifs <;> simp_all

private theorem cov_entre_chi (R : Rect (m+1) n) (r : Fin (m+1)) {a b d e : Fin n}
    (hab : a ≠ b) (hde : d ≠ e) :
    covFibraF2 (borrar r) (fun T => chi T.val r a b) (fun T => chi T.val r d e) R =
      covSitiosF2 (borrar r R) a (libres (borrar r R) a b) d (libres (borrar r R) d e) := by
  unfold covFibraF2 covSitiosF2 masaSitioF2
  rw [prom_dos_chi R r hab hde, ← alfa_mascara R r hab, ← alfa_mascara R r hde]
  rfl

def cambioParF2 (r : Fin (m+1)) (a b : Fin n) (R : Rect (m+1) n) :=
  chi R.val r a b + chi R.val r b a

noncomputable def predictorQF2 (S : Fin m → Equiv.Perm (Fin n)) (i j k : Fin n) : ℝ :=
  let d := (n:ℝ)-m
  (candidatosTriple S k i j).card/d - ((libres S k i).card/d)*((libres S k j).card/d)

private theorem libres_admisible (S : Fin m → Equiv.Perm (Fin n)) (a b : Fin n) :
    admisibleF2 S a (libres S a b) := fun v hv =>
  mem_filter.mpr ⟨mem_univ v,(residual_iff_no_usado _ _).mpr (mem_sdiff.mp hv).2⟩

/-- Estimación condicional del predictor para dos pares de columnas que comparten k. -/
theorem cov_cambios_predictorF2 (R : Rect (m+1) n) (r : Fin (m+1)) (i j k : Fin n)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hm : m<n) {u : ℝ} (hu : 0≤u)
    (hc : ControlCasillas (borrar r R) ((n:ℝ)-m) u) :
    |covFibraF2 (borrar r) (cambioParF2 r j k) (cambioParF2 r k i) R -
      predictorQF2 (borrar r R) i j k| ≤ 12*u+3/((n:ℝ)-m) := by
  let S := borrar r R
  have hS : EsLatino S := ((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1
  let V (a b d e : Fin n) := covSitiosF2 S a (libres S a b) d (libres S d e)
  have hd (a b d e : Fin n) (had : a ≠ d) : |V a b d e| ≤ 3*u+1/((n:ℝ)-m) :=
    cov_sitios_distintosF2 hS hm hu hc had (libres_admisible ..) (libres_admisible ..)
  have hs := cov_mismo_sitioF2 hS hm hu hc (libres_admisible S k j) (libres_admisible S k i)
  have he : libres S k j ∩ libres S k i = candidatosTriple S k i j := by
    ext v
    simp only [libres,candidatosTriple,mem_sdiff,mem_inter]
    tauto
  dsimp only at hs
  rw [he,mul_comm ((libres S k j).card/((n:ℝ)-m))] at hs
  change |V k j k i - predictorQF2 S i j k| ≤ 3*u at hs
  change |covFibraF2 (borrar r) (fun T => chi T.val r j k + chi T.val r k j)
      (fun T => chi T.val r k i + chi T.val r i k) R - predictorQF2 S i j k| ≤ _
  simp only [covFibra_sumasF2,cov_entre_chi R r hjk hik.symm,
    cov_entre_chi R r hjk hik,cov_entre_chi R r hjk.symm hik.symm,cov_entre_chi R r hjk.symm hik]
  change |V j k k i + V j k i k + V k j k i + V k j i k - predictorQF2 S i j k| ≤ _
  obtain ⟨p,q⟩ := abs_le.mp (hd j k k i hjk)
  obtain ⟨p',q'⟩ := abs_le.mp (hd j k i k hij.symm)
  obtain ⟨p'',q''⟩ := abs_le.mp (hd k j i k hik.symm)
  rw [show (3:ℝ)/((n:ℝ)-m) = 3*(1/((n:ℝ)-m)) by ring]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩

end Erdos725.Articulo2
