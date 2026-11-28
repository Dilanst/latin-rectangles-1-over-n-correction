import Erdos725Articulo2.ProyeccionCubicaF2

open Finset Erdos725.Articulo1 Erdos725.Articulo1.VarianzaFila

namespace Erdos725.Articulo2

variable {m n : ℕ}

private theorem integral_dos_indicadores (R : Rect (m+1) n) (r : Fin (m+1)) {a b d e : Fin n}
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

private theorem cov_dos_indicadores (R : Rect (m+1) n) (r : Fin (m+1)) {a b d e : Fin n}
    (hab : a ≠ b) (hde : d ≠ e) :
    covFibraF2 (borrar r) (fun T => chi T.val r a b) (fun T => chi T.val r d e) R =
      covSitiosF2 (borrar r R) a (libres (borrar r R) a b) d (libres (borrar r R) d e) := by
  unfold covFibraF2 covSitiosF2 masaSitioF2
  rw [integral_dos_indicadores R r hab hde, ← alfa_mascara R r hab, ← alfa_mascara R r hde]
  rfl


/-- Cota de ocupación para dos pares de columnas disjuntos bajo la ley de una fila borrada. -/
theorem cov_pares_distintos_F2 (R : Rect (m+1) n) (r : Fin (m+1)) (i j k l : Fin n)
    (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hm : m<n) {u : ℝ} (hu : 0≤u) (hc : ControlCasillas (borrar r R) ((n:ℝ)-m) u) :
    |covFibraF2 (borrar r) (cambioParF2 r i j) (cambioParF2 r k l) R| ≤ 12*u+4/((n:ℝ)-m) := by
  let S := borrar r R
  have hS : EsLatino S := ((latino_iff_borrar_fila r R.val).mp (mem_filter.mp R.property).2).1
  have adm (a b : Fin n) : admisibleF2 S a (libres S a b) := fun v hv =>
    mem_filter.mpr ⟨mem_univ v,(residual_iff_no_usado _ _).mpr (mem_sdiff.mp hv).2⟩
  let V (a b d e : Fin n) := covSitiosF2 S a (libres S a b) d (libres S d e)
  have h (a b d e : Fin n) (had : a ≠ d) : |V a b d e| ≤ 3*u+1/((n:ℝ)-m) :=
    cov_sitios_distintosF2 hS hm hu hc had (adm ..) (adm ..)
  unfold cambioParF2
  simp only [covFibra_sumasF2,cov_dos_indicadores R r hij hkl,cov_dos_indicadores R r hij hkl.symm,
    cov_dos_indicadores R r hij.symm hkl,cov_dos_indicadores R r hij.symm hkl.symm]
  change |V i j k l+V i j l k+V j i k l+V j i l k| ≤ _
  rw [show (4:ℝ)/((n:ℝ)-m)=4*(1/((n:ℝ)-m)) by ring]
  obtain ⟨a,b⟩ := abs_le.mp (h i j k l hik)
  obtain ⟨c,d⟩ := abs_le.mp (h i j l k hil)
  obtain ⟨e,f⟩ := abs_le.mp (h j i k l hjk)
  obtain ⟨g,t⟩ := abs_le.mp (h j i l k hjl)
  exact abs_le.mpr ⟨by linarith only [a,c,e,g],by linarith only [b,d,f,t]⟩

end Erdos725.Articulo2
