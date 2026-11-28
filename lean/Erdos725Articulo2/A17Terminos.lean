import Erdos725Articulo2.A17Contracciones
import Erdos725Articulo2.A17Forma

open Finset Matrix Erdos725.Articulo1

namespace Erdos725.Articulo2.FormaA17

abbrev gradoUno (H : ℝ) := 2*H
abbrev gradoDos (H : ℝ) := 2*gradoUno H*gradoUno H
abbrev gradoTres (H : ℝ) := 2*gradoDos H*gradoUno H
abbrev sumaCubica (H : ℝ) := 6*(6*gradoTres H)

/-- Controles simultáneos de las sumas antes de aplicar el prefactor de orden K. -/
structure SumasA17 {k K : ℕ} (b : Mat K) (c : Mat k) (H : ℝ) : Prop where
  j : CotaNumero (j₀ b) (j₀ c) K (6*gradoUno H) 0
  t : CotaNumero (t₂ b) (t₂ c) K (6*(6*gradoDos H)) 0
  quad : CotaNumero (q₂ b) (q₂ c) K (6*gradoDos H) 1
  mixta : CotaNumero (q₃ b) (q₃ c) K (sumaCubica H) 1
  izq : CotaNumero (cIz b) (cIz c) K (sumaCubica H) 1
  der : CotaNumero (cDe b) (cDe c) K (sumaCubica H) 1
  byy : CotaNumero (cBy b) (cBy c) K (sumaCubica H) 1
  yyy : CotaNumero (cY b) (cY c) K (sumaCubica H) 1

theorem cotas_sumas {k K : ℕ} {f g : Fin k ↪ Fin K} {b : Mat K} {c : Mat k} {H : ℝ}
    (hK0 : 0 < K) (hk : k ≤ K) (hr : K ≤ k+2) (hH : 0 ≤ H)
    (h : EntradasA17 f g b c H) : SumasA17 b c H := by
  let e := f.sumMap g
  have hK : (0:ℝ) < K := by exact_mod_cast hK0
  have hkr : (k:ℝ) ≤ K := by exact_mod_cast hk
  have hrr : (K:ℝ) ≤ k+2 := by exact_mod_cast hr
  have hc : CardinalesA17 (K:ℝ) (Fin K) (Fin k) := by
    constructor <;> simp only [Fintype.card_fin] <;> linarith
  have hc' : CardinalesA17 (K:ℝ) (LineasMenor K) (LineasMenor k) := by
    constructor <;> simp only [LineasMenor,Fintype.card_sum,Fintype.card_fin,Nat.cast_add] <;> linarith
  have hA : 0 ≤ gradoUno H := by dsimp [gradoUno]; positivity
  have hB : 0 ≤ gradoDos H := by dsimp [gradoDos]; positivity
  have hC : 0 ≤ gradoTres H := by dsimp [gradoTres]; positivity
  have hh : H ≤ gradoUno H := by dsimp [gradoUno]; linarith
  have hN := h.nucleo.ampliar hK.le hh
  have hb := h.celda.ampliar hK.le hh
  have hv : CotaRetenida e (v b) (v c) K (gradoUno H) 1 := by
    have hdiag := h.nucleo.cambia_indices (fun i => (i,i)) (fun j => (j,j)) (g:=e) (fun _ => rfl)
    convert hdiag.negativo.suma h.diagonal.negativo using 1
    dsimp [gradoUno]
    ring
  have hi : CotaRetenida (f.prodMap f) (Function.uncurry (iz b)) (Function.uncurry (iz c)) K (gradoUno H) 1 :=
    (hN.cambia_indices (fun a => (Sum.inl a.1,Sum.inl a.2)) (fun a => (Sum.inl a.1,Sum.inl a.2))
      (g:=f.prodMap f) (fun _ => rfl)).negativo
  have hd : CotaRetenida (g.prodMap g) (Function.uncurry (de b)) (Function.uncurry (de c)) K (gradoUno H) 1 :=
    (hN.cambia_indices (fun a => (Sum.inr a.1,Sum.inr a.2)) (fun a => (Sum.inr a.1,Sum.inr a.2))
      (g:=g.prodMap g) (fun _ => rfl)).negativo
  have hy : CotaRetenida (f.prodMap g) (Function.uncurry (y b)) (Function.uncurry (y c)) K (gradoUno H) 1 := by
    have hW := h.nucleo.cambia_indices (fun a => (Sum.inl a.1,Sum.inr a.2)) (fun a => (Sum.inl a.1,Sum.inr a.2))
      (g:=f.prodMap g) (fun _ => rfl)
    convert hW.suma h.celda.negativo using 1
    dsimp [gradoUno]
    ring
  have hD' := hd.cambia_indices Prod.swap Prod.swap (g:=g.prodMap g) (fun _ => rfl)
  have hVi := hv.cambia_indices Prod.fst Prod.fst (g:=e.prodMap e) (fun _ => rfl)
  have hVj := hv.cambia_indices Prod.snd Prod.snd (g:=e.prodMap e) (fun _ => rfl)
  have hJ := (hv.cambia_indices Sum.inr Sum.inr (g:=g) (fun _ => rfl)).suma_una (p:=0) hK hA hc
  have hT := (hd.producto hD' hK hA hA).suma_dos (p:=0) hK hB hc hc
  have h2 := (hv.producto hv hK hA hA).suma_una (p:=1) hK hB hc'
  have h3 := ((hVi.producto hN hK hA hA).producto hVj hK hB hA).suma_dos (p:=1) hK hC hc' hc'
  have hi3 := ((hi.producto hi hK hA hA).producto hi hK hB hA).suma_dos (p:=1) hK hC hc hc
  have hd3 := ((hd.producto hd hK hA hA).producto hd hK hB hA).suma_dos (p:=1) hK hC hc hc
  have hby := ((hb.producto hy hK hA hA).producto hy hK hB hA).suma_dos (p:=1) hK hC hc hc
  have hy3 := ((hy.producto hy hK hA hA).producto hy hK hB hA).suma_dos (p:=1) hK hC hc hc
  exact ⟨hJ,hT,h2,h3,hi3,hd3,hby,hy3⟩

end Erdos725.Articulo2.FormaA17
