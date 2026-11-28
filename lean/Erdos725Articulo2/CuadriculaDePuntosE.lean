import Erdos725Articulo2.EtiquetasConfiguracionE
import Erdos725Articulo2.ColoresCuatroE

open Finset Matrix

namespace Erdos725.Articulo2

variable {a n : ℕ}

abbrev PuertosCuatroE (a : ℕ) := ColoresCuatroE a × ColoresCuatroE a

def dosPuertosE (a : ℕ) := univ.filter (fun p : Fin a×Fin a => p.1≠p.2)

def opcionesPuertosE (a : ℕ) : Finset (PuertosCuatroE a) :=
  (dosPuertosE a ×ˢ dosPuertosE a) ×ˢ (dosPuertosE a ×ˢ dosPuertosE a)

def origenCicloE (i j : Fin n) (w : PuertosCuatroE a) : Fin 4 → PuntoConfigE n a :=
  ![(i,w.1.1.1),(i,w.1.1.2),(j,w.1.2.1),(j,w.1.2.2)]

def destinoCicloE (s t : Fin n) (w : PuertosCuatroE a) : Fin 4 → PuntoConfigE n a :=
  ![(s,w.2.1.1),(t,w.2.2.1),(s,w.2.1.2),(t,w.2.2.2)]

def realizaPuertosE (w : PuertosCuatroE a) (i j s t : Fin n) (π : BiyConfigE n a) : Prop :=
  ∀ k, π (origenCicloE i j w k)=destinoCicloE s t w k

instance (w : PuertosCuatroE a) (i j s t : Fin n) (π : BiyConfigE n a) :
    Decidable (realizaPuertosE w i j s t π) := by unfold realizaPuertosE; infer_instance

theorem card_opciones_puertosE (a : ℕ) : ((opcionesPuertosE a).card:ℝ) = ((a:ℝ)*((a:ℝ)-1))^4 := by
  have he : ((dosPuertosE a).card:ℝ)=∑ p : Fin a×Fin a, (if p.1≠p.2 then (1:ℝ) else 0) := by rw [sum_boole]; rfl
  have hf (i j : Fin a) : (if i≠j then (1:ℝ) else 0)=1-(if j=i then 1 else 0) := by by_cases h : i=j <;> simp [h,Ne.symm]
  have hc : ((dosPuertosE a).card:ℝ)=(a:ℝ)*((a:ℝ)-1) := by
    rw [he,Fintype.sum_prod_type]
    simp only [hf,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    simp
    ring
  simp only [opcionesPuertosE,card_product,Nat.cast_mul,hc]; ring

theorem inyectivas_puertosE (w : PuertosCuatroE a) (hw : w∈opcionesPuertosE a)
    {i j s t : Fin n} (hij : i≠j) (hst : s≠t) :
    Function.Injective (origenCicloE i j w) ∧ Function.Injective (destinoCicloE s t w) := by
  have h := hw
  simp only [opcionesPuertosE,mem_product,dosPuertosE,mem_filter,mem_univ,true_and] at h
  obtain ⟨⟨u,v⟩,p,q⟩ := h
  constructor
  · intro x y; fin_cases x <;> fin_cases y <;> simp_all [origenCicloE,Ne.symm]
  · intro x y; fin_cases x <;> fin_cases y <;> simp_all [destinoCicloE,Ne.symm]

theorem punto_identifica_aristaE (w : PuertosCuatroE a) {i j s t : Fin n} (hij : i≠j) (hst : s≠t) (x y : Fin 4)
    (he : (origenCicloE i j w x).1=(origenCicloE i j w y).1)
    (hd : (destinoCicloE s t w x).1=(destinoCicloE s t w y).1) : x=y := by
  fin_cases x <;> fin_cases y <;> simp_all [origenCicloE,destinoCicloE,Ne.symm]

private noncomputable def equivImagenE {d k : ℕ} (f : Fin d→Fin k) (h : Function.Injective f) : Fin d ≃ ↥(univ.image f) :=
  Equiv.ofBijective (fun i => ⟨f i,mem_image_of_mem _ (mem_univ _)⟩) ⟨fun _ _ he => h (congrArg Subtype.val he),fun y => by
    obtain ⟨i,_,hi⟩ := mem_image.mp y.property; exact ⟨i,Subtype.ext hi⟩⟩

theorem extiende_marcas_puntosE {d k : ℕ} (u v : Fin d→Fin k) (hu : Function.Injective u) (hv : Function.Injective v) :
    ∃ ρ : Equiv.Perm (Fin k), ∀ i, ρ (u i)=v i := by
  let eu := equivImagenE u hu
  let ev := equivImagenE v hv
  let e := eu.symm.trans ev
  refine ⟨e.extendSubtype,fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ (mem_image_of_mem _ (mem_univ i))]
  have hi : (⟨u i,mem_image_of_mem _ (mem_univ i)⟩ : ↥(univ.image u))=eu i := rfl
  rw [hi]; dsimp only [e,Equiv.trans_apply]; rw [eu.symm_apply_apply]; rfl

end Erdos725.Articulo2
