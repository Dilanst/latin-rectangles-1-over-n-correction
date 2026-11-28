import Erdos725Articulo2.CuadriculaDePuntosE
import Erdos725Articulo2.CeldaCuadrupleConfigE

open Finset

namespace Erdos725.Articulo2

variable {a n : ℕ}

theorem representa_puertosE (w : PuertosCuatroE a) (hw : w∈opcionesPuertosE a) {i j s t : Fin n} (hij : i≠j) (hst : s≠t) :
    ∃ (S : Finset (Fin (n*a))) (ρ : Equiv.Perm (Fin (n*a))), S.card=4 ∧ marcasSimplesE (grupoPuntoE n a) S ρ ∧
      ∀ π : BiyConfigE n a, realizaPuertosE w i j s t π ↔ etiquetaConfigE n a π∈permutacionesPrescritas S ρ := by
  let e := etiquetaPuntoE n a
  let u := fun k => e (origenCicloE i j w k)
  let v := fun k => e (destinoCicloE s t w k)
  obtain ⟨hu,hv⟩ := inyectivas_puertosE w hw hij hst
  have h₁ : Function.Injective u := e.injective.comp hu
  have h₂ : Function.Injective v := e.injective.comp hv
  obtain ⟨ρ,hρ⟩ := extiende_marcas_puntosE u v h₁ h₂
  let S := univ.image u
  have hS : S.card=4 := by simp [S,card_image_of_injective _ h₁]
  refine ⟨S,ρ,hS,?_,?_⟩
  · intro x hx y hy hxy hg hd
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hy
    rw [hρ,hρ] at hd
    have hk := punto_identifica_aristaE w hij hst k l (by simpa only [u,e,grupo_etiquetaE] using hg)
      (by simpa only [v,e,grupo_etiquetaE] using hd)
    exact hxy (congrArg u hk)
  · intro π
    constructor
    · intro hp
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x hx; obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      rw [hρ]; change etiquetaConfigE n a π (e (origenCicloE i j w k))=e (destinoCicloE s t w k)
      rw [etiquetaConfig_aplicaE,(hp k)]
    · intro hp k
      have hh := (mem_filter.mp hp).2 (u k) (mem_image_of_mem _ (mem_univ _))
      rw [hρ] at hh
      change etiquetaConfigE n a π (e (origenCicloE i j w k))=e (destinoCicloE s t w k) at hh
      rw [etiquetaConfig_aplicaE] at hh; exact e.injective hh

theorem masa_ciclo_puntosE (hO : HipONeilSimpleE) (a : ℕ) (ha : 2 ≤ a) :
    ∃ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, N ≤ n → ∀ w∈opcionesPuertosE a,
      ∀ i j s t : Fin n, i≠j → s≠t →
        |((n:ℝ)*a)^4*proporcion (univ.filter (realizaPuertosE w i j s t)) (configuracionesSimplesE a n)-1| ≤ K/n := by
  classical
  obtain ⟨N,K,hK,h⟩ := cuatro_config_etiquetasE hO a ha
  refine ⟨N,K,hK,?_⟩
  intro n hn w hw i j s t hij hst
  obtain ⟨S,ρ,h4,hs,hπ⟩ := representa_puertosE w hw hij hst
  have he := proporcion_equivE (etiquetaConfigE n a) (univ.filter (realizaPuertosE w i j s t)) (configuracionesSimplesE a n)
    (permutacionesPrescritas S ρ) (muestrasSimplesEtiquetasE (grupoPuntoE n a))
    (fun π => by simpa only [mem_filter,mem_univ,true_and] using hπ π)
    (fun π => by simpa only [configuracionesSimplesE,muestrasSimplesEtiquetasE,mem_filter,mem_univ,true_and] using (simple_bajo_etiquetaE π).symm)
  rw [he]
  exact h n hn S ρ h4 hs

end Erdos725.Articulo2
