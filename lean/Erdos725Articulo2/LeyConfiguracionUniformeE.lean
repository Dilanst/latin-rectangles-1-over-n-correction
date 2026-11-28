import Erdos725Articulo2.OrdenesConfiguracionE

open Finset

namespace Erdos725.Articulo2

variable {a n : ℕ}

private theorem cuenta_ordenes (X : Type*) [Fintype X] [DecidableEq X] (h : Fintype.card X=a) :
    Fintype.card (Fin a≃X)=a.factorial := by
  classical
  let e : X≃Fin a := Fintype.equivOfCardEq (by simpa using h)
  have hh := Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin a)) e)
  simpa only [Fintype.card_perm,Fintype.card_fin] using hh

theorem card_fibra_configE (G : Soporte n) (hG : G∈soportesRegulares a n) :
    ((configuracionesSimplesE a n).filter (fun π => soporteConfigE π=G)).card = (a.factorial^n)^2 := by
  classical
  let F := ((configuracionesSimplesE a n).filter (fun π => soporteConfigE π=G))
  let e : ↥F≃FibraConfigE a G := {
    toFun := fun x => ⟨x.val,(mem_filter.mp (mem_filter.mp x.property).1).2,(mem_filter.mp x.property).2⟩
    invFun := fun x => ⟨x.val,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,x.property.1⟩,x.property.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  obtain ⟨hf,hd⟩ := (mem_filter.mp hG).2
  have huf (i : Fin n) : Fintype.card (Fin a≃↥(G i)) = a.factorial := cuenta_ordenes (↥(G i)) (by simpa using hf i)
  have hud (i : Fin n) : Fintype.card (Fin a≃ColumnasDeSimboloE G i) = a.factorial := cuenta_ordenes (ColumnasDeSimboloE G i) (by simpa using hd i)
  have h := Fintype.card_congr (e.trans (fibra_config_equivE G))
  change F.card=_ 
  rw [←Fintype.card_coe,h,Fintype.card_prod]
  simp only [OrdenFuenteE,OrdenDestinoE,Fintype.card_pi,huf,hud,prod_const,card_univ,Fintype.card_fin,sq]

theorem suma_config_simpleE (a n : ℕ) (f : Soporte n→ℝ) :
    (∑ π ∈ configuracionesSimplesE a n, f (soporteConfigE π)) =
      ((a.factorial^n:ℕ):ℝ)^2*(∑ G∈soportesRegulares a n, f G) := by
  classical
  let M := configuracionesSimplesE a n
  let S := soportesRegulares a n
  have hmaps : ∀ π∈M, soporteConfigE π∈S := fun π h => soporte_regular_configE π (mem_filter.mp h).2
  rw [←sum_fiberwise_of_maps_to hmaps]
  rw [mul_sum]
  apply sum_congr rfl; intro G hG
  have he : (∑ π∈M.filter (fun π => soporteConfigE π=G), f (soporteConfigE π)) =
      ∑ _π∈M.filter (fun π => soporteConfigE π=G), f G :=
    sum_congr rfl fun π hπ => congrArg f (mem_filter.mp hπ).2
  rw [he,sum_const,nsmul_eq_mul,card_fibra_configE G hG,Nat.cast_pow]

theorem media_config_simpleE (a n : ℕ) (f : Soporte n→ℝ) :
    (∑ π∈configuracionesSimplesE a n, f (soporteConfigE π))/((configuracionesSimplesE a n).card:ℝ)=mediaUniforme a f := by
  have hc := suma_config_simpleE a n (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  have hf : ((a.factorial^n:ℕ):ℝ)^2≠0 := by positivity
  rw [suma_config_simpleE,hc,mul_div_mul_left _ _ hf]; rfl

end Erdos725.Articulo2
