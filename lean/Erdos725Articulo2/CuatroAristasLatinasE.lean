import Erdos725Articulo2.CeldaCuadrupleLatinaE
import Erdos725Articulo2.ColoresCuatroE

open Finset Erdos725.Articulo1

namespace Erdos725.Articulo2

variable {a n : ℕ}

def realizaCicloE (p : ColoresCuatroE a) (i j s t : Fin n) (R : Fin a→Equiv.Perm (Fin n)) : Prop :=
  R p.1.1 i=s ∧ R p.1.2 i=t ∧ R p.2.1 j=s ∧ R p.2.2 j=t

instance (p : ColoresCuatroE a) (i j s t : Fin n) (R : Fin a→Equiv.Perm (Fin n)) :
    Decidable (realizaCicloE p i j s t R) := by unfold realizaCicloE; infer_instance

private theorem extiende_dos_puntos {i j s t : Fin n} (hij : i≠j) (hst : s≠t) :
    ∃ π : Equiv.Perm (Fin n), π i=s ∧ π j=t := by
  let σ := Equiv.swap i s
  have hσ : σ i=s := Equiv.swap_apply_left .. 
  let π := imponerImagen j t σ
  refine ⟨π,?_,by simp [π,imponerImagen]⟩
  have hz : i≠σ.symm t := fun he => hst (hσ.symm.trans (σ.eq_symm_apply.mp he))
  simpa only [π,imponerImagen,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hij hz] using hσ

/-- Traducción de una coloración propia a cuatro celdas distintas y compatibles. -/
theorem presenta_cicloE (p : ColoresCuatroE a) (hp : propioCuatroE p) (i j s t : Fin n) (hij : i≠j) (hst : s≠t) :
    ∃ (P : Finset (Fin a×Fin n)) (ρ : Fin a→Equiv.Perm (Fin n)), P.card=4 ∧
      compatiblesFilasE (columnasMarcadasE P) ρ ∧
      muestraMarcadaE P ρ=univ.filter (realizaCicloE p i j s t) := by
  obtain ⟨⟨p,q⟩,r,v⟩ := p
  obtain ⟨hpq,hpr,hqv,hrv⟩ := hp
  obtain ⟨π,hπi,hπj⟩ := extiende_dos_puntos hij hst
  obtain ⟨σ,hσi,hσj⟩ := extiende_dos_puntos hij hst.symm
  let ρ (x : Fin a) := if x=p ∨ x=v then π else σ
  have h0 : ρ p i=s := by simp [ρ,hπi]
  have h1 : ρ q i=t := by simp [ρ,hpq.symm,hqv,hσi]
  have h2 : ρ r j=s := by simp [ρ,hpr.symm,hrv,hσj]
  have h3 : ρ v j=t := by simp [ρ,hπj]
  let P : Finset (Fin a×Fin n) := {(p,i),(q,i),(r,j),(v,j)}
  have hP : P.card=4 := by simp [P,hpq,hij,hrv]
  have hmem (b : Fin a) (x : Fin n) : x∈columnasMarcadasE P b ↔
      (b=p ∧ x=i) ∨ (b=q ∧ x=i) ∨ (b=r ∧ x=j) ∨ (b=v ∧ x=j) := by simp [columnasMarcadasE,P]
  refine ⟨P,ρ,hP,?_,?_⟩
  · intro b c hbc x hb hc
    rw [hmem] at hb hc
    rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hc with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp_all <;> exact Ne.symm hst
  · ext R; simp only [muestraMarcadaE,mem_filter,mem_univ,true_and,realizaCicloE]
    constructor
    · intro h
      exact ⟨(h p i ((hmem ..).mpr (Or.inl ⟨rfl,rfl⟩))).trans h0,
        (h q i ((hmem ..).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)))).trans h1,
        (h r j ((hmem ..).mpr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))).trans h2,
        (h v j ((hmem ..).mpr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))).trans h3⟩
    · rintro ⟨a₀,a₁,a₂,a₃⟩ b x hx
      rcases (hmem b x).mp hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all

theorem masa_ciclo_coloreado_latinoE (a : ℕ) (ha : 1 ≤ a) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N ≤ n → ∀ (p : ColoresCuatroE a), propioCuatroE p →
      ∀ i j s t : Fin n, i≠j → s≠t →
      |(n:ℝ)^4*proporcion (univ.filter (realizaCicloE p i j s t)) (Lat a n)-1| ≤ C/n := by
  obtain ⟨N,C,hC,h⟩ := cuatro_entradas_latinasE a ha
  refine ⟨N,C,hC,?_⟩
  intro n hn p hp i j s t hij hst
  obtain ⟨P,ρ,hP,hcomp,ht⟩ := presenta_cicloE p hp i j s t hij hst
  rw [←ht]; exact h n hn P ρ hP hcomp

end Erdos725.Articulo2
