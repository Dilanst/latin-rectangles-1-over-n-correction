import Erdos725Articulo2.FaltasCinco

open Finset
namespace Erdos725.Articulo2
namespace GrafoAristas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Caminos de longitud k desde v hasta u, sin repetición de vértices y con
todos los vértices en S. La meta u se reserva para el último paso. -/
def llegadas (G : GrafoAristas V) : ℕ → Finset V → V → V → ℕ
  | 0, _, _, _ => 0
  | 1, S, v, u => if u ∈ G.vecinos v ∩ S.erase v then 1 else 0
  | k+2, S, v, u => ∑ w ∈ (G.vecinos v ∩ S.erase v).erase u, G.llegadas (k+1) (S.erase v) w u

private theorem disponibles_erase (G : GrafoAristas V) (S : Finset V) (v u : V) :
    G.vecinos v ∩ (S.erase u).erase v=(G.vecinos v ∩ S.erase v).erase u := by
  ext w
  simp only [mem_inter,mem_erase]; tauto

theorem faltas_tras_borrar (G : GrafoAristas V) (a h : ℕ) (S : Finset V) (v u : V) (d e : ℕ) (hd : d≤e) :
    G.faltasNivel a h (S.erase u) v d ≤ G.faltasNivel a h S v e+G.llegadas h S v u := by
  induction h generalizing S v d e with
  | zero => simp [faltasNivel,llegadas]
  | succ h ih =>
    cases h with
    | zero =>
      rw [faltasNivel,faltasNivel,llegadas,G.disponibles_erase]
      split
      next hu => rw [card_erase_of_mem hu]; omega
      next hu => rw [erase_eq_of_notMem hu]; omega
    | succ h =>
      let T := G.vecinos v ∩ S.erase v
      rw [faltasNivel,faltasNivel,llegadas,G.disponibles_erase,show (S.erase u).erase v=(S.erase v).erase u by ext i; simp [and_left_comm]]
      change (∑ w ∈ T.erase u, G.faltasNivel a (h+1) ((S.erase v).erase u) w (a-1)) ≤
        (∑ w ∈ T, G.faltasNivel a (h+1) (S.erase v) w (a-1))+
        (∑ w ∈ T.erase u, G.llegadas (h+1) (S.erase v) w u)
      calc
        _ ≤ ∑ w ∈ T.erase u, (G.faltasNivel a (h+1) (S.erase v) w (a-1)+G.llegadas (h+1) (S.erase v) w u) :=
          sum_le_sum (fun w _ => ih (S.erase v) w (a-1) (a-1) le_rfl)
        _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add_right (sum_le_sum_of_subset_of_nonneg (erase_subset u T)
          (fun _ _ _ => Nat.zero_le _)) _

/-- Ciclos simples dirigidos con una raíz distinguida; se escoge la primera
arista y se regresa por un camino simple hasta la raíz. -/
def ciclosOrientados (G : GrafoAristas V) (k : ℕ) : ℕ :=
  if 3≤k then ∑ v : V, ∑ w ∈ G.vecinos v, G.llegadas (k-1) univ w v else 0

theorem faltas_total_paso (G : GrafoAristas V) {a : ℕ} (hg : ∀ u, (G.vecinos u).card=a) (h : ℕ) (hh : 2≤h) :
    (∑ v : V, G.faltasNivel a (h+1) univ v a) ≤ a*(∑ v : V, G.faltasNivel a h univ v a)+G.ciclosOrientados (h+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
  have hp (v : V) : G.faltasNivel a (k+2) univ v a ≤ ∑ w ∈ G.vecinos v,
      (G.faltasNivel a (k+1) univ w a+G.llegadas (k+1) univ w v) := by
    rw [faltasNivel,G.iniciales]
    exact sum_le_sum (fun w _ => G.faltas_tras_borrar a _ univ w v _ _ (Nat.sub_le _ _))
  calc
    _ ≤ _ := sum_le_sum (fun v _ => hp v)
    _ = _ := by
      simp only [sum_add_distrib,ciclosOrientados,if_pos (by omega : 3≤k+1+1),Nat.add_sub_cancel]
      rw [suma_sobre_vecinos G hg]

private def ladoTras : ℕ → Bool → Bool
  | 0, b => b
  | k+1,b => !(ladoTras k b)

private theorem tras_not (k : ℕ) (b : Bool) : ladoTras k (!b)=!(ladoTras k b) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ladoTras,ih]

private theorem tras_par (k : ℕ) (b : Bool) : ladoTras (2*k) b=b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ]; simp [ladoTras,ih]

theorem llegadas_imponen_lado (G : GrafoAristas V) (c : V → Bool)
    (hc : ∀ v w, w ∈ G.vecinos v → c w=!(c v)) (h : ℕ) (S : Finset V) (v u : V) (hpos : 0<G.llegadas h S v u) :
    c u=ladoTras h (c v) := by
  induction h generalizing S v with
  | zero => simp [llegadas] at hpos
  | succ k ih =>
    cases k with
    | zero =>
      rw [llegadas] at hpos
      split at hpos
      next hh => exact hc _ _ (mem_inter.mp hh).1
      next => contradiction
    | succ k =>
      rw [llegadas] at hpos
      obtain ⟨w,hw,hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hpos
      rw [ih _ _ hp,hc _ _ (mem_inter.mp (mem_of_mem_erase hw)).1,tras_not]
      rfl

theorem ciclosOrientados_impares (G : GrafoAristas V) (c : V → Bool)
    (hc : ∀ v w, w ∈ G.vecinos v → c w=!(c v)) (k : ℕ) : G.ciclosOrientados (2*k+1)=0 := by
  rw [ciclosOrientados]
  split
  · apply sum_eq_zero
    intro v _
    apply sum_eq_zero
    intro w hw
    by_contra! hn
    have he := G.llegadas_imponen_lado c hc (2*k) univ w v (by simpa using Nat.pos_of_ne_zero hn)
    rw [tras_par,hc _ _ hw] at he
    cases h : c v <;> simp [h] at he
  · rfl

end GrafoAristas

def ladoSoporte {n : ℕ} : VerticeSoporte n → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem lado_soporte_alterno {n : ℕ} (G : Soporte n) (v w : VerticeSoporte n)
    (hw : w ∈ (grafoSoporte G).vecinos v) : ladoSoporte w=!(ladoSoporte v) := by
  cases v <;> cases w <;> simp_all [vecinos_columna,vecinos_simbolo,ladoSoporte]

/-- Número de ciclos simples de longitud 2l. Cada ciclo tiene 2l raíces
y dos sentidos de recorrido. -/
noncomputable def ciclosPares {n : ℕ} (G : Soporte n) (l : ℕ) : ℝ :=
  ((grafoSoporte G).ciclosOrientados (2*l) : ℝ)/(4*l)

end Erdos725.Articulo2
