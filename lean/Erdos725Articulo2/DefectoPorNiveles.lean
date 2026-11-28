import Erdos725Articulo2.MayoranteFaltas
import Erdos725Articulo2.CierresCaminoSimple
import Erdos725Articulo2.CuadrilaterosFisicos

open Finset PowerSeries
namespace Erdos725.Articulo2
namespace GrafoAristas

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem defecto_por_nivel (G : GrafoAristas V) {a : ℕ} (hg : ∀ u, (G.vecinos u).card≤a)
    (r : ℕ) (S : Finset V) (v : V) (hv : v∈S) (d : ℕ) (hda : d≤a) (hd : (G.vecinos v ∩ S.erase v).card≤d) :
    (vueltasRegulares a r d : ℝ)-G.vueltasRaiz r S v ≤
      ∑ h ∈ range (r+1), (4:ℝ)^r*(a:ℝ)^(r-h)*G.faltasNivel a h S v d := by
  have he := G.delta_menor_mayorante hg S v hv d hda hd r
  rw [G.coeff_delta,G.mayorante_por_nivel,map_sum] at he
  let f (j : ℕ) := (4:ℝ)^r*(a:ℝ)^(r-(j+1))*G.faltasNivel a (j+1) S v d
  have h1 (j : ℕ) : coeff r ((G.faltasNivel a (j+1) S v d:PowerSeries ℝ)*(pasoMarcado a)^(j+1)*catalanEscalado a) ≤
      if j+1≤r then f j else 0 := by
    rw [mul_assoc,show (G.faltasNivel a (j+1) S v d:PowerSeries ℝ)=C (G.faltasNivel a (j+1) S v d:ℝ) by simp,
      coeff_C_mul,mul_comm]
    have hh := mul_le_mul_of_nonneg_right (coef_marca_escalada a j r) (Nat.cast_nonneg (α:=ℝ) (G.faltasNivel a (j+1) S v d))
    split_ifs at hh ⊢ <;> simpa [f] using hh
  have h2 : (range S.card).filter (fun j => j+1≤r) ⊆ range r := by
    intro j hj
    exact mem_range.mpr (by have hh := (mem_filter.mp hj).2; omega)
  apply he.trans ((sum_le_sum (fun j _ => h1 j)).trans ?_)
  rw [← sum_filter]
  apply (sum_le_sum_of_subset_of_nonneg h2 (fun j _ _ => by dsimp [f]; positivity)).trans
  rw [sum_range_succ']
  simp [f,faltasNivel]

theorem faltas_acotadas_ciclos (G : GrafoAristas V) {a : ℕ} (hg : ∀ u, (G.vecinos u).card=a)
    (ht : G.SinTriangulos) (h : ℕ) :
    (∑ v : V, G.faltasNivel a h univ v a) ≤
      ∑ j ∈ range (h+1), a^(h-j)*G.ciclosOrientados j := by
  have small (k : ℕ) (hk : k≤2) (v : V) : G.faltasNivel a k univ v a=0 := by
    cases k with
    | zero => rfl
    | succ k =>
      have hc := G.tres_niveles_completos hg ht v
      have hh := G.primer_defecto (fun u => (hg u).le) k univ v a (by rw [G.iniciales,hg])
        (G.nivelesCompletos_mono (by omega : k≤3) hc)
      rw [G.vueltas_completas a (k+1) univ v a (G.nivelesCompletos_mono (by omega) hc)] at hh
      omega
  induction h with
  | zero => simp [faltasNivel]
  | succ h ih =>
    by_cases hh : 2≤h
    · apply (G.faltas_total_paso hg h hh).trans
      rw [sum_range_succ,Nat.sub_self,pow_zero,one_mul]
      apply Nat.add_le_add_right
      apply (Nat.mul_le_mul_left a ih).trans
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hpow : h+1-j=(h-j)+1 := by have h := mem_range.mp hj; omega
      rw [hpow,pow_succ]
      exact (by ring_nf : a*(a^(h-j)*G.ciclosOrientados j)=(a^(h-j)*a)*G.ciclosOrientados j).le
    · simp [small (h+1) (by omega)]

end GrafoAristas

theorem ciclosPares_dos {n : ℕ} (G : Soporte n) : ciclosPares G 2=ciclosCuatro G := by
  let H := grafoSoporte G
  have he (v : VerticeSoporte n) : (∑ w ∈ H.vecinos v, H.llegadas 3 univ w v)=H.cuadrilateros v := by
    rw [GrafoAristas.cuadrilateros]
    apply sum_congr rfl
    intro w hw
    rw [GrafoAristas.llegadas,H.iniciales]
    apply sum_congr rfl
    intro y hy
    rw [GrafoAristas.llegadas,H.siguientes]
    let T := (H.vecinos y).erase w
    let f (z : VerticeSoporte n) := if v ∈ H.vecinos z then 1 else 0
    have hh (z : VerticeSoporte n) (_ : z ∈ T.erase v) : H.llegadas 1 ((univ.erase w).erase y) z v=f z := by
      rw [GrafoAristas.llegadas]
      have hwv := ((H.vecinos_iff _ _).mp hw).1.symm
      have hyv := (mem_erase.mp hy).1.symm
      by_cases hvz : v ∈ H.vecinos z
      · have hzv := ((H.vecinos_iff _ _).mp hvz).1
        simp [f,hvz,hwv,hyv,hzv]
      · simp [f,hvz]
    rw [sum_congr rfl hh]
    change (∑ z ∈ T.erase v, f z)=∑ z ∈ T, f z
    by_cases hv : v∈T
    · have hf : f v=0 := if_neg (H.no_es_vecino v)
      simpa only [hf,add_zero] using sum_erase_add T f hv
    · rw [erase_eq_of_notMem hv]
  have ho : H.ciclosOrientados 4=8*ciclosCuatro G := by
    rw [GrafoAristas.ciclosOrientados,if_pos (by decide : 3≤4)]
    change (∑ v : VerticeSoporte n, ∑ w ∈ H.vecinos v, H.llegadas 3 univ w v)=_
    rw [sum_congr rfl (fun v _ => he v)]
    exact cuadrilateros_total G
  change (H.ciclosOrientados 4:ℝ)/(4*2)=ciclosCuatro G
  rw [ho,Nat.cast_mul,Nat.cast_ofNat]
  ring

end Erdos725.Articulo2
