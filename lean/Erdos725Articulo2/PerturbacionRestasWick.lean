import Erdos725Articulo2.ProductosEnMedia

open Finset Erdos725.Articulo1 Erdos725.Articulo1.Diagramas Erdos725.Articulo1.VarianzaFila
open private media_suma_finita from Erdos725Articulo2.PerturbacionClaseDos

namespace Erdos725.Articulo2

private theorem suma_abs_cajas {ι : Type*} [Fintype ι] (f : ι→ℝ) {a : ℝ} (h : ∀ i, |f i|≤a) :
    |∑ i, f i|≤(Fintype.card ι:ℝ)*a :=
  (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => h i)).trans_eq (by simp))

private theorem cota_base_cajas {ι : Type*} [Fintype ι] (V : ι→ι→ℝ) {t : ℝ} (ht : 0≤t)
    (hV : ∀ i j, |V i j|≤t) :
    |baseExceso V|≤Fintype.card ι*(3/4*t^2)+(Fintype.card ι:ℝ)^2*(5/6*t^3) := by
  let h (i j : ι) := (1/3:ℝ)*V i j^3+(1/2)*V i i*V i j*V j j
  have hab (i j) : |h i j|≤5/6*t^3 := by
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_pow,abs_div,abs_one,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 1/3*t^3+1/2*t*t*t := by gcongr <;> apply hV
      _ = _ := by ring
  have hd (i) : |(-3/4:ℝ)*V i i^2|≤3/4*t^2 := by
    rw [abs_mul,abs_pow,show |(-3/4:ℝ)|=3/4 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hV ..) 2) (by norm_num)
  exact (abs_add_le ..).trans ((add_le_add (suma_abs_cajas _ hd)
    (suma_abs_cajas _ (fun i => suma_abs_cajas _ (hab i)))).trans_eq (by ring))

/-- Control de los dos monomios que se restan de la clase al pasar al
logaritmo. El primer componente estima la coincidencia diagonal, el segundo el
producto desconectado de dos contribuciones de primer orden. -/
theorem perturbacion_restas_wick {m n : ℕ} (hn : 0<n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hc : Fintype.card ι=2*n) (V W : Rect m n→ι→ι→ℝ) {a δ : ℝ} (ha : 0≤a)
    (hV : ∀ R i j, |V R i j|≤a/n) (hW : ∀ R i j, |W R i j|≤a/n)
    (hD : ∀ i j, mediaRect (fun R => |V R i j-W R i j|)≤(a/n)*δ) :
    mediaRect (fun R => |cubicaDiagonal (V R)-cubicaDiagonal (W R)|)≤5*a^3*δ/(n:ℝ)^2 ∧
    mediaRect (fun R => |(baseExceso (V R))^2/2-(baseExceso (W R))^2/2|)≤
      (3*a^2/2+10*a^3/3)*(3*a^2+10*a^3)*δ/(n:ℝ)^2 := by
  let t := a/n
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have ht : 0≤t := by dsimp [t]; positivity
  let vp (R : Rect m n) (e : ι×ι) := V R e.1 e.2
  let wp (R : Rect m n) (e : ι×ι) := W R e.1 e.2
  have hprod := perturbacion_producto_lista vp wp ht (fun R e => hV R e.1 e.2)
    (fun R e => hW R e.1 e.2) (fun e => hD e.1 e.2)
  have h2 (i : ι) : mediaRect (fun R => |V R i i^2-W R i i^2|)≤2*t^2*δ := by
    simpa [vp,wp,sq] using hprod [(i,i),(i,i)]
  have h3 (i j : ι) : mediaRect (fun R => |V R i j^3-W R i j^3|)≤3*t^3*δ := by
    simpa [vp,wp,pow_succ,mul_assoc] using hprod [(i,j),(i,j),(i,j)]
  have hmix (i j : ι) : mediaRect (fun R => |V R i i*V R i j*V R j j-W R i i*W R i j*W R j j|)≤3*t^3*δ := by
    simpa [vp,wp,mul_assoc] using hprod [(i,i),(i,j),(j,j)]
  have hdiag (i : ι) : mediaRect (fun R => |(5/6:ℝ)*V R i i^3-(5/6)*W R i i^3|)≤(5/6)*(3*t^3*δ) := by
    rw [media_diferencia_escalar,abs_of_pos (by norm_num : (0:ℝ)<5/6)]
    exact mul_le_mul_of_nonneg_left (h3 ..) (by norm_num)
  constructor
  · apply (media_suma_finita univ _ _ (fun i _ => hdiag i)).trans_eq
    simp only [card_univ,hc,Nat.cast_mul,Nat.cast_ofNat,t]; field_simp; ring
  let f (A : Rect m n→ι→ι→ℝ) (R : Rect m n) := ∑ i, (-3/4:ℝ)*A R i i^2
  let h (A : Rect m n→ι→ι→ℝ) (i j : ι) (R : Rect m n) :=
    (1/3:ℝ)*A R i j^3+(1/2)*(A R i i*A R i j*A R j j)
  let z (A : Rect m n→ι→ι→ℝ) (R : Rect m n) := ∑ i, ∑ j, h A i j R
  have hf (i : ι) : mediaRect (fun R => |(-3/4:ℝ)*V R i i^2-(-3/4)*W R i i^2|)≤(3/4)*(2*t^2*δ) := by
    rw [media_diferencia_escalar,show |(-3/4:ℝ)|=3/4 by norm_num]
    exact mul_le_mul_of_nonneg_left (h2 i) (by norm_num)
  have hz (i j : ι) : mediaRect (fun R => |h V i j R-h W i j R|)≤(5/6)*(3*t^3*δ) := by
    apply (media_diferencia_suma ..).trans
    rw [media_diferencia_escalar,media_diferencia_escalar,abs_of_pos (by norm_num : (0:ℝ)<1/3),abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (h3 i j) (by norm_num))
      (mul_le_mul_of_nonneg_left (hmix i j) (by norm_num))).trans_eq (by ring)
  have hz' (i) := media_suma_finita univ _ _ (fun j _ => hz i j)
  have hident (A : Rect m n→ι→ι→ℝ) (R) : baseExceso (A R)=f A R+z A R := by
    dsimp only [f,z,h,baseExceso]; simp only [mul_assoc]
  have hbase : mediaRect (fun R => |baseExceso (V R)-baseExceso (W R)|)≤(3*a^2+10*a^3)*δ/n := by
    simp only [hident]
    apply (media_diferencia_suma ..).trans
    apply (add_le_add (media_suma_finita univ _ _ (fun i _ => hf i))
      (media_suma_finita univ _ _ (fun i _ => hz' i))).trans_eq
    simp only [card_univ,hc,Nat.cast_mul,Nat.cast_ofNat,t]; field_simp; ring
  let k := (3*a^2/2+10*a^3/3)/n
  have hu (A : Rect m n→ι→ι→ℝ) (he : ∀ R i j, |A R i j|≤a/n) (R : Rect m n) :
      |baseExceso (A R)|≤k := by
    apply (cota_base_cajas _ ht (he R)).trans_eq
    simp only [hc,Nat.cast_mul,Nat.cast_ofNat,t,k]; field_simp; ring
  have hpoint (R : Rect m n) : |(baseExceso (V R))^2/2-(baseExceso (W R))^2/2|≤
      k*|baseExceso (V R)-baseExceso (W R)| := by
    let x := baseExceso (V R)
    let y := baseExceso (W R)
    change |x^2/2-y^2/2|≤k*|x-y|
    rw [show x^2/2-y^2/2=(x+y)/2*(x-y) by ring,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (div_le_div_of_nonneg_right ((abs_add_le x y).trans (add_le_add (hu V hV R) (hu W hW R))) (by norm_num)).trans_eq (by ring)
  apply (mediaRect_monoF2 hpoint).trans
  rw [mediaRect_escalarF2]
  exact (mul_le_mul_of_nonneg_left hbase (by dsimp [k]; positivity)).trans_eq (by dsimp [k]; ring)

end Erdos725.Articulo2
