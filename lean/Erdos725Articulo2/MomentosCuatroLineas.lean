import Erdos725Articulo1.WickSimetrico

open Finset Matrix MvPolynomial Erdos725.Articulo1.Diagramas

namespace Erdos725.Articulo2

noncomputable def monomioCuatroLineas {ι : Type*} (a b c d : ι) (i j k l : ℕ) : MvPolynomial ι ℝ :=
  X a^i*X b^j*X c^k*X d^l

/-- La recurrencia de Wick agrupa las ocurrencias de la misma línea antes
de la enumeración. La valencia residual aparece como multiplicidad del enlace. -/
theorem momento_extra_cuatro {ι : Type*} (V : ι→ι→ℝ) (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (hL : ∀ a q, L (X a*q)=L (derivaFila V a q)) (a b c d x : ι) (i j k l : ℕ) :
    let m := monomioCuatroLineas a b c d
    L (X x*m i j k l)=
      i*V x a*L (m (i-1) j k l)+j*V x b*L (m i (j-1) k l)+
      k*V x c*L (m i j (k-1) l)+l*V x d*L (m i j k (l-1)) := by
  let m := monomioCuatroLineas a b c d
  have he : derivaFila V x (m i j k l)=
      C ((i:ℝ)*V x a)*m (i-1) j k l+C ((j:ℝ)*V x b)*m i (j-1) k l+
      C ((k:ℝ)*V x c)*m i j (k-1) l+C ((l:ℝ)*V x d)*m i j k (l-1) := by
    simp only [m,monomioCuatroLineas,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,derivaFila,
      mkDerivation_X,nsmul_eq_mul,map_mul,map_natCast]
    ring
  change L (X x*m i j k l)=_
  rw [hL,he]
  simp only [map_add,C_mul',map_smul,smul_eq_mul]
  rfl

noncomputable def valorCuatroLineas {ι : Type*} (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (a b c d : ι) (i j k l : ℕ) := L (monomioCuatroLineas a b c d i j k l)

theorem reducir_valencia_0 {ι : Type*} (V : ι→ι→ℝ) (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (h : ∀ a q, L (X a*q)=L (derivaFila V a q)) (a b c d : ι) (i j k l : ℕ) :
    let m := valorCuatroLineas L a b c d
    m (i+1) j k l=
      i*V a a*m (i-1) j k l+j*V a b*m i (j-1) k l+
      k*V a c*m i j (k-1) l+l*V a d*m i j k (l-1) := by
  have hh := momento_extra_cuatro V L h a b c d a i j k l
  apply (congrArg L _).trans hh
  dsimp only [monomioCuatroLineas]
  rw [pow_succ']
  ring

theorem reducir_valencia_1 {ι : Type*} (V : ι→ι→ℝ) (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (h : ∀ a q, L (X a*q)=L (derivaFila V a q)) (a b c d : ι) (i j k l : ℕ) :
    let m := valorCuatroLineas L a b c d
    m i (j+1) k l=
      i*V b a*m (i-1) j k l+j*V b b*m i (j-1) k l+
      k*V b c*m i j (k-1) l+l*V b d*m i j k (l-1) := by
  have hh := momento_extra_cuatro V L h a b c d b i j k l
  apply (congrArg L _).trans hh
  dsimp only [monomioCuatroLineas]
  rw [pow_succ']
  ring

theorem reducir_valencia_2 {ι : Type*} (V : ι→ι→ℝ) (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (h : ∀ a q, L (X a*q)=L (derivaFila V a q)) (a b c d : ι) (i j k l : ℕ) :
    let m := valorCuatroLineas L a b c d
    m i j (k+1) l=
      i*V c a*m (i-1) j k l+j*V c b*m i (j-1) k l+
      k*V c c*m i j (k-1) l+l*V c d*m i j k (l-1) := by
  have hh := momento_extra_cuatro V L h a b c d c i j k l
  apply (congrArg L _).trans hh
  dsimp only [monomioCuatroLineas]
  rw [pow_succ']
  ring

theorem reducir_valencia_3 {ι : Type*} (V : ι→ι→ℝ) (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (h : ∀ a q, L (X a*q)=L (derivaFila V a q)) (a b c d : ι) (i j k l : ℕ) :
    let m := valorCuatroLineas L a b c d
    m i j k (l+1)=
      i*V d a*m (i-1) j k l+j*V d b*m i (j-1) k l+
      k*V d c*m i j (k-1) l+l*V d d*m i j k (l-1) := by
  have hh := momento_extra_cuatro V L h a b c d d i j k l
  apply (congrArg L _).trans hh
  dsimp only [monomioCuatroLineas]
  rw [pow_succ']
  ring

end Erdos725.Articulo2
