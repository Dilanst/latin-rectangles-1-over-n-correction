import Erdos725Articulo1.WickExcesoUno

open Finset Erdos725.Articulo1.Diagramas

namespace Erdos725.Articulo2

set_option maxRecDepth 2000

/-- Las quince parejas triples del vértice de valencia seis. -/
theorem wick_seis {ι α : Type*} [CommRing α] (V : ι→ι→α) (a : ι) :
    wick V 3 [a,a,a,a,a,a] = 15*V a a^3 := by
  simp [wick,eligeOcurrencia]; ring

/-- Todas las multiplicidades de los haces entre dos vértices de valencia cuatro.
Nueve de los emparejamientos dejan los vértices en componentes distintas. -/
theorem wick_cuatro_cuatro {ι α : Type*} [CommRing α] (V : ι→ι→α) (a b : ι) :
    wick V 4 [a,a,a,a,b,b,b,b] =
      9*V a a^2*V b b^2+72*V a a*V a b^2*V b b+24*V a b^4 := by
  simp [wick,eligeOcurrencia]; ring

/-- Las 45 parejas con un único enlace cruzado y las 60 con tres enlaces. -/
theorem wick_cinco_tres {ι α : Type*} [CommRing α] (V : ι→ι→α) (a b : ι) :
    wick V 4 [a,a,a,a,a,b,b,b] =
      45*V a a^2*V a b*V b b+60*V a a*V a b^3 := by
  simp [wick,eligeOcurrencia]; ring

/-- En F=(1+w)exp(−w+w²/2), el coeficiente de w⁶ incluye la identificación
de dos vértices cúbicos. Sale de la serie física antes de tomar el logaritmo. -/
theorem coeficientes_cinco_seis : phi 5=1/5 ∧ phi 6 = -1/6+(1/3)^2/2 := by
  unfold phi serieVertice
  simp only [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ,PowerSeries.coeff_rescale,PowerSeries.coeff_expand,
    PowerSeries.coeff_X,PowerSeries.coeff_one,Nat.factorial]

/-- Pesos conectados de los cuatro términos que sobreviven al centrado binario. -/
theorem pesos_principales_tres_lazos :
    -(1/6:ℚ)*15 = -5/2 ∧
    (-1/4:ℚ)^2*24/2 = 3/4 ∧
    (-1/4:ℚ)^2*72/2 = 9/4 ∧
    (1/3:ℚ)*(1/5)*60=4 := by norm_num

end Erdos725.Articulo2
