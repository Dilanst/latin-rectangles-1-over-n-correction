import Erdos725Articulo2.MediaDosLazosFisicos

namespace Erdos725.Articulo2

/-- Exponente polinómico de las trazas y de dos lazos en la ventana; el término de tres lazos se evalúa en s=1. -/
noncomputable def modeloGammaB (n : ℕ) (g e s : ℝ) : ℝ :=
  (s^2-1)/2*g+(s^4-1)/4*e+polDosLazos n g e s+(3*g/2+13*g^2/2+3*g^3)/(n:ℝ)^2

end Erdos725.Articulo2

