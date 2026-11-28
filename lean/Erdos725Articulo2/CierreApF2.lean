import Erdos725Articulo2.MediaBernoulliFila
import Erdos725Articulo2.MediaEpsilonOrdenDosF2
import Erdos725Articulo2.VarianzaConstanteF2

namespace Erdos725.Articulo2

/-- La media física de ε con resto de orden n⁻², bajo R0 [momentos_d.tex, cor:eps3]. -/
theorem media_epsilon_orden_dos_de_R0 (hR0 : HipR0) : MediaEpsilonOrdenDos :=
  media_epsilon_de_varianza_constanteF2 fun _ hc0 hc =>
    varianza_constante_de_VfilaF2 hR0 hc0 hc (media_Vfila_F2 hc0 hc)

/-- Teorema A′ bajo la hipótesis R0 del artículo 2. -/
theorem ap_de_R0_F2 (hR0 : HipR0) : TeoremaAp :=
  Ap_de_media_epsilon (media_epsilon_orden_dos_de_R0 hR0)

end Erdos725.Articulo2
