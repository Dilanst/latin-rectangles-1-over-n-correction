import Erdos725Articulo2.MediaEspectralFina
import Erdos725Articulo2.MomentoCiclicoFinal
import Erdos725Articulo2.VarEpsilonFisicaF2
import Erdos725Articulo2.E2Estatica
import Erdos725Articulo2.EstabilidadCoeficiente

namespace Erdos725.Articulo2

/-- Las dos entradas de B, en su firma aprobada [intro.tex, 44–55]. -/
theorem b_de_R0_eDos_F2 (hR : HipR0) (hE : HipMediaEDos) : TeoremaB :=
  b_de_momentos_fisicos hR hE (var_epsilon_fisica_de_R0_F2 hR) momento_ciclico_principal_F2

theorem b_de_media_estatica (hE : HipMediaEDos) : TeoremaB := b_de_R0_eDos_F2 R0 hE

theorem b_de_estatica_segunda (hS : HipEstaticaSegundo) : TeoremaB :=
  b_de_media_estatica (media_eDos_de_estatica hS)

end Erdos725.Articulo2
