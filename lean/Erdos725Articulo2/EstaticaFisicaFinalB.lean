import Erdos725Articulo2.EstaticaPorModeloGammaB
import Erdos725Articulo2.CotaHacesFisicosB
import Erdos725Articulo2.MediaHacesTresCuatroB
import Erdos725Articulo2.IntegralModeloGammaB

namespace Erdos725.Articulo2

/-- Expansión puntual del funcional estático con un resto controlado en media absoluta sobre los rectángulos buenos. -/
theorem estatica_segunda_fisica_B : HipEstaticaSegundo :=
  estatica_desde_modelo_gamma_B (tres_lazos_de_haces_B cota_haces_fisicos_B) integral_modelo_gamma_B

/-- Coeficiente de segundo orden en la media física de la estática de los rectángulos latinos. -/
theorem media_eDos_fisica_B : HipMediaEDos :=
  media_eDos_de_estatica estatica_segunda_fisica_B

end Erdos725.Articulo2

