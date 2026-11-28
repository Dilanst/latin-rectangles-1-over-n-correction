import Erdos725Articulo2.CierreBF2
import Erdos725Articulo2.TerminoFino

namespace Erdos725.Articulo2

/-- Término −1/(6n), con las dos premisas de B y las condiciones de corte de la proposición. -/
theorem fino_de_R0_eDos_F2 (hR : HipR0) (hE : HipMediaEDos) : ProposicionFina :=
  proposicionFina_de_B (b_de_R0_eDos_F2 hR hE)

end Erdos725.Articulo2
