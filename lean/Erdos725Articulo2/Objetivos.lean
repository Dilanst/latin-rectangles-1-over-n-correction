import Erdos725Articulo2.CierreFinoF2
import Erdos725Articulo2.CierreBF2
import Erdos725Articulo2.CierreApF2
import Erdos725Articulo2.DCondicional
import Erdos725Articulo2.ExtensionFija
import Erdos725Articulo2.EquivalenciaCentral
import Erdos725Articulo2.SublinealFina
import Erdos725Articulo2.Enunciados

namespace Erdos725.Articulo2

theorem ap_condicional (_h : HipR0) : TeoremaAp := ap_de_R0_F2 _h

theorem b_condicional (_h : HipR0) (_e : HipMediaEDos) : TeoremaB := b_de_R0_eDos_F2 _h _e

theorem sp_condicional (_h : HipLestrellaCero) : TeoremaSp := sublineal_fina_condicional _h

theorem c_condicional : ObjetivoC := equivalencia_central

theorem d_condicional : ObjetivoD := dos_filas_condicional

theorem e_condicional : ObjetivoE := extension_fija_condicional

theorem fino_condicional (_h : HipR0) (_e : HipMediaEDos) : ProposicionFina := fino_de_R0_eDos_F2 _h _e

end Erdos725.Articulo2
