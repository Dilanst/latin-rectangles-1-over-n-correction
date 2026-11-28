import Erdos725Articulo2.MomentosCuatroLineas

open Matrix MvPolynomial Erdos725.Articulo1.Diagramas

namespace Erdos725.Articulo2

noncomputable def polWick4330 {ι : Type*} (V : ι→ι→ℝ) (a b c _d : ι) : ℝ :=
  27*(V a a)^2*(V b b)*(V b c)*(V c c)+
      18*(V a a)^2*(V b c)^3+
      108*(V a a)*(V a b)^2*(V b c)*(V c c)+
      108*(V a a)*(V a b)*(V a c)*(V b b)*(V c c)+
      216*(V a a)*(V a b)*(V a c)*(V b c)^2+
      108*(V a a)*(V a c)^2*(V b b)*(V b c)+
      72*(V a b)^3*(V a c)*(V c c)+
      216*(V a b)^2*(V a c)^2*(V b c)+
      72*(V a b)*(V a c)^3*(V b b)

noncomputable def polWick3333 {ι : Type*} (V : ι→ι→ℝ) (a b c d : ι) : ℝ :=
  81*(V a a)*(V a b)*(V b b)*(V c c)*(V c d)*(V d d)+
      54*(V a a)*(V a b)*(V b b)*(V c d)^3+
      162*(V a a)*(V a b)*(V b c)^2*(V c d)*(V d d)+
      162*(V a a)*(V a b)*(V b c)*(V b d)*(V c c)*(V d d)+
      324*(V a a)*(V a b)*(V b c)*(V b d)*(V c d)^2+
      162*(V a a)*(V a b)*(V b d)^2*(V c c)*(V c d)+
      162*(V a a)*(V a c)*(V b b)*(V b c)*(V c d)*(V d d)+
      81*(V a a)*(V a c)*(V b b)*(V b d)*(V c c)*(V d d)+
      162*(V a a)*(V a c)*(V b b)*(V b d)*(V c d)^2+
      162*(V a a)*(V a c)*(V b c)^2*(V b d)*(V d d)+
      324*(V a a)*(V a c)*(V b c)*(V b d)^2*(V c d)+
      54*(V a a)*(V a c)*(V b d)^3*(V c c)+
      81*(V a a)*(V a d)*(V b b)*(V b c)*(V c c)*(V d d)+
      162*(V a a)*(V a d)*(V b b)*(V b c)*(V c d)^2+
      162*(V a a)*(V a d)*(V b b)*(V b d)*(V c c)*(V c d)+
      54*(V a a)*(V a d)*(V b c)^3*(V d d)+
      324*(V a a)*(V a d)*(V b c)^2*(V b d)*(V c d)+
      162*(V a a)*(V a d)*(V b c)*(V b d)^2*(V c c)+
      54*(V a b)^3*(V c c)*(V c d)*(V d d)+
      36*(V a b)^3*(V c d)^3+
      324*(V a b)^2*(V a c)*(V b c)*(V c d)*(V d d)+
      162*(V a b)^2*(V a c)*(V b d)*(V c c)*(V d d)+
      324*(V a b)^2*(V a c)*(V b d)*(V c d)^2+
      162*(V a b)^2*(V a d)*(V b c)*(V c c)*(V d d)+
      324*(V a b)^2*(V a d)*(V b c)*(V c d)^2+
      324*(V a b)^2*(V a d)*(V b d)*(V c c)*(V c d)+
      162*(V a b)*(V a c)^2*(V b b)*(V c d)*(V d d)+
      324*(V a b)*(V a c)^2*(V b c)*(V b d)*(V d d)+
      324*(V a b)*(V a c)^2*(V b d)^2*(V c d)+
      162*(V a b)*(V a c)*(V a d)*(V b b)*(V c c)*(V d d)+
      324*(V a b)*(V a c)*(V a d)*(V b b)*(V c d)^2+
      324*(V a b)*(V a c)*(V a d)*(V b c)^2*(V d d)+
      1296*(V a b)*(V a c)*(V a d)*(V b c)*(V b d)*(V c d)+
      324*(V a b)*(V a c)*(V a d)*(V b d)^2*(V c c)+
      162*(V a b)*(V a d)^2*(V b b)*(V c c)*(V c d)+
      324*(V a b)*(V a d)^2*(V b c)^2*(V c d)+
      324*(V a b)*(V a d)^2*(V b c)*(V b d)*(V c c)+
      54*(V a c)^3*(V b b)*(V b d)*(V d d)+
      36*(V a c)^3*(V b d)^3+
      162*(V a c)^2*(V a d)*(V b b)*(V b c)*(V d d)+
      324*(V a c)^2*(V a d)*(V b b)*(V b d)*(V c d)+
      324*(V a c)^2*(V a d)*(V b c)*(V b d)^2+
      324*(V a c)*(V a d)^2*(V b b)*(V b c)*(V c d)+
      162*(V a c)*(V a d)^2*(V b b)*(V b d)*(V c c)+
      324*(V a c)*(V a d)^2*(V b c)^2*(V b d)+
      54*(V a d)^3*(V b b)*(V b c)*(V c c)+
      36*(V a d)^3*(V b c)^3

/-- Los coeficientes de los momentos de valencias (4,3,3) y (3,3,3,3)
se obtienen por la recurrencia de Stein, manteniendo los enlaces agrupados. -/
theorem momentos_433_3333 {ι : Type*} (V : ι→ι→ℝ) (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (huno : L 1=1) (hL : ∀ a q, L (X a*q)=L (derivaFila V a q)) (a b c d : ι) :
    valorCuatroLineas L a b c d 4 3 3 0=polWick4330 V a b c d ∧
    valorCuatroLineas L a b c d 3 3 3 3=polWick3333 V a b c d := by
  have h0000 : valorCuatroLineas L a b c d 0 0 0 0=1 := by simp [valorCuatroLineas,monomioCuatroLineas,huno]
  have h0020 : valorCuatroLineas L a b c d 0 0 2 0=
      (V c c) := by
    have hr := reducir_valencia_2 V L hL a b c d 0 0 1 0
    dsimp only at hr
    rw [hr]
    norm_num [h0000]
  have h0130 : valorCuatroLineas L a b c d 0 1 3 0=
      3*(V b c)*(V c c) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 0 3 0
    dsimp only at hr
    rw [hr]
    norm_num [h0020]
  have h0110 : valorCuatroLineas L a b c d 0 1 1 0=
      (V b c) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 0 1 0
    dsimp only at hr
    rw [hr]
    norm_num [h0000]
  have h0220 : valorCuatroLineas L a b c d 0 2 2 0=
      (V b b)*(V c c)+
      2*(V b c)^2 := by
    have hr := reducir_valencia_1 V L hL a b c d 0 1 2 0
    dsimp only at hr
    rw [hr]
    norm_num [h0020,h0110]
    ring
  have h0330 : valorCuatroLineas L a b c d 0 3 3 0=
      9*(V b b)*(V b c)*(V c c)+
      6*(V b c)^3 := by
    have hr := reducir_valencia_1 V L hL a b c d 0 2 3 0
    dsimp only at hr
    rw [hr]
    norm_num [h0130,h0220]
    ring
  have h1230 : valorCuatroLineas L a b c d 1 2 3 0=
      6*(V a b)*(V b c)*(V c c)+
      3*(V a c)*(V b b)*(V c c)+
      6*(V a c)*(V b c)^2 := by
    have hr := reducir_valencia_0 V L hL a b c d 0 2 3 0
    dsimp only at hr
    rw [hr]
    norm_num [h0130,h0220]
    ring
  have h0200 : valorCuatroLineas L a b c d 0 2 0 0=
      (V b b) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 1 0 0
    dsimp only at hr
    rw [hr]
    norm_num [h0000]
  have h0310 : valorCuatroLineas L a b c d 0 3 1 0=
      3*(V b b)*(V b c) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 2 1 0
    dsimp only at hr
    rw [hr]
    norm_num [h0110,h0200]
    ring
  have h1320 : valorCuatroLineas L a b c d 1 3 2 0=
      3*(V a b)*(V b b)*(V c c)+
      6*(V a b)*(V b c)^2+
      6*(V a c)*(V b b)*(V b c) := by
    have hr := reducir_valencia_0 V L hL a b c d 0 3 2 0
    dsimp only at hr
    rw [hr]
    norm_num [h0220,h0310]
    ring
  have h2330 : valorCuatroLineas L a b c d 2 3 3 0=
      9*(V a a)*(V b b)*(V b c)*(V c c)+
      6*(V a a)*(V b c)^3+
      18*(V a b)^2*(V b c)*(V c c)+
      18*(V a b)*(V a c)*(V b b)*(V c c)+
      36*(V a b)*(V a c)*(V b c)^2+
      18*(V a c)^2*(V b b)*(V b c) := by
    have hr := reducir_valencia_0 V L hL a b c d 1 3 3 0
    dsimp only at hr
    rw [hr]
    norm_num [h0330,h1230,h1320]
    ring
  have h1030 : valorCuatroLineas L a b c d 1 0 3 0=
      3*(V a c)*(V c c) := by
    have hr := reducir_valencia_0 V L hL a b c d 0 0 3 0
    dsimp only at hr
    rw [hr]
    norm_num [h0020]
  have h1120 : valorCuatroLineas L a b c d 1 1 2 0=
      (V a b)*(V c c)+
      2*(V a c)*(V b c) := by
    have hr := reducir_valencia_0 V L hL a b c d 0 1 2 0
    dsimp only at hr
    rw [hr]
    norm_num [h0020,h0110]
  have h2130 : valorCuatroLineas L a b c d 2 1 3 0=
      3*(V a a)*(V b c)*(V c c)+
      6*(V a b)*(V a c)*(V c c)+
      6*(V a c)^2*(V b c) := by
    have hr := reducir_valencia_0 V L hL a b c d 1 1 3 0
    dsimp only at hr
    rw [hr]
    norm_num [h0130,h1030,h1120]
    ring
  have h1210 : valorCuatroLineas L a b c d 1 2 1 0=
      2*(V a b)*(V b c)+
      (V a c)*(V b b) := by
    have hr := reducir_valencia_0 V L hL a b c d 0 2 1 0
    dsimp only at hr
    rw [hr]
    norm_num [h0110,h0200]
  have h2220 : valorCuatroLineas L a b c d 2 2 2 0=
      (V a a)*(V b b)*(V c c)+
      2*(V a a)*(V b c)^2+
      2*(V a b)^2*(V c c)+
      8*(V a b)*(V a c)*(V b c)+
      2*(V a c)^2*(V b b) := by
    have hr := reducir_valencia_0 V L hL a b c d 1 2 2 0
    dsimp only at hr
    rw [hr]
    norm_num [h0220,h1120,h1210]
    ring
  have h3230 : valorCuatroLineas L a b c d 3 2 3 0=
      18*(V a a)*(V a b)*(V b c)*(V c c)+
      9*(V a a)*(V a c)*(V b b)*(V c c)+
      18*(V a a)*(V a c)*(V b c)^2+
      18*(V a b)^2*(V a c)*(V c c)+
      36*(V a b)*(V a c)^2*(V b c)+
      6*(V a c)^3*(V b b) := by
    have hr := reducir_valencia_0 V L hL a b c d 2 2 3 0
    dsimp only at hr
    rw [hr]
    norm_num [h1230,h2130,h2220]
    ring
  have h1300 : valorCuatroLineas L a b c d 1 3 0 0=
      3*(V a b)*(V b b) := by
    have hr := reducir_valencia_0 V L hL a b c d 0 3 0 0
    dsimp only at hr
    rw [hr]
    norm_num [h0200]
  have h2310 : valorCuatroLineas L a b c d 2 3 1 0=
      3*(V a a)*(V b b)*(V b c)+
      6*(V a b)^2*(V b c)+
      6*(V a b)*(V a c)*(V b b) := by
    have hr := reducir_valencia_0 V L hL a b c d 1 3 1 0
    dsimp only at hr
    rw [hr]
    norm_num [h0310,h1210,h1300]
    ring
  have h3320 : valorCuatroLineas L a b c d 3 3 2 0=
      9*(V a a)*(V a b)*(V b b)*(V c c)+
      18*(V a a)*(V a b)*(V b c)^2+
      18*(V a a)*(V a c)*(V b b)*(V b c)+
      6*(V a b)^3*(V c c)+
      36*(V a b)^2*(V a c)*(V b c)+
      18*(V a b)*(V a c)^2*(V b b) := by
    have hr := reducir_valencia_0 V L hL a b c d 2 3 2 0
    dsimp only at hr
    rw [hr]
    norm_num [h1320,h2220,h2310]
    ring
  have h4330 : valorCuatroLineas L a b c d 4 3 3 0=
      polWick4330 V a b c d := by
    have hr := reducir_valencia_0 V L hL a b c d 3 3 3 0
    dsimp only at hr
    rw [hr]
    norm_num [h2330,h3230,h3320,polWick4330]
    ring
  have h0002 : valorCuatroLineas L a b c d 0 0 0 2=
      (V d d) := by
    have hr := reducir_valencia_3 V L hL a b c d 0 0 0 1
    dsimp only at hr
    rw [hr]
    norm_num [h0000]
  have h0013 : valorCuatroLineas L a b c d 0 0 1 3=
      3*(V c d)*(V d d) := by
    have hr := reducir_valencia_2 V L hL a b c d 0 0 0 3
    dsimp only at hr
    rw [hr]
    norm_num [h0002]
  have h0011 : valorCuatroLineas L a b c d 0 0 1 1=
      (V c d) := by
    have hr := reducir_valencia_2 V L hL a b c d 0 0 0 1
    dsimp only at hr
    rw [hr]
    norm_num [h0000]
  have h0022 : valorCuatroLineas L a b c d 0 0 2 2=
      (V c c)*(V d d)+
      2*(V c d)^2 := by
    have hr := reducir_valencia_2 V L hL a b c d 0 0 1 2
    dsimp only at hr
    rw [hr]
    norm_num [h0002,h0011]
    ring
  have h0033 : valorCuatroLineas L a b c d 0 0 3 3=
      9*(V c c)*(V c d)*(V d d)+
      6*(V c d)^3 := by
    have hr := reducir_valencia_2 V L hL a b c d 0 0 2 3
    dsimp only at hr
    rw [hr]
    norm_num [h0013,h0022]
    ring
  have h0123 : valorCuatroLineas L a b c d 0 1 2 3=
      6*(V b c)*(V c d)*(V d d)+
      3*(V b d)*(V c c)*(V d d)+
      6*(V b d)*(V c d)^2 := by
    have hr := reducir_valencia_1 V L hL a b c d 0 0 2 3
    dsimp only at hr
    rw [hr]
    norm_num [h0013,h0022]
    ring
  have h0031 : valorCuatroLineas L a b c d 0 0 3 1=
      3*(V c c)*(V c d) := by
    have hr := reducir_valencia_2 V L hL a b c d 0 0 2 1
    dsimp only at hr
    rw [hr]
    norm_num [h0011,h0020]
    ring
  have h0132 : valorCuatroLineas L a b c d 0 1 3 2=
      3*(V b c)*(V c c)*(V d d)+
      6*(V b c)*(V c d)^2+
      6*(V b d)*(V c c)*(V c d) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 0 3 2
    dsimp only at hr
    rw [hr]
    norm_num [h0022,h0031]
    ring
  have h0233 : valorCuatroLineas L a b c d 0 2 3 3=
      9*(V b b)*(V c c)*(V c d)*(V d d)+
      6*(V b b)*(V c d)^3+
      18*(V b c)^2*(V c d)*(V d d)+
      18*(V b c)*(V b d)*(V c c)*(V d d)+
      36*(V b c)*(V b d)*(V c d)^2+
      18*(V b d)^2*(V c c)*(V c d) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 1 3 3
    dsimp only at hr
    rw [hr]
    norm_num [h0033,h0123,h0132]
    ring
  have h0103 : valorCuatroLineas L a b c d 0 1 0 3=
      3*(V b d)*(V d d) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 0 0 3
    dsimp only at hr
    rw [hr]
    norm_num [h0002]
  have h0112 : valorCuatroLineas L a b c d 0 1 1 2=
      (V b c)*(V d d)+
      2*(V b d)*(V c d) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 0 1 2
    dsimp only at hr
    rw [hr]
    norm_num [h0002,h0011]
  have h0213 : valorCuatroLineas L a b c d 0 2 1 3=
      3*(V b b)*(V c d)*(V d d)+
      6*(V b c)*(V b d)*(V d d)+
      6*(V b d)^2*(V c d) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 1 1 3
    dsimp only at hr
    rw [hr]
    norm_num [h0013,h0103,h0112]
    ring
  have h0121 : valorCuatroLineas L a b c d 0 1 2 1=
      2*(V b c)*(V c d)+
      (V b d)*(V c c) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 0 2 1
    dsimp only at hr
    rw [hr]
    norm_num [h0011,h0020]
  have h0222 : valorCuatroLineas L a b c d 0 2 2 2=
      (V b b)*(V c c)*(V d d)+
      2*(V b b)*(V c d)^2+
      2*(V b c)^2*(V d d)+
      8*(V b c)*(V b d)*(V c d)+
      2*(V b d)^2*(V c c) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 1 2 2
    dsimp only at hr
    rw [hr]
    norm_num [h0022,h0112,h0121]
    ring
  have h0323 : valorCuatroLineas L a b c d 0 3 2 3=
      18*(V b b)*(V b c)*(V c d)*(V d d)+
      9*(V b b)*(V b d)*(V c c)*(V d d)+
      18*(V b b)*(V b d)*(V c d)^2+
      18*(V b c)^2*(V b d)*(V d d)+
      36*(V b c)*(V b d)^2*(V c d)+
      6*(V b d)^3*(V c c) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 2 2 3
    dsimp only at hr
    rw [hr]
    norm_num [h0123,h0213,h0222]
    ring
  have h0231 : valorCuatroLineas L a b c d 0 2 3 1=
      3*(V b b)*(V c c)*(V c d)+
      6*(V b c)^2*(V c d)+
      6*(V b c)*(V b d)*(V c c) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 1 3 1
    dsimp only at hr
    rw [hr]
    norm_num [h0031,h0121,h0130]
    ring
  have h0332 : valorCuatroLineas L a b c d 0 3 3 2=
      9*(V b b)*(V b c)*(V c c)*(V d d)+
      18*(V b b)*(V b c)*(V c d)^2+
      18*(V b b)*(V b d)*(V c c)*(V c d)+
      6*(V b c)^3*(V d d)+
      36*(V b c)^2*(V b d)*(V c d)+
      18*(V b c)*(V b d)^2*(V c c) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 2 3 2
    dsimp only at hr
    rw [hr]
    norm_num [h0132,h0222,h0231]
    ring
  have h1333 : valorCuatroLineas L a b c d 1 3 3 3=
      27*(V a b)*(V b b)*(V c c)*(V c d)*(V d d)+
      18*(V a b)*(V b b)*(V c d)^3+
      54*(V a b)*(V b c)^2*(V c d)*(V d d)+
      54*(V a b)*(V b c)*(V b d)*(V c c)*(V d d)+
      108*(V a b)*(V b c)*(V b d)*(V c d)^2+
      54*(V a b)*(V b d)^2*(V c c)*(V c d)+
      54*(V a c)*(V b b)*(V b c)*(V c d)*(V d d)+
      27*(V a c)*(V b b)*(V b d)*(V c c)*(V d d)+
      54*(V a c)*(V b b)*(V b d)*(V c d)^2+
      54*(V a c)*(V b c)^2*(V b d)*(V d d)+
      108*(V a c)*(V b c)*(V b d)^2*(V c d)+
      18*(V a c)*(V b d)^3*(V c c)+
      27*(V a d)*(V b b)*(V b c)*(V c c)*(V d d)+
      54*(V a d)*(V b b)*(V b c)*(V c d)^2+
      54*(V a d)*(V b b)*(V b d)*(V c c)*(V c d)+
      18*(V a d)*(V b c)^3*(V d d)+
      108*(V a d)*(V b c)^2*(V b d)*(V c d)+
      54*(V a d)*(V b c)*(V b d)^2*(V c c) := by
    have hr := reducir_valencia_0 V L hL a b c d 0 3 3 3
    dsimp only at hr
    rw [hr]
    norm_num [h0233,h0323,h0332]
    ring
  have h1133 : valorCuatroLineas L a b c d 1 1 3 3=
      9*(V a b)*(V c c)*(V c d)*(V d d)+
      6*(V a b)*(V c d)^3+
      18*(V a c)*(V b c)*(V c d)*(V d d)+
      9*(V a c)*(V b d)*(V c c)*(V d d)+
      18*(V a c)*(V b d)*(V c d)^2+
      9*(V a d)*(V b c)*(V c c)*(V d d)+
      18*(V a d)*(V b c)*(V c d)^2+
      18*(V a d)*(V b d)*(V c c)*(V c d) := by
    have hr := reducir_valencia_0 V L hL a b c d 0 1 3 3
    dsimp only at hr
    rw [hr]
    norm_num [h0033,h0123,h0132]
    ring
  have h1223 : valorCuatroLineas L a b c d 1 2 2 3=
      12*(V a b)*(V b c)*(V c d)*(V d d)+
      6*(V a b)*(V b d)*(V c c)*(V d d)+
      12*(V a b)*(V b d)*(V c d)^2+
      6*(V a c)*(V b b)*(V c d)*(V d d)+
      12*(V a c)*(V b c)*(V b d)*(V d d)+
      12*(V a c)*(V b d)^2*(V c d)+
      3*(V a d)*(V b b)*(V c c)*(V d d)+
      6*(V a d)*(V b b)*(V c d)^2+
      6*(V a d)*(V b c)^2*(V d d)+
      24*(V a d)*(V b c)*(V b d)*(V c d)+
      6*(V a d)*(V b d)^2*(V c c) := by
    have hr := reducir_valencia_0 V L hL a b c d 0 2 2 3
    dsimp only at hr
    rw [hr]
    norm_num [h0123,h0213,h0222]
    ring
  have h1232 : valorCuatroLineas L a b c d 1 2 3 2=
      6*(V a b)*(V b c)*(V c c)*(V d d)+
      12*(V a b)*(V b c)*(V c d)^2+
      12*(V a b)*(V b d)*(V c c)*(V c d)+
      3*(V a c)*(V b b)*(V c c)*(V d d)+
      6*(V a c)*(V b b)*(V c d)^2+
      6*(V a c)*(V b c)^2*(V d d)+
      24*(V a c)*(V b c)*(V b d)*(V c d)+
      6*(V a c)*(V b d)^2*(V c c)+
      6*(V a d)*(V b b)*(V c c)*(V c d)+
      12*(V a d)*(V b c)^2*(V c d)+
      12*(V a d)*(V b c)*(V b d)*(V c c) := by
    have hr := reducir_valencia_0 V L hL a b c d 0 2 3 2
    dsimp only at hr
    rw [hr]
    norm_num [h0132,h0222,h0231]
    ring
  have h2233 : valorCuatroLineas L a b c d 2 2 3 3=
      9*(V a a)*(V b b)*(V c c)*(V c d)*(V d d)+
      6*(V a a)*(V b b)*(V c d)^3+
      18*(V a a)*(V b c)^2*(V c d)*(V d d)+
      18*(V a a)*(V b c)*(V b d)*(V c c)*(V d d)+
      36*(V a a)*(V b c)*(V b d)*(V c d)^2+
      18*(V a a)*(V b d)^2*(V c c)*(V c d)+
      18*(V a b)^2*(V c c)*(V c d)*(V d d)+
      12*(V a b)^2*(V c d)^3+
      72*(V a b)*(V a c)*(V b c)*(V c d)*(V d d)+
      36*(V a b)*(V a c)*(V b d)*(V c c)*(V d d)+
      72*(V a b)*(V a c)*(V b d)*(V c d)^2+
      36*(V a b)*(V a d)*(V b c)*(V c c)*(V d d)+
      72*(V a b)*(V a d)*(V b c)*(V c d)^2+
      72*(V a b)*(V a d)*(V b d)*(V c c)*(V c d)+
      18*(V a c)^2*(V b b)*(V c d)*(V d d)+
      36*(V a c)^2*(V b c)*(V b d)*(V d d)+
      36*(V a c)^2*(V b d)^2*(V c d)+
      18*(V a c)*(V a d)*(V b b)*(V c c)*(V d d)+
      36*(V a c)*(V a d)*(V b b)*(V c d)^2+
      36*(V a c)*(V a d)*(V b c)^2*(V d d)+
      144*(V a c)*(V a d)*(V b c)*(V b d)*(V c d)+
      36*(V a c)*(V a d)*(V b d)^2*(V c c)+
      18*(V a d)^2*(V b b)*(V c c)*(V c d)+
      36*(V a d)^2*(V b c)^2*(V c d)+
      36*(V a d)^2*(V b c)*(V b d)*(V c c) := by
    have hr := reducir_valencia_0 V L hL a b c d 1 2 3 3
    dsimp only at hr
    rw [hr]
    norm_num [h0233,h1133,h1223,h1232]
    ring
  have h0101 : valorCuatroLineas L a b c d 0 1 0 1=
      (V b d) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 0 0 1
    dsimp only at hr
    rw [hr]
    norm_num [h0000]
  have h0202 : valorCuatroLineas L a b c d 0 2 0 2=
      (V b b)*(V d d)+
      2*(V b d)^2 := by
    have hr := reducir_valencia_1 V L hL a b c d 0 1 0 2
    dsimp only at hr
    rw [hr]
    norm_num [h0002,h0101]
    ring
  have h0303 : valorCuatroLineas L a b c d 0 3 0 3=
      9*(V b b)*(V b d)*(V d d)+
      6*(V b d)^3 := by
    have hr := reducir_valencia_1 V L hL a b c d 0 2 0 3
    dsimp only at hr
    rw [hr]
    norm_num [h0103,h0202]
    ring
  have h0211 : valorCuatroLineas L a b c d 0 2 1 1=
      (V b b)*(V c d)+
      2*(V b c)*(V b d) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 1 1 1
    dsimp only at hr
    rw [hr]
    norm_num [h0011,h0101,h0110]
    ring
  have h0312 : valorCuatroLineas L a b c d 0 3 1 2=
      3*(V b b)*(V b c)*(V d d)+
      6*(V b b)*(V b d)*(V c d)+
      6*(V b c)*(V b d)^2 := by
    have hr := reducir_valencia_1 V L hL a b c d 0 2 1 2
    dsimp only at hr
    rw [hr]
    norm_num [h0112,h0202,h0211]
    ring
  have h1313 : valorCuatroLineas L a b c d 1 3 1 3=
      9*(V a b)*(V b b)*(V c d)*(V d d)+
      18*(V a b)*(V b c)*(V b d)*(V d d)+
      18*(V a b)*(V b d)^2*(V c d)+
      9*(V a c)*(V b b)*(V b d)*(V d d)+
      6*(V a c)*(V b d)^3+
      9*(V a d)*(V b b)*(V b c)*(V d d)+
      18*(V a d)*(V b b)*(V b d)*(V c d)+
      18*(V a d)*(V b c)*(V b d)^2 := by
    have hr := reducir_valencia_0 V L hL a b c d 0 3 1 3
    dsimp only at hr
    rw [hr]
    norm_num [h0213,h0303,h0312]
    ring
  have h0321 : valorCuatroLineas L a b c d 0 3 2 1=
      6*(V b b)*(V b c)*(V c d)+
      3*(V b b)*(V b d)*(V c c)+
      6*(V b c)^2*(V b d) := by
    have hr := reducir_valencia_1 V L hL a b c d 0 2 2 1
    dsimp only at hr
    rw [hr]
    norm_num [h0121,h0211,h0220]
    ring
  have h1322 : valorCuatroLineas L a b c d 1 3 2 2=
      3*(V a b)*(V b b)*(V c c)*(V d d)+
      6*(V a b)*(V b b)*(V c d)^2+
      6*(V a b)*(V b c)^2*(V d d)+
      24*(V a b)*(V b c)*(V b d)*(V c d)+
      6*(V a b)*(V b d)^2*(V c c)+
      6*(V a c)*(V b b)*(V b c)*(V d d)+
      12*(V a c)*(V b b)*(V b d)*(V c d)+
      12*(V a c)*(V b c)*(V b d)^2+
      12*(V a d)*(V b b)*(V b c)*(V c d)+
      6*(V a d)*(V b b)*(V b d)*(V c c)+
      12*(V a d)*(V b c)^2*(V b d) := by
    have hr := reducir_valencia_0 V L hL a b c d 0 3 2 2
    dsimp only at hr
    rw [hr]
    norm_num [h0222,h0312,h0321]
    ring
  have h2323 : valorCuatroLineas L a b c d 2 3 2 3=
      18*(V a a)*(V b b)*(V b c)*(V c d)*(V d d)+
      9*(V a a)*(V b b)*(V b d)*(V c c)*(V d d)+
      18*(V a a)*(V b b)*(V b d)*(V c d)^2+
      18*(V a a)*(V b c)^2*(V b d)*(V d d)+
      36*(V a a)*(V b c)*(V b d)^2*(V c d)+
      6*(V a a)*(V b d)^3*(V c c)+
      36*(V a b)^2*(V b c)*(V c d)*(V d d)+
      18*(V a b)^2*(V b d)*(V c c)*(V d d)+
      36*(V a b)^2*(V b d)*(V c d)^2+
      36*(V a b)*(V a c)*(V b b)*(V c d)*(V d d)+
      72*(V a b)*(V a c)*(V b c)*(V b d)*(V d d)+
      72*(V a b)*(V a c)*(V b d)^2*(V c d)+
      18*(V a b)*(V a d)*(V b b)*(V c c)*(V d d)+
      36*(V a b)*(V a d)*(V b b)*(V c d)^2+
      36*(V a b)*(V a d)*(V b c)^2*(V d d)+
      144*(V a b)*(V a d)*(V b c)*(V b d)*(V c d)+
      36*(V a b)*(V a d)*(V b d)^2*(V c c)+
      18*(V a c)^2*(V b b)*(V b d)*(V d d)+
      12*(V a c)^2*(V b d)^3+
      36*(V a c)*(V a d)*(V b b)*(V b c)*(V d d)+
      72*(V a c)*(V a d)*(V b b)*(V b d)*(V c d)+
      72*(V a c)*(V a d)*(V b c)*(V b d)^2+
      36*(V a d)^2*(V b b)*(V b c)*(V c d)+
      18*(V a d)^2*(V b b)*(V b d)*(V c c)+
      36*(V a d)^2*(V b c)^2*(V b d) := by
    have hr := reducir_valencia_0 V L hL a b c d 1 3 2 3
    dsimp only at hr
    rw [hr]
    norm_num [h0323,h1223,h1313,h1322]
    ring
  have h1331 : valorCuatroLineas L a b c d 1 3 3 1=
      9*(V a b)*(V b b)*(V c c)*(V c d)+
      18*(V a b)*(V b c)^2*(V c d)+
      18*(V a b)*(V b c)*(V b d)*(V c c)+
      18*(V a c)*(V b b)*(V b c)*(V c d)+
      9*(V a c)*(V b b)*(V b d)*(V c c)+
      18*(V a c)*(V b c)^2*(V b d)+
      9*(V a d)*(V b b)*(V b c)*(V c c)+
      6*(V a d)*(V b c)^3 := by
    have hr := reducir_valencia_0 V L hL a b c d 0 3 3 1
    dsimp only at hr
    rw [hr]
    norm_num [h0231,h0321,h0330]
    ring
  have h2332 : valorCuatroLineas L a b c d 2 3 3 2=
      9*(V a a)*(V b b)*(V b c)*(V c c)*(V d d)+
      18*(V a a)*(V b b)*(V b c)*(V c d)^2+
      18*(V a a)*(V b b)*(V b d)*(V c c)*(V c d)+
      6*(V a a)*(V b c)^3*(V d d)+
      36*(V a a)*(V b c)^2*(V b d)*(V c d)+
      18*(V a a)*(V b c)*(V b d)^2*(V c c)+
      18*(V a b)^2*(V b c)*(V c c)*(V d d)+
      36*(V a b)^2*(V b c)*(V c d)^2+
      36*(V a b)^2*(V b d)*(V c c)*(V c d)+
      18*(V a b)*(V a c)*(V b b)*(V c c)*(V d d)+
      36*(V a b)*(V a c)*(V b b)*(V c d)^2+
      36*(V a b)*(V a c)*(V b c)^2*(V d d)+
      144*(V a b)*(V a c)*(V b c)*(V b d)*(V c d)+
      36*(V a b)*(V a c)*(V b d)^2*(V c c)+
      36*(V a b)*(V a d)*(V b b)*(V c c)*(V c d)+
      72*(V a b)*(V a d)*(V b c)^2*(V c d)+
      72*(V a b)*(V a d)*(V b c)*(V b d)*(V c c)+
      18*(V a c)^2*(V b b)*(V b c)*(V d d)+
      36*(V a c)^2*(V b b)*(V b d)*(V c d)+
      36*(V a c)^2*(V b c)*(V b d)^2+
      72*(V a c)*(V a d)*(V b b)*(V b c)*(V c d)+
      36*(V a c)*(V a d)*(V b b)*(V b d)*(V c c)+
      72*(V a c)*(V a d)*(V b c)^2*(V b d)+
      18*(V a d)^2*(V b b)*(V b c)*(V c c)+
      12*(V a d)^2*(V b c)^3 := by
    have hr := reducir_valencia_0 V L hL a b c d 1 3 3 2
    dsimp only at hr
    rw [hr]
    norm_num [h0332,h1232,h1322,h1331]
    ring
  have h3333 : valorCuatroLineas L a b c d 3 3 3 3=
      polWick3333 V a b c d := by
    have hr := reducir_valencia_0 V L hL a b c d 2 3 3 3
    dsimp only at hr
    rw [hr]
    norm_num [h1333,h2233,h2323,h2332,polWick3333]
    ring
  exact ⟨h4330,h3333⟩

end Erdos725.Articulo2

