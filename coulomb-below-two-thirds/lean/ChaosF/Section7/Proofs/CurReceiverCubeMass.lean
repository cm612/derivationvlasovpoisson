module
public import ChaosF.Gen.DensBasicF
public import ChaosF.Gen.KernelOuter
public import ChaosF.Gen.Defs
public import ChaosF.Setting.Basic
public import RepulsiveChaos.Likelihood.Outer.A04
public import CoulombCutoff.Infra.Potential.LocalIntegrability

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Metric
open scoped ENNReal
open RepulsiveChaos (markLaw)

noncomputable def curCubeNorm (r : ℝ) (x : Pos) : ℝ := r^3/(max r ‖x‖)^3

/-- A slightly subcritical power is sufficient for this normalized
row. At the current radius its (r^{11/4}) mass is already (o(1/N)),
so no logarithmic singular integral at power three is necessary. -/
theorem cur_receiver_cube_mass {T pad C c : ℝ} {f : ℝ→Phase→ℝ}
    (hf : BaseData T pad C c f) {t : ℝ} (ht : t∈paddedWindow T pad)
    (r : ℝ) (hr : 0<r) (hr1 : r≤1) (x : Pos) :
    (∫ z,curCubeNorm r (x-z.1) ∂markLaw f t)≤
      (|C| *(∫ v : Pos,Real.exp (-(c*‖v‖)))*(4*Real.pi/3+16*Real.pi)+1)*r^(11/4:ℝ) := by
  classical
  let ρ := CoulombCutoff.spatialDensity f t
  let M := |C| *(∫ v : Pos,Real.exp (-(c*‖v‖)))
  let k := (11/4:ℝ)
  have hM : 0≤M := mul_nonneg (abs_nonneg _) (integral_nonneg fun _=>(Real.exp_pos _).le)
  have hρ0 (y : Pos) : 0≤ρ y := integral_nonneg fun v=>(hf.positive t ht (y,v)).le
  have hρi : Integrable ρ := dns_spatial_integrable hf.toDensData ht
  have hρb (y : Pos) : ρ y≤M := by
    have h := dns_rho_bound' hf.toDensData ht y
    rwa [Real.norm_of_nonneg (hρ0 y)] at h
  have hmass : (∫ y,ρ y)=1 := by
    unfold ρ CoulombCutoff.spatialDensity
    rw [←integral_prod _ (hf.probability t ht).1]
    exact (hf.probability t ht).2
  have hQm : Measurable (fun y : Pos=>curCubeNorm r (x-y)) :=
    measurable_const.div ((measurable_const.max (measurable_const.sub measurable_id).norm).pow_const _)
  have hQb (y : Pos) : 0≤curCubeNorm r y ∧ curCubeNorm r y≤1 := by
    have hp : 0<max r ‖y‖ := hr.trans_le (le_max_left _ _)
    exact ⟨by unfold curCubeNorm; positivity,(div_le_one (pow_pos hp 3)).mpr
      (pow_le_pow_left₀ hr.le (le_max_left _ _) _)⟩
  rw [gen_outer_mark_spatial hf.toDensData ht _ hQm (fun y=>by rw [Real.norm_of_nonneg (hQb _).1]; exact (hQb _).2)]
  let A := (ball (0:Pos) r).indicator (fun _ : Pos=>(1:ℝ))
  let B := (ball (0:Pos) 1).indicator (fun z : Pos=>‖z‖^(-k))
  have hAi : Integrable A := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const (measure_ball_lt_top : (volume : Measure Pos) (ball 0 r)<∞).ne)
  have hBi : Integrable B := (integrable_indicator_iff measurableSet_ball).mpr
    (CoulombCutoff.integrableOn_rpow_norm_ball (s:=k) (by norm_num [k]) one_pos)
  have hAi' : (∫ y,A (x-y))=4*Real.pi*r^3/3 := by
    rw [integral_sub_left_eq_self (μ:=volume) A x]
    unfold A
    rw [integral_indicator measurableSet_ball]
    have h := CoulombCutoff.integral_rpow_norm_ball (s:=0) (by norm_num) hr
    simpa [Real.rpow_natCast] using h
  have hBi' : (∫ y,B (x-y))=16*Real.pi := by
    rw [integral_sub_left_eq_self (μ:=volume) B x]
    unfold B
    rw [integral_indicator measurableSet_ball,CoulombCutoff.integral_rpow_norm_ball (s:=k) (by norm_num [k]) one_pos]
    norm_num [k]
    ring
  have hrPow : r^3≤r^k := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num [k])
  have hpoint (y : Pos) : ρ y*curCubeNorm r (x-y)≤M*A (x-y)+M*r^k*B (x-y)+r^3*ρ y := by
    let d := ‖x-y‖
    have hA0 : 0≤A (x-y) := by unfold A; rw [indicator_apply]; split <;> norm_num
    have hB0 : 0≤B (x-y) := by unfold B; rw [indicator_apply]; split <;> positivity
    by_cases hd : d<r
    · have hA : A (x-y)=1 := by unfold A; rw [indicator_of_mem]; simpa [d,mem_ball] using hd
      have h := (mul_le_mul_of_nonneg_left (hQb (x-y)).2 (hρ0 y)).trans (by simpa using hρb y)
      rw [hA]
      nlinarith [mul_nonneg (mul_nonneg hM (Real.rpow_nonneg hr.le k)) hB0,mul_nonneg (pow_nonneg hr.le (3:ℕ)) (hρ0 y)]
    have hrd : r≤d := le_of_not_gt hd
    have hdpos : 0<d := hr.trans_le hrd
    by_cases hd1 : d<1
    · have hB : B (x-y)=d^(-k) := by unfold B; rw [indicator_of_mem]; simpa [d,mem_ball] using hd1
      have hcap : curCubeNorm r (x-y)≤r^k*d^(-k) := by
        unfold curCubeNorm
        rw [max_eq_right hrd,←div_pow,←Real.rpow_natCast]
        have hratio : 0<r/d := div_pos hr hdpos
        have hratio1 : r/d≤1 := (div_le_one hdpos).mpr hrd
        calc
          _ ≤ (r/d)^k := Real.rpow_le_rpow_of_exponent_ge hratio hratio1 (by norm_num [k])
          _ = r^k*d^(-k) := by rw [Real.div_rpow hr.le hdpos.le,Real.rpow_neg hdpos.le,div_eq_mul_inv]
      have h := mul_le_mul (hρb y) hcap (hQb _).1 hM
      rw [hB]
      nlinarith [mul_nonneg hM hA0,mul_nonneg (pow_nonneg hr.le (3:ℕ)) (hρ0 y)]
    · have hcap : curCubeNorm r (x-y)≤r^3 := by
        unfold curCubeNorm
        exact div_le_self (pow_nonneg hr.le _) (one_le_pow₀ ((le_of_not_gt hd1).trans (le_max_right _ _)))
      have h := mul_le_mul_of_nonneg_left hcap (hρ0 y)
      nlinarith [mul_nonneg hM hA0,mul_nonneg (mul_nonneg hM (Real.rpow_nonneg hr.le k)) hB0]
  have hmaj : Integrable (fun y=>M*A (x-y)+M*r^k*B (x-y)+r^3*ρ y) :=
    ((hAi.comp_sub_left x).const_mul M |>.add ((hBi.comp_sub_left x).const_mul (M*r^k))).add (hρi.const_mul _)
  calc
    _ ≤ ∫ y,M*A (x-y)+M*r^k*B (x-y)+r^3*ρ y :=
      integral_mono_of_nonneg (ae_of_all _ fun y=>mul_nonneg (hρ0 y) (hQb _).1) hmaj (ae_of_all _ hpoint)
    _ = M*(4*Real.pi*r^3/3)+M*r^k*(16*Real.pi)+r^3 := by
      have hIA : Integrable (fun y=>M*A (x-y)) := (hAi.comp_sub_left x).const_mul M
      have hIB : Integrable (fun y=>M*r^k*B (x-y)) := (hBi.comp_sub_left x).const_mul (M*r^k)
      have hIC : Integrable (fun y=>r^3*ρ y) := hρi.const_mul _
      calc
        _ = (∫ y, M*A (x-y)+M*r^k*B (x-y)) + ∫ y,r^3*ρ y := by exact integral_add (hIA.add hIB) hIC
        _ = (∫ y,M*A (x-y))+(∫ y,M*r^k*B (x-y))+(∫ y,r^3*ρ y) := by
          congr 1; exact integral_add hIA hIB
        _ = _ := by rw [integral_const_mul,integral_const_mul,integral_const_mul,hAi',hBi',hmass,mul_one]
    _ ≤ _ := by
      change _≤(M*(4*Real.pi/3+16*Real.pi)+1)*r^k
      have hh := mul_le_mul_of_nonneg_left hrPow (show 0≤M*(4*Real.pi/3)+1 by positivity)
      nlinarith only [hh]

end ChaosF.Proofs
