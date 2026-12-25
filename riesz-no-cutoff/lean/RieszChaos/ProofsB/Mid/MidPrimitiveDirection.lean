module

public import RieszChaos.ProofsB.Mid.MidVelocityFlowApply
public import RieszChaos.ProofsB.MshLag

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Finite fixed-cutoff bound on the actual primitive derivative in
the first starting velocity direction. A co-moving flow derivative
keeps the bound uniform in unbounded velocities. -/
theorem mid_primitive_direction_bound {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0<r) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 T,∀ h : ℝ,0<h→h≤1→∀ i j : Phase,∀ v : Pos,
      ‖fderiv ℝ (fun q : Phase×Phase=>micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s q.1 q.2) (i,j) ((0,v),0)‖≤C*h*‖v‖ := by
  obtain ⟨Cβ,hCβ,Hβ⟩ := msh_shell_fderiv_bounded hα hbase hχ hr
  obtain ⟨K,hK,HK⟩ := mid_velocity_flow_apply hbase hframe
  refine ⟨Cβ*K,by positivity,?_⟩
  intro s hs h hh hh1 i j v
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let β := shellSymmetrisedKernel α χ r f
  have hβc := msh_shell_continuousOn hα hbase hχ hr
  have hβd : ∀ t∈profileTimeInterval T,∀ q : Phase×Phase,DifferentiableAt ℝ (fun w : Phase×Phase=>β t w.1 w.2) q := fun t ht q=>msh_shell_differentiableAt hα hbase hχ hr ht q
  have hβpg := msh_shell_fderiv_continuousOn hα hbase hχ hr
  letI : ContinuousSMul ℝ Phase := Prod.continuousSMul
  letI : ContinuousSMul ℝ (Phase×Phase) := Prod.continuousSMul
  have he : (fun q : Phase×Phase=>micTriKernel T h β Φ s q.1 q.2)=
      fun q=>∫ u in (0:ℝ)..h,mshF T h β Φ s q u := funext fun q=>mshF_eq_micTri hs' q
  change ‖fderiv ℝ (fun q : Phase×Phase=>micTriKernel T h β Φ s q.1 q.2) (i,j) ((0,v),0)‖≤_
  rw [he,mshInt_fderiv_apply hbase.hT hframe hh hβc hβd hβpg s (i,j) ((0,v),0)]
  let τ := volume.restrict (Ioc (0:ℝ) h)
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  rw [intervalIntegral.integral_of_le hh.le]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hp (u : ℝ) (hu : u∈Ioc 0 h) : ‖mshDv T h β Φ s (i,j) u ((0,v),0)‖≤Cβ*K*‖v‖ := by
    have ht : s+u∈profileTimeInterval T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
    have hw : 0≤1-u/h ∧ 1-u/h≤1 := ⟨sub_nonneg.mpr ((div_le_one hh).mpr hu.2),sub_le_self _ (div_nonneg hu.1.le hh.le)⟩
    unfold mshDv
    rw [micClamp_of_mem hs',micClamp_of_mem ht]
    simp only [Prod.fst,Prod.snd,map_zero,norm_mul,Real.norm_eq_abs,abs_of_nonneg hw.1]
    let D := fderiv ℝ (fun q : Phase×Phase=>β (s+u) q.1 q.2) (Φ (s+u) s i,Φ (s+u) s j)
    let Y := fderiv ℝ (fun z : Phase=>Φ (s+u) s z) i (0,v)
    have hY : ‖Y‖≤K*‖v‖ := HK s hs' u hu.1.le (hu.2.trans hh1) ht.2 i v
    have hD : ‖D‖≤Cβ := Hβ (s+u) ht _
    change (1-u/h)*|D (Y,0)|≤_
    refine (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans ?_
    rw [←Real.norm_eq_abs]
    have hY' : ‖(Y,(0:Phase))‖=‖Y‖ := by rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    calc ‖D (Y,0)‖ ≤ ‖D‖*‖Y‖ := by rw [←hY']; exact D.le_opNorm _
      _ ≤ Cβ*(K*‖v‖) := mul_le_mul hD hY (norm_nonneg _) hCβ
      _ = _ := by ring
  have H := integral_mono_of_nonneg (μ:=τ) (ae_of_all _ fun _=>norm_nonneg _) (integrable_const (Cβ*K*‖v‖)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hp u hu)
  rw [integral_const,smul_eq_mul] at H
  have hv : τ.real univ=h := by
    rw [measureReal_def]
    change ((volume.restrict (Ioc 0 h)) univ).toReal=h
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    simp [ENNReal.toReal_ofReal hh.le]
  rw [hv] at H
  exact H.trans_eq (by ring)

end RieszChaos.ProofsB
