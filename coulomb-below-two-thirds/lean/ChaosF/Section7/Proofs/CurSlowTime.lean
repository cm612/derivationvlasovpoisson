module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.CurSlowMass
public import ChaosF.Section7.Proofs.CurPhaseAverage
public import ChaosF.Section6.Proofs.FrozenMeanMass
public import ChaosF.Section6.Proofs.PairCapWork
public import ChaosF.Section6.Proofs.CoarseLawTransport
public import ChaosF.Section7.RestartDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Metric
open scoped ENNReal

/-- A nonnegative envelope integrated on the actual reference paths.
The time clamp is used only for global measurability. -/
noncomputable def curSlowKernel (F : Pred) {N : ℕ} (L : Restart N) (Cf : ℝ) (z z' : Phase) : ℝ :=
  (charge N*(3*Cf*scBf N))*∫ t in Icc L.I.a L.I.b,
    curSlowInstant (fineK F.E F.Kt N) (scBf N) (F.E.φ t L.I.a z) (F.E.φ t L.I.a z')

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000 in
theorem cur_slow_kernel_mass {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hε : 0<F.E.ε N) (hερ : F.E.ε N≤scRho N) (hρ : 0<scRho N) (hb : 0<scBf N)
    (hh : 0<L.I.h) :
    let D := curSlowKernel F L Cf
    let C := 3*Cf^2*(4*Real.pi*(2+max 0 (Bs 0)))*64*RepulsiveChaos.ballVol
    Measurable (Function.uncurry D) ∧
    (∀ z z',D z z'=D z' z) ∧
    (∀ z z',0≤D z z' ∧ D z z'≤charge N*(3*Cf*scBf N)*L.I.h*((2+max 0 (Bs 0))/(F.E.ε N)^2)) ∧
    ∀ z,∫ z',D z z' ∂markLaw F.E.f L.I.a≤ C*charge N*L.I.h*scRho N*scBf N^4 := by
  classical
  intro D C
  let K := fineK F.E F.Kt N
  let b := scBf N
  let A := charge N*(3*Cf*b)
  let M := (2+max 0 (Bs 0))/(F.E.ε N)^2
  have hA : 0≤A := by unfold A charge; positivity [hF.env.data.C_pos.le]
  have hM : 0≤M := by positivity
  have hKc : Continuous K := (pi_core_continuous hF.env.cut hε).sub hF.ok.smoothed.smooth.continuous
  have hKb (x : Pos) : ‖K x‖≤M :=
    (cap_fine_bound hF.env.cut hF.ok.smoothed hε hερ x).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hε.le (le_max_left _ _) _))
  have hz0 : ∀ x,scRho N≤‖x‖→K x=0 := fun x hx=>cap_fine_support hF.env.cut hF.ok.smoothed hε hερ hx
  have hodd (x : Pos) : K (-x)= -K x := cap_fine_odd hF.ok.smoothed x
  have hdecay (x : Pos) : ‖K x‖≤(2+max 0 (Bs 0))*(‖x‖^2)⁻¹ := by
    by_cases hx : x=0
    · subst x
      have H := hodd 0
      rw [neg_zero] at H
      have hK0 : K 0=0 := by
        have hh : (2:ℝ) • K 0=0 := by rw [two_smul]; nth_rewrite 1 [H]; simp
        exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
      rw [hK0,norm_zero]
      positivity
    · rw [←div_eq_mul_inv]
      exact (cap_fine_bound hF.env.cut hF.ok.smoothed hε hερ x).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _))
  obtain ⟨_,hKi,hKmass⟩ := frozen_supported_force_mass K hKc (scRho N) (2+max 0 (Bs 0)) hρ (by positivity) hz0 hdecay
  have htwin (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.suffix,hL.stop,ht.2,hF.env.data.pad_pos]⟩
  have ha := htwin L.I.a ⟨le_rfl,hL.order⟩
  have hMp : 0<M := by unfold M; positivity
  let K' := fun z z' : Phase=>curSlowInstant K b z z'/M
  have hK'm : Measurable (Function.uncurry K') := (cur_slow_instant_meas K hKc b).div_const _
  have hK'b (z z' : Phase) : 0≤K' z z' ∧ K' z z'≤1 := by
    unfold K' curSlowInstant
    rw [Set.indicator_apply]
    split
    · rw [mul_one]
      exact ⟨div_nonneg (norm_nonneg _) hM,(div_le_one hMp).mpr (hKb _)⟩
    · simp
  have hK's (z z' : Phase) : K' z z'=K' z' z := by
    unfold K' curSlowInstant
    rw [show z'.1-z.1= -(z.1-z'.1) by abel,hodd,norm_neg]
    rw [Set.indicator_apply,Set.indicator_apply]
    simp only [Metric.mem_ball,dist_comm z'.2 z.2]
  let M₁ := Cf*((4*Real.pi*(2+max 0 (Bs 0)))*scRho N)*(4*b)^3*RepulsiveChaos.ballVol
  have hB : 0≤RepulsiveChaos.ballVol := by unfold RepulsiveChaos.ballVol; exact measureReal_nonneg
  have hM₁ : 0≤M₁ := by unfold M₁; positivity [hF.env.data.C_pos]
  have hmean (t : ℝ) (ht : t∈Icc L.I.a L.I.b) (z : Phase) : ∫ z',K' z z' ∂markLaw F.E.f t≤M₁/M := by
    unfold K'
    rw [integral_div]
    apply div_le_div_of_nonneg_right _ hM
    refine (cur_slow_instant_mass hF.env.data (htwin t ht) K hKc hKi b hb z).trans ?_
    unfold M₁
    gcongr <;> first | exact hF.env.data.C_pos.le | exact hKmass | positivity
  let μ := markLaw F.E.f L.I.a
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData _ ha).1
  let U := fun z z' : Phase=>(1/L.I.h)*∫ t in Icc L.I.a L.I.b,K' (F.E.φ t L.I.a z) (F.E.φ t L.I.a z')
  obtain ⟨hUm,hUs,hUb,hUr⟩ := cur_phase_average L P Bs T pad Cf cf Λ hF hL hh μ 1 zero_le_one
    (by rw [ENNReal.ofReal_one,one_smul]) K' hK'm hK'b hK's (M₁/M) (div_nonneg hM₁ hM) hmean
  have hD (z z' : Phase) : D z z'= (A*L.I.h*M)*U z z' := by
    unfold D curSlowKernel U K'
    rw [integral_div]
    change A*(∫ t in Icc L.I.a L.I.b,curSlowInstant K b (F.E.φ t L.I.a z) (F.E.φ t L.I.a z'))=_
    field_simp
  have hAH : 0≤A*L.I.h*M := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · have he : Function.uncurry D=fun p=> (A*L.I.h*M)*U p.1 p.2 := by funext p; exact hD _ _
    rw [he]
    exact measurable_const.mul hUm
  · intro z z'; rw [hD,hD]; exact congrArg (fun x=>A*L.I.h*M*x) (hUs z z')
  · intro z z'
    rw [hD]
    exact ⟨mul_nonneg hAH (hUb _ _).1,(mul_le_mul_of_nonneg_left (hUb _ _).2 hAH).trans_eq (by unfold A M b; ring)⟩
  · intro z
    change (∫ z',D z z' ∂μ)≤_
    simp_rw [hD]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hUr z) hAH).trans_eq ?_
    rw [one_mul]
    have hcancel : A*L.I.h*M*(M₁/M)=A*L.I.h*M₁ := by field_simp
    rw [hcancel]
    unfold A M₁ C b
    ring

end ChaosF.Proofs
