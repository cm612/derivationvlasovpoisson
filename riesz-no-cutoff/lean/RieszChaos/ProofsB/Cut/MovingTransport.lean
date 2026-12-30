module

public import RieszChaos.ProofsB.Cut.MovingOrdinary
public import RieszChaos.ProofsB.Cut.MovingSymmetry
public import RieszChaos.ProofsB.Cut.ForestCases
public import RieszChaos.ProofsB.Cut.CutMicroEnd

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal

def cut_moving_regular_at (D : CutTrial) : Prop :=
  ∀ n N : ℕ, 1 ≤ N → ContDiff ℝ 1 (Function.uncurry (cut_primitive D n N))

theorem cut_moving_regular_cases (hm : cut_forest_mixture cut_moving_regular_at) :
    ∀ D, cut_moving_regular_at D :=
  cut_forest_cases (P := cut_moving_regular_at)
    (fun D hD n _ hN => cut_primitive_ordinary D hD n hN) hm

theorem cut_moving_transport (D : CutTrial) (n N : ℕ)
    (hc : ContDiff ℝ 1 (Function.uncurry (cut_primitive D n N))) :
    TransportDifferentiable D.T (D.S N) (cut_primitive D n N) := by
  intro s hs Z hZ
  let γ (t : ℝ) := (t, D.S N (t - s) Z)
  have hd : HasDerivAt (fun t => D.S N (t - s) Z) (RieszChaos.rieszParticleField D.α Z) s := by
    have hh := (D.hS N).deriv 0 Z hZ
    rw [(D.hS N).zero] at hh
    have h := hh.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
    simpa only [id_eq,one_smul,Function.comp_def] using h
  have hγ : DifferentiableAt ℝ γ s :=
    differentiableAt_id.prodMk hd.differentiableAt
  exact ((hc.differentiable (by norm_num) (γ s)).comp s hγ).differentiableWithinAt

def cut_moving_transport_integrable : Prop :=
  ∀ D : CutTrial, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    Integrable (particleTransportDerivative D.T (D.S N) (cut_primitive D n N) s)
      (productLaw (D.F N) s N)

private theorem cut_moving_integrable_at {N : ℕ} {T s : ℝ} {f : ℝ → Phase → ℝ}
    {S : ℝ → Config N → Config N} {P : ConfigObservable N} {Q : ℝ → Phase → Phase → ℝ}
    [IsFiniteMeasure (productLaw f s N)] {B : ℝ}
    (hc : ContDiff ℝ 1 (Function.uncurry P))
    (hI : Integrable (particleTransportDerivative T S P s) (productLaw f s N))
    (hP : eLpNorm (P s) 64 (productLaw f s N) ≤ ENNReal.ofReal B)
    (hQ : MemLp (fun Z => pairKernelAverage (Q s) Z) 2 (productLaw f s N)) :
    MicroIntegrable T f S P Q s := by
  have hpc : Continuous (P s) := hc.continuous.comp (continuous_const.prodMk continuous_id)
  have hpm : MemLp (P s) 64 (productLaw f s N) :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (hP.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hpm.integrable (by norm_num),hI.add (hQ.integrable (by norm_num))⟩

set_option maxHeartbeats 420000 in
theorem cut_moving_E0 (hm : cut_forest_mixture cut_moving_regular_at)
    (hi : cut_moving_transport_integrable) (h7 : cut_E7) (hq : cut_E8source) :
    cut_E0 := by
  intro D
  have hr := cut_moving_regular_cases hm D
  obtain ⟨_,_,hQ⟩ := hq D
  filter_upwards [hi D,h7 D] with n hn h
  obtain ⟨_,_,H⟩ := h 1 one_pos
  filter_upwards [hn,H,hQ,eventually_ge_atTop (1:ℕ)] with N hI hP hQ hN
  have hc := hr n N hN
  refine ⟨hc.continuous.measurable,cut_moving_transport D n N hc,hc.contDiffOn,
    cut_primitive_symmetric D n N,?_⟩
  intro s hs
  have hp : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    D.prob N hN s ⟨hs.1,by linarith [hs.2]⟩
  have hμ : IsFiniteMeasure (productLaw (D.F N) s N) := by rw [productLaw_eq_pi]; infer_instance
  exact cut_moving_integrable_at (P := cut_primitive D n N) (Q := cut_Q D N)
    (S := D.S N) (T := D.T) (f := D.F N) (s := s) hc (hI s hs) (hP s hs) (hQ s hs).1

end RieszChaos.ProofsB
