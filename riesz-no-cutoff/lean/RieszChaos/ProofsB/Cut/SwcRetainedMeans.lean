module

public import RieszChaos.ProofsB.Cut.SwcWeighted
public import RieszChaos.ProofsB.Cut.SwitchGradMeas
public import RieszChaos.ProofsB.IndDbPi
public import RieszChaos.ProofsB.S5.SharpScale.SharpRemainderMoment

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter S5Additive
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- The two switch row bounds under the retained pair marginal. The force
weight is restricted to the velocity cutoff used in the shell estimate. -/
theorem cut_swc_retained_row_means {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (r : ScalesRow) (hr : IsSignScaleRow r)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ l k : Fin N, l ≠ k →
      let ρ := productLaw f s N
      let G (Z : Config N) :=
        ENNReal.ofReal ‖fderiv ℝ (fun v : Pos => switchC χ r N ((Z l).1,v) (Z k)) (Z l).2‖
      let K (Z : Config N) := ENNReal.ofReal ‖rieszKernel α (position (Z l)-position (Z k))‖
      let U := {Z : Config N | ‖velocity (Z l)-velocity (Z k)‖ ≤ 2*(N : ℝ)^min η (1/20)}
      (∫⁻ Z, G Z ∂ρ) ≤ ENNReal.ofReal (C*(signm r N / signB r N)*signM r N) ∧
      (∫⁻ Z in U, G Z * K Z ∂ρ) ≤ ENNReal.ofReal (C*signB r N*(N : ℝ)^η) := by
  obtain ⟨A,hA,H⟩ := cut_swc_velocity_rows hf hα1 hα2 hχ r hr hη
  obtain ⟨M,hM,HM⟩ := exists_oneParticle_one_add_velocity_sq_integral_le hf.toBaseProfile
  refine ⟨A*M, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),H] with N hN HN
  intro s hs l k hlk ρ G K U
  let μ := vlasovMeasure f s
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let : IsProbabilityMeasure (vlasovMeasure f s) := S10.isProbabilityMeasure_vlasovMeasure_of_base hf.toBaseProfile hs'
  let W (i j : Phase) := ‖fderiv ℝ (fun v : Pos => switchC χ r N (i.1,v) j) i.2‖
  let V (i j : Phase) := ‖rieszKernel α (i.1-j.1)‖
  let b := signB r N
  let θ := (N : ℝ)^η
  let S := signm r N / b * signM r N
  let U' := {p : Phase × Phase | ‖velocity p.1-velocity p.2‖ ≤ 2*(N : ℝ)^min η (1/20)}
  have hU : MeasurableSet U := measurableSet_le (((measurable_pi_apply l).snd.sub
    (measurable_pi_apply k).snd).norm) measurable_const
  have hU' : MeasurableSet U' := measurableSet_le
    ((measurable_fst.snd.sub measurable_snd.snd).norm) measurable_const
  have hW : Measurable (fun p : Phase × Phase => W p.1 p.2) :=
    (cut_switch_first_derivative_measurable hχ r hN).norm
  have hV : Measurable (fun p : Phase × Phase => V p.1 p.2) :=
    ((measurable_rieszKernel α).comp (measurable_fst.fst.sub measurable_snd.fst)).norm
  have hV' : Measurable (U'.indicator (fun p => ENNReal.ofReal (W p.1 p.2 * V p.1 p.2))) :=
    (hW.mul hV).ennreal_ofReal.indicator hU'
  have hM' : (∫⁻ z, ENNReal.ofReal ((1+‖velocity z‖)^2) ∂μ) ≤ ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (oneParticle_one_add_velocity_sq_integrable hf.toBaseProfile hs') (ae_of_all _ fun z => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (HM s hs')
  have hlinear (z : Phase) : 1+‖velocity z‖ ≤ (1+‖velocity z‖)^2 := by
    nlinarith [norm_nonneg (velocity z),sq_nonneg ‖velocity z‖]
  have hS : 0 ≤ S := by
    dsimp [S,b]
    have hm := signm_pos r hN
    have hb := signB_pos r hN
    unfold signM
    positivity
  have hb : 0 ≤ b := (signB_pos r hN).le
  have houter (B : ℝ) (hB : 0 ≤ B) :
      (∫⁻ z, ENNReal.ofReal (A*(1+‖velocity z‖)*B) ∂μ) ≤ ENNReal.ofReal (A*M*B) := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (A*B) * ENNReal.ofReal ((1+‖velocity z‖)^2) ∂μ := by
        apply lintegral_mono
        intro z
        dsimp only
        rw [← ENNReal.ofReal_mul (show 0 ≤ A*B by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (A*B)*(1+‖velocity z‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hlinear z) (by positivity)
      _ ≤ ENNReal.ofReal (A*B) * ENNReal.ofReal M := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl hM'
      _ = _ := by rw [← ENNReal.ofReal_mul (show 0 ≤ A*B by positivity)]; congr 1; ring
  have hrows (i j : Phase) : W i j ≤
      W i j + ‖fderiv ℝ (fun v : Pos => switchC χ r N i (j.1,v)) j.2‖ :=
    le_add_of_nonneg_right (norm_nonneg _)
  constructor
  · change (∫⁻ Z, ENNReal.ofReal (W (Z l) (Z k)) ∂productLaw f s N) ≤ _
    rw [inddb_pair_lintegral hlk (fun i j => ENNReal.ofReal (W i j)) hW.ennreal_ofReal]
    calc
      _ ≤ ∫⁻ i : Phase, ENNReal.ofReal (A*(1+‖velocity i‖)*S) ∂μ := by
        apply lintegral_mono
        intro i
        refine (lintegral_mono fun j => ENNReal.ofReal_le_ofReal (hrows i j)).trans ?_
        have h := (HN s hs i).1
        convert h using 1 <;> dsimp only [W,S,b,velocity] <;> ring
      _ ≤ _ := (houter S hS).trans_eq (by congr 1; dsimp [S,b]; ring)
  · rw [← lintegral_indicator hU]
    have hfun : U.indicator (fun Z => G Z * K Z) =
        fun Z => U'.indicator (fun p => ENNReal.ofReal (W p.1 p.2 * V p.1 p.2)) (Z l,Z k) := by
      funext Z
      by_cases hZ : Z ∈ U
      · have hp : (Z l,Z k) ∈ U' := hZ
        rw [indicator_of_mem hZ, indicator_of_mem hp, ENNReal.ofReal_mul (norm_nonneg _)]
        rfl
      · have hp : (Z l,Z k) ∉ U' := hZ
        rw [indicator_of_notMem hZ, indicator_of_notMem hp]
    rw [hfun]
    change (∫⁻ Z, U'.indicator (fun p => ENNReal.ofReal (W p.1 p.2 * V p.1 p.2))
      (Z l,Z k) ∂productLaw f s N) ≤ _
    rw [inddb_pair_lintegral hlk (fun i j => U'.indicator
      (fun p => ENNReal.ofReal (W p.1 p.2 * V p.1 p.2)) (i,j)) hV']
    suffices haux : (∫⁻ i, ∫⁻ j, U'.indicator
        (fun p => ENNReal.ofReal (W p.1 p.2 * V p.1 p.2)) (i,j) ∂μ ∂μ) ≤
        ∫⁻ i : Phase, ENNReal.ofReal (A*(1+‖velocity i‖)*(b*θ)) ∂μ from
      haux.trans ((houter (b*θ) (by positivity)).trans_eq (by congr 1; dsimp [b,θ]; ring))
    apply lintegral_mono
    intro i
    let Uᵢ := {j : Phase | ‖i.2-j.2‖ ≤ 2*(N : ℝ)^min η (1/20)}
    have hUᵢ : MeasurableSet Uᵢ := measurableSet_le
      ((measurable_const.sub measurable_snd).norm) measurable_const
    have he : (fun j => U'.indicator (fun p => ENNReal.ofReal (W p.1 p.2 * V p.1 p.2)) (i,j)) =
        Uᵢ.indicator (fun j => ENNReal.ofReal (W i j * V i j)) := by
      funext j
      by_cases hj : j ∈ Uᵢ
      · have hp : (i,j) ∈ U' := hj
        rw [indicator_of_mem hp,indicator_of_mem hj]
      · have hp : (i,j) ∉ U' := hj
        rw [indicator_of_notMem hp,indicator_of_notMem hj]
    dsimp only
    rw [he,lintegral_indicator hUᵢ]
    refine (lintegral_mono fun j => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hrows i j) (norm_nonneg _))).trans ?_
    have h := (HN s hs i).2
    convert h using 1 <;> dsimp only [W,V,b,θ,velocity] <;> ring

end RieszChaos.ProofsB
