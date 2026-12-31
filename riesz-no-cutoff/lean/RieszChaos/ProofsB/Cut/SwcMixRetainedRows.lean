module

public import RieszChaos.ProofsB.Cut.SwcMixSwitchRows
public import RieszChaos.ProofsB.Cut.SwcMixBasicMoments
public import RieszChaos.ProofsB.Cut.SwcWeighted
public import RieszChaos.ProofsB.Cut.SwcRetainedMeans

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set S5Additive
open scoped ENNReal

set_option maxHeartbeats 660000 in
theorem cut_swc_mix_velocity_rows (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ i : Phase,
      let G (k : Phase) :=
         ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N (i.1,v) k) i.2‖ +
         ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N i (k.1,v)) k.2‖
      (∫⁻ k, ENNReal.ofReal (G k) ∂vlasovMeasure (D.F N) s) ≤
        ENNReal.ofReal (C*(1+‖i.2‖)*(signm D.row N/signB D.row N)*signM D.row N) ∧
      (∫⁻ k in {k : Phase | ‖i.2-k.2‖ ≤ 2*(N:ℝ)^min η (1/20)},
        ENNReal.ofReal (G k * ‖rieszKernel D.α (i.1-k.1)‖) ∂vlasovMeasure (D.F N) s) ≤
        ENNReal.ofReal (C*(1+‖i.2‖)*signB D.row N*(N:ℝ)^η) := by
  let row := D.row
  let χ := D.χ
  have hrow := D.hrow
  have hχ := D.hχ
  obtain ⟨A,hA,hgrad⟩ := cut_swc_velocity_support hχ row hrow
  obtain ⟨C,hC,hWF⟩ := cut_mix_chart_weight D hm
  obtain ⟨C₀,hC₀,hdec⟩ := cut_mix_density_decay D hm 0
  have hmF (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ Icc 0 D.T) :=
    D.meas N hN s (profileTimeInterval_subset hs)
  have hnon (N : ℕ) (s : ℝ) (hs : s ∈ Icc 0 D.T) (z : Phase) :=
    (hdec N s (profileTimeInterval_subset hs) z).1
  have hfd (N : ℕ) (s : ℝ) (hs : s ∈ Icc 0 D.T) (z : Phase) :
      |D.F N s z| ≤ C*(1+‖z.2‖^2)^(-4:ℝ) := by
    rw [abs_of_nonneg (hnon N s hs z)]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hWF N s hs z)
  obtain ⟨B,hB,hvisit0⟩ := cut_swc_mix_switch_volume D hC hmF
    (fun N s hs => cut_coul_mix_integrable D hm N s (profileTimeInterval_subset hs)) hnon hfd
  have hvisit (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ Icc 0 D.T) (i : Phase) :
    (∫⁻ j, ENNReal.ofReal (switchS D.row N i j) ∂vlasovMeasure (D.F N) s) ≤
      ENNReal.ofReal (B*(1+‖velocity i‖)*signM D.row N) := by
    have hs₀ (j : Phase) : 0 ≤ switchS D.row N i j := by unfold switchS; split <;> norm_num
    have hsm : Measurable (fun j : Phase => ENNReal.ofReal (switchS D.row N i j)) :=
      ((measurable_switchS D.row hN).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [vlasovMeasure,lintegral_withDensity_eq_lintegral_mul _ (hmF N hN s hs).ennreal_ofReal hsm]
    calc
      _ = ∫⁻ j, ENNReal.ofReal (D.F N s j * switchS D.row N i j) :=
        lintegral_congr fun j => (ENNReal.ofReal_mul (hnon N s hs j)).symm
      _ = ENNReal.ofReal (∫ j, D.F N s j * switchS D.row N i j) :=
        (ofReal_integral_eq_lintegral_ofReal (hvisit0 N hN s hs i).1
          (ae_of_all _ fun j => mul_nonneg (hnon N s hs j) (hs₀ j))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hvisit0 N hN s hs i).2
  obtain ⟨W₀,hW₀,hbound⟩ := cut_swc_mix_switch_weighted D hC hmF hfd
  obtain ⟨W₁,hW₁,hscale⟩ := cut_switch_scale D.row D.hrow hη
  have hW : 0 ≤ W₀*W₁ := mul_nonneg hW₀ hW₁
  let W := W₀*W₁
  have hweight : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ i : Phase,
      (∫⁻ k in {k : Phase | ‖i.2-k.2‖ ≤ 2*(N:ℝ)^min η (1/20)},
        ENNReal.ofReal (‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N (i.1,v) k) i.2‖ *
          ‖rieszKernel D.α (i.1-k.1)‖) ∂vlasovMeasure (D.F N) s) ≤
        ENNReal.ofReal (W*(1+‖i.2‖)*signB D.row N*(N:ℝ)^η) := by
    filter_upwards [hscale] with N ⟨hN,hNscale⟩ s hs i
    refine (hbound N hN s hs i _ (W₁*(N:ℝ)^η) (by positivity) hNscale).trans_eq ?_
    congr 1
    unfold W
    ring
  refine ⟨2 * (A * B + W), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hweight] with N hN hWrow
  intro s hs i G
  let δ (k : Phase) := ‖fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) k) i.2‖
  have hD (k : Phase) : G k = 2 * δ k := by
    dsimp only [G, δ]
    rw [cut_switch_second_velocity, norm_neg, two_mul]
  have hb : 0 ≤ signB row N := (swi_signB_pos row hN).le
  have hm : 0 ≤ signm row N := (swi_m_pos row hN).le
  have hM : 0 ≤ signM row N := by unfold signM; positivity
  have hcoef : 0 ≤ 2 * A * (signm row N / signB row N) := by positivity
  constructor
  · calc
      _ ≤ ∫⁻ k, ENNReal.ofReal (2 * A * (signm row N / signB row N)) *
            ENNReal.ofReal (switchS row N i k) ∂vlasovMeasure (D.F N) s := by
        apply lintegral_mono
        intro k
        change ENNReal.ofReal (G k) ≤ ENNReal.ofReal _ * ENNReal.ofReal _
        rw [hD, ← ENNReal.ofReal_mul hcoef]
        exact ENNReal.ofReal_le_ofReal (by linarith only [hgrad N hN i k])
      _ = _ * (∫⁻ k, ENNReal.ofReal (switchS row N i k) ∂vlasovMeasure (D.F N) s) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
        refine (mul_le_mul' le_rfl (hvisit N hN s hs i)).trans ?_
        rw [← ENNReal.ofReal_mul hcoef]
        apply ENNReal.ofReal_le_ofReal
        change 2 * A * (signm row N / signB row N) * (B * (1 + ‖i.2‖) * signM row N) ≤ _
        nlinarith only [show 0 ≤ 2 * W * (1 + ‖i.2‖) *
          (signm row N / signB row N) * signM row N by positivity]
  · have he : (fun k : Phase => ENNReal.ofReal (G k * ‖rieszKernel D.α (i.1 - k.1)‖)) =
        fun k : Phase => ENNReal.ofReal 2 * ENNReal.ofReal (δ k * ‖rieszKernel D.α (i.1 - k.1)‖) := by
      funext k
      rw [hD, mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (hWrow s hs i)).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [show 0 ≤ 2 * (A * B) * (1 + ‖i.2‖) * signB row N * (N : ℝ) ^ η by positivity]

set_option maxHeartbeats 660000 in
theorem cut_swc_mix_retained_rows (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ l k : Fin N, l ≠ k →
      let ρ := productLaw (D.F N) s N
      let G (Z : Config N) :=
        ENNReal.ofReal ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((Z l).1,v) (Z k)) (Z l).2‖
      let K (Z : Config N) := ENNReal.ofReal ‖rieszKernel D.α (position (Z l)-position (Z k))‖
      let U := {Z : Config N | ‖velocity (Z l)-velocity (Z k)‖ ≤ 2*(N:ℝ)^min η (1/20)}
      (∫⁻ Z, G Z ∂ρ) ≤ ENNReal.ofReal (C*(signm D.row N/signB D.row N)*signM D.row N) ∧
      (∫⁻ Z in U, G Z*K Z ∂ρ) ≤ ENNReal.ofReal (C*signB D.row N*(N:ℝ)^η) := by
  obtain ⟨A,hA,H⟩ := cut_swc_mix_velocity_rows D hm hη
  obtain ⟨M,hM,HM⟩ := cut_swc_mix_velocity_moment D hm
  refine ⟨A*M,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),H] with N hN HN
  intro s hs l k hlk ρ G K U
  let μ := vlasovMeasure (D.F N) s
  let _ := D.prob N hN s (profileTimeInterval_subset hs)
  let r := D.row
  let χ := D.χ
  have hχ := D.hχ
  let W (i j : Phase) := ‖fderiv ℝ (fun v : Pos => switchC χ r N (i.1,v) j) i.2‖
  let V (i j : Phase) := ‖rieszKernel D.α (i.1-j.1)‖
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
    ((measurable_rieszKernel D.α).comp (measurable_fst.fst.sub measurable_snd.fst)).norm
  have hV' : Measurable (U'.indicator (fun p => ENNReal.ofReal (W p.1 p.2 * V p.1 p.2))) :=
    (hW.mul hV).ennreal_ofReal.indicator hU'
  have hM' := HM N hN s hs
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
  · change (∫⁻ Z, ENNReal.ofReal (W (Z l) (Z k)) ∂productLaw (D.F N) s N) ≤ _
    rw [inddb_pair_lintegral hlk (fun i j => ENNReal.ofReal (W i j)) hW.ennreal_ofReal]
    calc
      _ ≤ ∫⁻ i : Phase, ENNReal.ofReal (A*(1+‖velocity i‖)*S) ∂μ := by
        apply lintegral_mono
        intro i
        refine (lintegral_mono fun j => ENNReal.ofReal_le_ofReal (hrows i j)).trans ?_
        have h := (HN s hs i).1
        convert h using 1 <;> congr 1 <;> dsimp only [W,S,b,r,velocity] <;> ring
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
      (Z l,Z k) ∂productLaw (D.F N) s N) ≤ _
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
    convert h using 1 <;> congr 1 <;> dsimp only [W,V,b,θ,r,velocity] <;> ring

end RieszChaos.ProofsB
