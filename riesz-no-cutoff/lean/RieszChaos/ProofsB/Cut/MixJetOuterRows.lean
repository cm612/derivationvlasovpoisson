module

public import RieszChaos.ProofsB.Cut.MixJetMarkedUniform
public import RieszChaos.ProofsB.M3.MarkOuter

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff

def cut_mix_M3_outer_rows {K : Set ℝ} (sc : ℝ → MidScales) (U : CutTrial) (sourceJ : Bool) : Prop :=
  ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) U.T,
      let p := shlP U.T ((sc z).h N) U.α U.χ ((sc z).r N) (U.F N) U.flow.Φ s
      let g (i j : Phase) := midRieszCLM (midMarkedGradient p sourceJ i j)
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let M (i j : Phase) := fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2
      let μ := vlasovMeasure (U.F N) s
      Measurable (Function.uncurry g) ∧ (∀ x j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j)) ∧
      Measurable (Function.uncurry H) ∧ Measurable (Function.uncurry M) ∧
      (∃ Q R : ℝ,0 ≤ Q ∧ 0 ≤ R ∧ (∀ i j,‖g i j‖ ≤ Q) ∧ (∀ i j,‖H i j‖ ≤ Q) ∧ (∀ i j,‖M i j‖ ≤ R)) ∧
      (sourceJ=false → ∀ i,∫ j,g i j ∂μ=0) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N)^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N)^2) ∧
      (∀ i,∫ j,‖M i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*((sc z).h N/(sc z).r N)*midM2 (sc z) N)^2) ∧
      (∀ j,∫ i,‖M i j‖ ∂μ ≤ C*(N:ℝ)^η*((sc z).h N/(sc z).r N)*midM1 (sc z) N) ∧
      (sourceJ=true → Measurable (Function.uncurry p) ∧ (∀ x j,ContDiff ℝ 2 (fun v : Pos=>p (x,v) j)) ∧
        (∀ x i,Differentiable ℝ (fun v : Pos=>p i (x,v))) ∧
        Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2) q.1.2) ∧
        Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p q.1 (q.2.1,v)) q.2.2) ∧
        Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2)) q.1.2) ∧
        (∃ P₀ Kp Hp : ℝ,0 ≤ P₀ ∧ 0 ≤ Kp ∧ 0 ≤ Hp ∧ (∀ i j,|p i j| ≤ P₀) ∧
          (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖ ≤ Kp) ∧
          (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2‖ ≤ Kp) ∧
          (∀ i j : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>p (i.1,v) j)) i.2‖ ≤ Hp)) ∧
        (∀ i : Phase,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midD (sc z) N)) ∧
        (∀ i : Phase,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (fun v : Pos=>p (i.1,v) j)) i.2‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*((sc z).h N/(sc z).r N)*midD (sc z) N)))

set_option maxHeartbeats 720000 in
/-- The outer rows use the same moment estimates and the exact centring
of the unshifted primitive. -/
theorem cut_mix_M3_outer_of_moments {K : Set ℝ} {sc : ℝ → MidScales} (scData : ShellMidScaleData K sc)
    (U : CutTrial) (hm : CutMixture U.α U.T U.g U.flow.Φ U.F)
    (hα2 : U.α ≤ 2) (hd : ∀ z ∈ K, (sc z).d ≤ 2-U.α)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval U.T, ∀ t ∈ profileTimeInterval U.T,
      MeasurePreserving (U.flow.Φ t s) (vlasovMeasure (U.F N) s) (vlasovMeasure (U.F N) t))
    (hp : ∀ ε > (0:ℝ), ∃ C ≥ 0, ∀ N ≥ 2, ∀ r h s, 0 < r → r ≤ h → h ≤ 1 →
      s ∈ Icc 0 U.T →
        mthree_primitive_jets (shlP U.T h U.α U.χ r (U.F N) U.flow.Φ s)
          (mthree_moment_envelope U.α (C*(N:ℝ)^ε) r h U.flow.Φ s) (2*(h/r)))
    (hcent : ∀ N, 2 ≤ N → ∀ r h s, 0 < r → 0 < h → h ≤ 1 → s ∈ Icc 0 U.T →
      ∀ i : Phase, ∫ j, shlP U.T h U.α U.χ r (U.F N) U.flow.Φ s i j ∂vlasovMeasure (U.F N) s = 0)
    (sourceJ : Bool) : cut_mix_M3_outer_rows (K := K) sc U sourceJ := by
  intro η hη
  obtain ⟨Q, hQ, h⟩ := cut_mix_mark_uniform U scData hm hα2 hd hpush hp hη
  obtain ⟨Ch,hCh,Hh⟩ := scData.h_little
  have hlim : Tendsto (fun N : ℕ => Ch*(N:ℝ)^(-scData.delta)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop scData.delta_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ⟨4 * Q, by positivity,?_⟩
  filter_upwards [h,Hh,hlim.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_ge_atTop (2:ℕ)] with N hN Hh Hlim hn
  intro z hz s hs
  obtain ⟨hr, hrh, E, hjets, hrows⟩ := hN z hz s hs
  let μ := vlasovMeasure (U.F N) s
  have hQ' : 0 ≤ Q * (N : ℝ) ^ η := by positivity
  have hh := hr.trans_le hrh
  have hs' : s ∈ profileTimeInterval U.T := ⟨hs.1, hs.2.trans (by linarith)⟩
  let _ : IsProbabilityMeasure μ := U.prob N (by omega) s hs'
  have hcenter (i : Phase) :
      ∫ j, shlP U.T ((sc z).h N) U.α U.χ ((sc z).r N) (U.F N) U.flow.Φ s i j ∂μ = 0 :=
    hcent N hn _ _ s hr hh ((by simpa only [mul_one] using Hh z hz : (sc z).h N ≤ Ch*(N:ℝ)^(-scData.delta)).trans Hlim) hs i
  dsimp only at hjets ⊢
  generalize shlP U.T ((sc z).h N) U.α U.χ ((sc z).r N) (U.F N) U.flow.Φ s = p at hjets hcenter ⊢
  have hR : ‖midRieszCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro D
    rw [mid_riesz_norm, one_mul]
  obtain ⟨hgC, hgm, hHm, hMm, hB, hj⟩ :=
    mthree_mark_lift_conditional hjets hrows hQ' hr hh.le midRieszCLM hR sourceJ
  obtain ⟨h₀C, h₀gm, h₀Hm, _, ⟨B,D,hB0,hD,h₀gb,h₀Hb,_⟩, h₀j⟩ :=
    mthree_mark_lift_conditional hjets hrows hQ' hr hh.le
      (ContinuousLinearMap.id ℝ (Pos →L[ℝ] ℝ)) ContinuousLinearMap.norm_id_le false
  simp only [ContinuousLinearMap.id_apply] at h₀gm h₀Hm h₀gb h₀Hb h₀j
  have hpreg (x : Pos) (j : Phase) : ContDiff ℝ 3 (fun v : Pos => p (x,v) j) :=
    (hjets.2.2 x j.1).1.comp (contDiff_id.prodMk contDiff_const)
  have hpreg' (x : Pos) (i : Phase) : ContDiff ℝ 3 (fun v : Pos => p i (x,v)) :=
    (hjets.2.2 i.1 x).1.comp (contDiff_const.prodMk contDiff_id)
  have h₁gm := (mthree_marked_measurable hjets.1 (fun x y => (hjets.2.2 x y).1) true).1
  obtain ⟨hpm, ⟨P,hP,hPp⟩, _⟩ := hjets
  refine ⟨hgm, hgC, hHm, hMm, hB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl i
    apply mid_riesz_center (μ := μ) (midMarkedGradient p false i)
      (h₀gm.comp (measurable_const.prodMk measurable_id)) (h₀gb i)
    exact mid_scalar_derivative_center (μ := μ) (fun v j => p (i.1,v) j)
      (fun v => hpm.comp (measurable_const.prodMk measurable_id))
      (fun v j => by simpa only [Real.norm_eq_abs] using (hPp (i.1,v) j).1)
      (fun v j => (hpreg i.1 j).differentiable (by norm_num) v)
      (fun v => by
        simpa only [Function.comp_def, Function.uncurry, midMarkedGradient, Bool.false_eq_true,
          ite_false, id_eq] using
          (h₀gm.comp ((measurable_const (a := (i.1,v))).prodMk measurable_id)))
      (fun v j => h₀gb (i.1,v) j)
      (fun v => hcenter (i.1,v)) i.2
  · simpa only [mul_assoc] using hj.grad_square
  · simpa only [mul_assoc] using hj.hess_square
  · simpa only [mul_assoc] using hj.third_square
  · simpa only [mul_assoc] using hj.third_column
  · rintro rfl
    obtain ⟨B', _, hB', _, hgb', _, _⟩ := hB
    refine ⟨hpm, fun x j => (hpreg x j).of_le (by norm_num),
      fun x i => (hpreg' x i).differentiable (by norm_num), h₀gm, h₁gm, h₀Hm, ?_, ?_, ?_⟩
    · refine ⟨P, B + B', B, hP, add_nonneg hB0 hB', hB0,
        fun i j => (hPp i j).1, ?_, ?_, h₀Hb⟩
      · exact fun i j => (h₀gb i j).trans (le_add_of_nonneg_right hB')
      · intro i j
        simpa only [mid_riesz_norm, midMarkedGradient, ite_true] using (hgb' i j).trans (le_add_of_nonneg_left hB0)
    · simpa only [mul_assoc, midMarkedGradient, Bool.false_eq_true, ite_false] using h₀j.grad_mass
    · simpa only [mul_assoc, midM1, midMarkedGradient, Bool.false_eq_true, ite_false] using h₀j.hess_mass

end RieszChaos.ProofsB
