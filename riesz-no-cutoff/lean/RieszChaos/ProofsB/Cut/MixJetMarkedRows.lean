module

public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetMarkedUniform
public import RieszChaos.ProofsB.M3.MarkRows

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

def cut_mix_M3_base_rows {K : Set ℝ} (sc : ℝ → MidScales) (D : CutTrial) : Prop :=
  ∀ η : ℝ,0<η→∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) D.T,
      let p := cut_mix_p D ((sc z).h N) ((sc z).r N) N s
      let g := midPrimitiveG p
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure (D.F N) s
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ B₀ : ℝ,0 ≤ B₀ ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N)^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N)^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N)) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midD (sc z) N)) ∧
      (∀ i,∀ ζ : Pos,∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel D.α (position j-ζ)‖) ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*((sc z).r N)^(sc z).d))


def cut_mix_M3_marked_rows {K : Set ℝ} (sc : ℝ → MidScales) (D : CutTrial) (sourceJ : Bool) : Prop :=
  ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) D.T,
      let g := midMarkedGradient (cut_mix_p D ((sc z).h N) ((sc z).r N) N s) sourceJ
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure (D.F N) s
      Measurable (Function.uncurry g) ∧ (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧
      Measurable (Function.uncurry H) ∧ (∃ Q : ℝ,0 ≤ Q ∧ ∀ i j,‖H i j‖ ≤ Q) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N)) ∧
      (∀ i,∀ x : Pos,∫⁻ j,ENNReal.ofReal (‖rieszKernel D.α (position j-x)‖*‖H i j‖) ∂μ ≤
        ENNReal.ofReal (C*(N:ℝ)^η*((sc z).h N)*((sc z).r N)^(-1+(sc z).d)))


def cut_mix_M3_inner_rows {K : Set ℝ} (sc : ℝ → MidScales) (D : CutTrial) (sourceJ : Bool) : Prop :=
  ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) D.T,
      let g (i j : Phase) := midRieszCLM (midMarkedGradient (cut_mix_p D ((sc z).h N) ((sc z).r N) N s) sourceJ i j)
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let M (i j : Phase) := fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2
      let μ := vlasovMeasure (D.F N) s
      Measurable (Function.uncurry g) ∧ (∀ x j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j)) ∧
      Measurable (Function.uncurry H) ∧ Measurable (Function.uncurry M) ∧
      (∃ Q : ℝ,0 ≤ Q ∧ ∀ i j,‖M i j‖ ≤ Q) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N)) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖M i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*((sc z).h N/(sc z).r N)*midM1 (sc z) N))


variable {K : Set ℝ} {sc : ℝ → MidScales} (scData : ShellMidScaleData K sc)
    (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hα2 : D.α ≤ 2) (hd : ∀ z ∈ K, (sc z).d ≤ 2-D.α)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t))
    (hp : ∀ ε > (0:ℝ), ∃ C ≥ 0, ∀ N ≥ 2, ∀ r h s, 0 < r → r ≤ h → h ≤ 1 →
      s ∈ Icc 0 D.T →
        mthree_primitive_jets (cut_mix_p D h r N s)
          (mthree_moment_envelope D.α (C*(N:ℝ)^ε) r h D.flow.Φ s) (2*(h/r)))

include scData hm hα2 hd hpush hp

set_option maxHeartbeats 520000 in
/-- The base M3 rows follow from the primitive velocity jets and envelope. -/
theorem cut_mix_M3_base_of_moments : cut_mix_M3_base_rows (K := K) sc D := by
  intro η hη
  obtain ⟨Q, hQ, h⟩ := cut_mix_mark_uniform D scData hm hα2 hd hpush hp hη
  refine ⟨4 * Q, by positivity, h.mono ?_⟩
  intro N hN z hz s hs
  obtain ⟨hr, hrh, E, hjets, hrows⟩ := hN z hz s hs
  have hQ' : 0 ≤ Q * (N : ℝ) ^ η := by positivity
  obtain ⟨hgC, hgm, hHm, hMm, ⟨B,D,hB,hD,hgb,hHb,hMb⟩, hj⟩ :=
    mthree_mark_lift_conditional hjets hrows hQ' hr (hr.le.trans hrh)
    (ContinuousLinearMap.id ℝ (Pos →L[ℝ] ℝ)) ContinuousLinearMap.norm_id_le false
  simp only [ContinuousLinearMap.id_apply] at hgC hHm hHb hj
  simp only [mthree_primitiveG_eq_marked]
  refine ⟨fun x j => (hgC x j).of_le (by norm_num), hHm, ⟨B,hB,hHb⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_assoc] using hj.grad_square
  · simpa only [mul_assoc] using hj.hess_square
  · simpa only [mul_assoc] using hj.hess_column
  · simpa only [mul_assoc] using hj.grad_mass
  · simpa only [mul_assoc] using hj.grad_weighted

set_option maxHeartbeats 520000 in
/-- Both marked M3 rows follow from the primitive velocity jets and envelope. -/
theorem cut_mix_M3_marked_of_moments (sourceJ : Bool) :
    cut_mix_M3_marked_rows (K := K) sc D sourceJ := by
  intro η hη
  obtain ⟨Q, hQ, h⟩ := cut_mix_mark_uniform D scData hm hα2 hd hpush hp hη
  refine ⟨4 * Q, by positivity, h.mono ?_⟩
  intro N hN z hz s hs
  obtain ⟨hr, hrh, E, hjets, hrows⟩ := hN z hz s hs
  have hQ' : 0 ≤ Q * (N : ℝ) ^ η := by positivity
  obtain ⟨hgC, hgm, hHm, hMm, ⟨B,D,hB,hD,hgb,hHb,hMb⟩, hj⟩ :=
    mthree_mark_lift_conditional hjets hrows hQ' hr (hr.le.trans hrh)
    (ContinuousLinearMap.id ℝ (Pos →L[ℝ] ℝ)) ContinuousLinearMap.norm_id_le sourceJ
  simp only [ContinuousLinearMap.id_apply] at hgC hgm hHm hHb hj
  refine ⟨hgm, fun x j => (hgC x j).of_le (by norm_num), hHm, ⟨B,hB,hHb⟩, ?_, ?_⟩
  · simpa only [mul_assoc] using hj.hess_mass
  · simpa only [mul_assoc] using hj.hess_weighted

set_option maxHeartbeats 520000 in
/-- The inner vector rows follow from the three primitive velocity jets. -/
theorem cut_mix_M3_inner_of_moments (sourceJ : Bool) :
    cut_mix_M3_inner_rows (K := K) sc D sourceJ := by
  intro η hη
  obtain ⟨Q, hQ, h⟩ := cut_mix_mark_uniform D scData hm hα2 hd hpush hp hη
  refine ⟨4 * Q, by positivity, h.mono ?_⟩
  intro N hN z hz s hs
  obtain ⟨hr, hrh, E, hjets, hrows⟩ := hN z hz s hs
  have hQ' : 0 ≤ Q * (N : ℝ) ^ η := by positivity
  have hR : ‖midRieszCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro D
    rw [mid_riesz_norm, one_mul]
  obtain ⟨hgC, hgm, hHm, hMm, ⟨B,D,hB,hD,hgb,hHb,hMb⟩, hj⟩ :=
    mthree_mark_lift_conditional hjets hrows hQ' hr (hr.le.trans hrh)
    midRieszCLM hR sourceJ
  refine ⟨hgm, hgC, hHm, hMm, ⟨D,hD,hMb⟩, ?_, ?_⟩
  · simpa only [mul_assoc] using hj.hess_mass
  · simpa only [mul_assoc] using hj.third_mass

end RieszChaos.ProofsB
