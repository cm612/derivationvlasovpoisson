module

public import RieszChaos.ProofsB.Cut.SymbolProjectionTaylor

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

theorem cut_symbol_ball_mass {μ : Measure Phase} {ν : Measure Pos} [IsFiniteMeasure ν]
    (hμ : μ ≤ volume.prod ν) (x : Pos) {r : ℝ} (hr : 0 < r) :
    μ.real (position ⁻¹' Metric.closedBall x (2*r)) ≤
      ((2*r)^3 * varSupW) * ν.real univ := by
  let U := Metric.closedBall x (2*r)
  have he : position ⁻¹' U = U ×ˢ (univ : Set Pos) := by ext; simp [position]
  have h := hμ (position ⁻¹' U)
  rw [he,Measure.prod_prod] at h
  have ht : (volume U) * ν univ ≠ ⊤ :=
    ENNReal.mul_ne_top measure_closedBall_lt_top.ne (measure_ne_top _ _)
  have hw := ENNReal.toReal_mono ht h
  rw [ENNReal.toReal_mul, show volume U = _ from varSup_volume_closedBall x (by positivity : 0 ≤ 2*r),
    ENNReal.toReal_ofReal (by positivity [varSupW_pos])] at hw
  rw [he]
  exact hw

set_option maxHeartbeats 530000 in
/-- Differentiated projection involving the other particle's symbol.
The same volume gain is available under any dominated sampling law. -/
theorem cut_symbol_projection_jets {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {ν : Measure Pos} [IsFiniteMeasure ν] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ μ : Measure Phase, [IsFiniteMeasure μ] → μ ≤ volume.prod ν →
      ∀ (a : Phase → Pos) (M : ℝ), Continuous a → 0 ≤ M → (∀ w, ‖a w‖ ≤ M) →
      ∀ r : ℝ, 0 < r →
      let G := fun x : Pos => ∫ w, ⟪a w,shellRieszKernel α χ r (x-position w)⟫_ℝ ∂μ
      ContDiff ℝ 4 G ∧ ∀ m : ℕ, m ≤ 3 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ m G x‖ ≤ D * M * r ^ (3 - α - (m : ℝ)) := by
  obtain ⟨C,hC,hjet⟩ := mthree_kernel_jet_bounds (α := α) hχ 4
  refine ⟨C*8*varSupW*ν.real univ,by positivity [varSupW_pos],?_⟩
  intro μ hμf hμ a M ha hM haM r hr G
  let _ := hμf
  let K := shellRieszKernel α χ r
  let A := fun m : ℕ => C * r ^ (-α - (m : ℝ))
  have hA (m : ℕ) : 0 ≤ A m := by positivity
  have hglob (m : ℕ) (hm : m ≤ 4) (v : Pos) : ‖iteratedFDeriv ℝ m K v‖ ≤ A m := by
    have hv := hjet r hr m hm v
    by_cases hz : ‖v‖ ≤ 2 * r
    · simpa only [ite_eq_left hz, mul_one] using hv
    · rw [ite_eq_right hz, mul_zero] at hv
      exact hv.trans (hA m)
  have ht := cut_symbol_projection_taylor (μ := μ) ha hM haM
    ((mthree_kernel_smooth (α := α) hχ hr).of_le (by simp)) A hglob
  refine ⟨contDiffOn_univ.mp ht.contDiffOn,?_⟩
  intro m hm x
  have hm4 : m ≤ 4 := by omega
  have he := ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hm4)
    uniqueDiffOn_univ (mem_univ x)
  rw [iteratedFDerivWithin_univ] at he
  unfold G
  rw [← he]
  let S := position ⁻¹' Metric.closedBall x (2*r)
  have hs : MeasurableSet S := measurable_fst Metric.isClosed_closedBall.measurableSet
  have hp (w : Phase) : ‖cut_symbol_projection_jet a K x m w‖ ≤
      (M*A m)*S.indicator (fun _ => (1:ℝ)) w := by
    have hv : w ∈ S ↔ ‖x-position w‖ ≤ 2*r := by
      simp only [S,mem_preimage,Metric.mem_closedBall,dist_eq_norm,norm_sub_rev (position w) x]
    refine (cut_symbol_projection_jet_bound hM haM x m w).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hM
    have hg := hjet r hr m hm4 (x - position w)
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      rwa [ite_eq_left (hv.mp hw)] at hg
    · rw [indicator_of_notMem hw]
      rwa [ite_eq_right (mt hv.mpr hw)] at hg
  have hi : Integrable (fun w => M*A m*S.indicator (fun _ => (1:ℝ)) w) μ :=
    ((integrable_const _).indicator hs).const_mul _
  calc
    _ ≤ ∫ w, M*A m*S.indicator (fun _ => (1:ℝ)) w ∂μ :=
      norm_integral_le_of_norm_le hi (ae_of_all _ hp)
    _ = M*A m * μ.real S := by
      rw [integral_const_mul,integral_indicator_const _ hs,smul_eq_mul,mul_one]
    _ ≤ M*A m * (((2*r)^3*varSupW)*ν.real univ) :=
      mul_le_mul_of_nonneg_left (cut_symbol_ball_mass hμ x hr) (mul_nonneg hM (hA m))
    _ = _ := by
      rw [show (3 - α - (m : ℝ)) = 3 + (-α - (m : ℝ)) by ring, Real.rpow_add hr,
        show r ^ (3 : ℝ) = r ^ (3 : ℕ) by norm_cast]
      dsimp [A]
      ring

end RieszChaos.ProofsB
