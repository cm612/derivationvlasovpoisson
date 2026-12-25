module

public import ChaosF.Section7.Proofs.SignedIncrMarkerProfile
public import ChaosF.Section7.Proofs.SignedIncrMarkerProduct
public import ChaosF.Section7.Proofs.SignedIncrWeightedJet
public import ChaosF.Section7.Proofs.MkrMeanRow
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The affine marker is smooth in the launch offset, with jets of order at most eight. -/

@[expose] public section

namespace ChaosF.S7

open Set Metric MeasureTheory ChaosF.Proofs S6
open CoulombCutoff (Pos)
open scoped ContDiff

theorem mkr_convolution (ψ m : Pos → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψ₀ : ∀ z, 1 < ‖z‖ → ψ z = 0)
    (C : ℕ → ℝ) (hC : ∀ j z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ C j) (hm : Measurable m) (hmb : ∀ z, |m z| ≤ 1) :
    let G := fun x => ∫ z, m z * ψ (x - z)
    ContDiff ℝ ∞ G ∧ ∀ x ∈ ball (0:Pos) 4, ∀ j ≤ 8,
      ‖iteratedFDeriv ℝ j G x‖ ≤ C j * volume.real (closedBall (0:Pos) 5) := by
  intro G
  have hcs : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:Pos) 1) fun x hx => hψ₀ x ?_
    simpa [mem_closedBall, dist_zero_right] using hx
  have hml : LocallyIntegrable m volume :=
    (locallyIntegrable_const (1:ℝ)).mono hm.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa using hmb z)
  have hG : ContDiff ℝ ∞ G := by
    have := hcs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hml hψ
    exact this
  refine ⟨hG, fun x hx j hj => ?_⟩
  let H : Pos → Pos → ℝ := fun x z => m z * ψ (x - z)
  have hHs : ∀ z, ContDiff ℝ ∞ (fun x => H x z) := fun z =>
    contDiff_const.mul (hψ.comp (contDiff_id.sub contDiff_const))
  have hHj : ∀ (j : ℕ) (x z : Pos), iteratedFDeriv ℝ j (fun x => H x z) x = m z • iteratedFDeriv ℝ j ψ (x - z) := by
    intro j x z
    have h1 : ContDiff ℝ ∞ (fun x => ψ (x - z)) := hψ.comp (contDiff_id.sub contDiff_const)
    have h2 : iteratedFDeriv ℝ j (fun x => H x z) x = m z • iteratedFDeriv ℝ j (fun x => ψ (x - z)) x :=
      iteratedFDeriv_const_smul_apply' (a := m z) (h1.of_le (by exact_mod_cast le_top)).contDiffAt
    rw [h2, iteratedFDeriv_comp_sub]
  set W : Pos → ℝ := (closedBall (0:Pos) 5).indicator (fun _ => (1:ℝ)) with hW
  have hWi : Integrable W := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (C := (1:ℝ)) measure_closedBall_lt_top.ne)
  have hC0 : ∀ j, 0 ≤ C j := fun j => (norm_nonneg _).trans (hC j 0)
  have hmeas : ∀ (j : ℕ) (x : Pos), AEStronglyMeasurable (fun z => iteratedFDeriv ℝ j (fun x => H x z) x) volume := by
    intro j x
    have he : (fun z => iteratedFDeriv ℝ j (fun x => H x z) x) =
        fun z => m z • iteratedFDeriv ℝ j ψ (x - z) := funext fun z => hHj j x z
    rw [he]
    exact hm.aestronglyMeasurable.smul
      ((hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hb : ∀ᵐ z ∂(volume : Measure Pos), ∀ x ∈ ball (0:Pos) 4, ∀ j ≤ 8,
      ‖iteratedFDeriv ℝ j (fun x => H x z) x‖ ≤ C j * W z := by
    refine ae_of_all _ fun z x hx j _ => ?_
    rw [hHj, norm_smul, Real.norm_eq_abs, hW]
    by_cases hz : z ∈ closedBall (0:Pos) 5
    · rw [indicator_of_mem hz, mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hmb z)).trans (hC j _)
    · rw [indicator_of_notMem hz, mul_zero]
      have h1 : 1 < ‖x - z‖ := by
        rw [mem_closedBall, dist_zero_right] at hz
        rw [mem_ball, dist_zero_right] at hx
        have := norm_sub_norm_le z x
        rw [norm_sub_rev] at this
        linarith [not_le.mp hz]
      have h2 : iteratedFDeriv ℝ j ψ (x - z) = 0 := by
        have hev : ψ =ᶠ[nhds (x - z)] fun _ => (0:ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with w hw
          exact hψ₀ w hw
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · ext; simp
        · rw [iteratedFDeriv_const_of_ne hj0.ne']; rfl
      rw [h2, norm_zero, mul_zero]
  have hjets := signed_incr_weighted_spatial_jets (volume : Measure Pos) (ball (0:Pos) 4) isOpen_ball 8 H
    (fun x z => ftaylorSeries ℝ (fun x => H x z) x) C W hWi
    (fun x _ j _ => hmeas j x) hb
    (ae_of_all _ fun z => by
      have h1 := (((hHs z).of_le (show ((8:ℕ) : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr (le_top : (8:ℕ∞) ≤ ⊤))).contDiffOn
        (s := ball (0:Pos) 4)).ftaylorSeriesWithin isOpen_ball.uniqueDiffOn
      refine h1.congr_series fun k _ x hx => ?_
      exact iteratedFDerivWithin_of_isOpen k isOpen_ball hx)
  refine ((hjets.2 x hx j hj).2).trans (le_of_eq ?_)
  rw [hW, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]

/-- The smooth affine marker. -/
theorem mkr_marker (P : Prof) (hP : P.Ok) :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (F : Pred) (N : ℕ) (s : ℝ), F.P = P → F.α ≤ F.θ →
      ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) → ∀ i k : Fin N, i ≠ k →
      ∀ Em : ℝ → ℝ, (∀ t, Em t ∈ Icc (0:ℝ) 1) →
      let M := fun x => signedIncrAffineMarker (F := F) s Zh (Function.update ξ i x) Em i k
      ContDiff ℝ ∞ M ∧ (∀ x, 0 ≤ M x ∧ M x ≤ 1) ∧
        ∀ x : Pos, ‖x‖ < 3 → ∀ j ≤ 8, ‖iteratedFDeriv ℝ j M x‖ ≤ Cm := by
  let ψ' := fun x : Pos => P.ψm (-x)
  have hs : ContDiff ℝ ∞ ψ' := hP.ψm.smooth.comp contDiff_id.neg
  have hψ' (x : Pos) (hx : 1 < ‖x‖) : ψ' x = 0 := hP.ψm.support _ (by rw [norm_neg]; linarith)
  have hcs : HasCompactSupport ψ' := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:Pos) 1) fun x hx => hψ' x ?_
    simpa [mem_closedBall, dist_zero_right] using hx
  have hex : ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j ψ' x‖ ≤ C := fun j =>
    (hs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hcs.iteratedFDeriv j)
  choose C hC using hex
  have hC0 : ∀ j, 0 ≤ C j := fun j => (norm_nonneg _).trans (hC j 0)
  set V := volume.real (closedBall (0:Pos) 5) with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨(∑ j ∈ Finset.range 9, C j) * V, mul_nonneg (Finset.sum_nonneg fun j _ => hC0 j) hV0, ?_⟩
  intro F N s hFP hα Zh ξ hξ i k hik Em hEm M
  set R := scRf N
  let Y₀ := fun t => (F.rel s Zh i k t).1 + R • ξ k
  let f (t : Icc F.α F.θ) (z : Pos) := Em t * P.ωm (R⁻¹ * ‖Y₀ t + R • z‖)
  let m := fun z => ⨆ t, f t z
  have hfc (t : Icc F.α F.θ) : Continuous (f t) :=
    continuous_const.mul (hP.ωm.1.continuous.comp (continuous_const.mul
      (continuous_const.add (continuous_id.const_smul R)).norm))
  have hf₀ (t : Icc F.α F.θ) (z : Pos) : 0 ≤ f t z ∧ f t z ≤ 1 :=
    mul_unit_bounds (hEm t) (hP.ωm.2.1 _)
  have hb (z : Pos) : BddAbove (range fun t => f t z) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (hf₀ t z).2⟩
  have hm : Measurable m := (lsc_ciSup_real f hfc hb).measurable
  have hmb (z : Pos) : |m z| ≤ 1 := by
    have h₀ : 0 ≤ m z := (hf₀ ⟨F.α, le_rfl, hα⟩ z).1.trans (le_ciSup (hb z) ⟨F.α, le_rfl, hα⟩)
    rw [abs_of_nonneg h₀]
    haveI : Nonempty (Icc F.α F.θ) := ⟨⟨F.α, le_rfl, hα⟩⟩
    exact ciSup_le (fun t => (hf₀ t z).2)
  have hm01 (z : Pos) : 0 ≤ m z ∧ m z ≤ 1 :=
    ⟨(hf₀ ⟨F.α, le_rfl, hα⟩ z).1.trans (le_ciSup (hb z) ⟨F.α, le_rfl, hα⟩),
      (le_abs_self _).trans (hmb z)⟩
  obtain ⟨hGs, hGj⟩ := mkr_convolution ψ' m hs hψ' C hC hm hmb
  set G := fun x => ∫ z, m z * ψ' (x - z) with hGd
  have hM0 : ∀ x, M x = PartF.Level1.markerW Em (fun t => Y₀ t + R • (-x)) R P.ωm P.ψm F.α F.θ := by
    intro x
    unfold M signedIncrAffineMarker
    rw [hFP]
    simp only [Function.update_self, Function.update_of_ne hik.symm]
    congr 1
    funext t
    unfold Y₀
    rw [smul_sub, smul_neg]
    abel
  have hMG : M = fun x => G (-x) := by
    funext x
    rw [hM0, signed_incr_marker_translate Em Y₀ R P.ωm P.ψm F.α F.θ (-x), hGd]
    simp [ψ', m, f, neg_sub]
  have hM01 : ∀ x, 0 ≤ M x ∧ M x ≤ 1 := by
    intro x
    rw [hM0]
    unfold PartF.Level1.markerW
    set g : Pos → ℝ := fun ξ => ⨆ t : Icc F.α F.θ, Em t * P.ωm (R⁻¹ * ‖Y₀ t + R • (-x) + R • ξ‖) with hg
    have hg01 : ∀ ξ, 0 ≤ g ξ ∧ g ξ ≤ 1 := by
      intro ξ
      have he : g ξ = m (ξ + -x) := by
        simp only [hg, m, f, smul_add, add_assoc, add_comm (R • ξ)]
      rw [he]
      exact hm01 _
    have hψ0 := hP.ψm.nonneg
    have hψi : Integrable P.ψm := by
      refine hP.ψm.smooth.continuous.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (isCompact_closedBall (0:Pos) 1) fun y hy => hP.ψm.support y ?_
      have : 1 < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
      linarith
    refine ⟨integral_nonneg fun ξ => mul_nonneg (hψ0 ξ) (hg01 ξ).1, ?_⟩
    refine (integral_mono_of_nonneg (ae_of_all _ fun ξ => mul_nonneg (hψ0 ξ) (hg01 ξ).1) hψi
      (ae_of_all _ fun ξ => mul_le_of_le_one_right (hψ0 ξ) (hg01 ξ).2)).trans_eq hP.ψm.one
  refine ⟨?_, hM01, fun x hx j hj => ?_⟩
  · rw [hMG]
    exact hGs.comp contDiff_id.neg
  · have hx' : -x ∈ ball (0:Pos) 4 := by
      rw [mem_ball, dist_zero_right, norm_neg]; linarith
    have h1 := norm_iteratedFDeriv_affine_le G (-(ContinuousLinearMap.id ℝ Pos)) 0 j
      (hGs.of_le (show (j : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)) x
    have he : (fun x : Pos => G ((-(ContinuousLinearMap.id ℝ Pos)) x + 0)) = M := by
      rw [hMG]; funext y; simp
    have he' : (-(ContinuousLinearMap.id ℝ Pos)) x + 0 = -x := by simp
    rw [he, he'] at h1
    have hn : ‖-(ContinuousLinearMap.id ℝ Pos)‖ ≤ 1 := by
      rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
    refine h1.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hn)).trans ((hGj _ hx' j hj).trans ?_))
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := C) (fun j _ => hC0 j)
      (Finset.mem_range.mpr (by omega))) hV0

end ChaosF.S7
