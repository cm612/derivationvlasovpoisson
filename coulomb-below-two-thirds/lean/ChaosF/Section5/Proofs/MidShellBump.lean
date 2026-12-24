module
public import ChaosF.Section5.Proofs.MidDyadicScales
public import RepulsiveChaos.Likelihood.Average
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Set Filter CoulombCutoff RepulsiveChaos
open scoped Topology

/-- Unit annular cutoff and its bounded derivatives at every order. -/
noncomputable def midBump (χ : ℝ → ℝ) (x : Pos) : ℝ := χ ‖x‖-χ (2*‖x‖)

lemma midBump_smooth (χ : ℝ → ℝ) (hχ : RadialCutoff χ) : ContDiff ℝ (⊤:ℕ∞) (midBump χ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · subst x
    refine (contDiffAt_const (c:=0)).congr_of_eventuallyEq ?_
    have h : ∀ᶠ x : Pos in 𝓝 (0:Pos), ‖x‖<1/2 := by
      exact continuous_norm.continuousAt.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [h] with y hy
    unfold midBump
    rw [hχ.inner _ (by linarith),hχ.inner _ (by linarith),sub_self]
  · exact (hχ.smooth.contDiffAt.comp x (contDiffAt_norm ℝ hx)).sub
      (hχ.smooth.contDiffAt.comp x ((contDiffAt_const (c:=2)).mul (contDiffAt_norm ℝ hx)))

lemma midBump_zero (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (x : Pos) :
    (‖x‖≤1/2 ∨ 2≤‖x‖) → midBump χ x=0 := by
  rintro (h|h)
  · unfold midBump
    rw [hχ.inner _ (by linarith),hχ.inner _ (by linarith),sub_self]
  · unfold midBump
    rw [hχ.outer _ h,hχ.outer _ (by linarith),sub_self]

lemma midBump_jet_zero (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (x : Pos) (n : ℕ)
    (hx : ‖x‖<1/2 ∨ 2<‖x‖) : iteratedFDeriv ℝ n (midBump χ) x=0 := by
  have h : midBump χ =ᶠ[𝓝 x] fun _=>0 := by
    rcases hx with h|h
    · filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds h)] with y hy
      exact midBump_zero χ hχ y (Or.inl hy.le)
    · filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds h)] with y hy
      exact midBump_zero χ hχ y (Or.inr hy.le)
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]
  cases n with
  | zero => simp
  | succ n => rw [iteratedFDeriv_succ_const]; rfl

theorem midBump_uniform (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ Bs : ℕ → ℝ, ∀ n,0≤Bs n ∧ ∀ x,‖iteratedFDeriv ℝ n (midBump χ) x‖≤Bs n := by
  have hc := midBump_smooth χ hχ
  have hb (n : ℕ) : ∃ B : ℝ, 0≤B ∧ ∀ x,‖iteratedFDeriv ℝ n (midBump χ) x‖≤B := by
    have hcont : Continuous (fun x : Pos=>‖iteratedFDeriv ℝ n (midBump χ) x‖) := (ContDiff.continuous_iteratedFDeriv' (hc.of_le (by simp) : ContDiff ℝ n (midBump χ))).norm
    have hCompact : IsCompact (Metric.closedBall (0:Pos) 2) := isCompact_closedBall _ _
    have hne : (Metric.closedBall (0:Pos) 2).Nonempty := ⟨0,Metric.mem_closedBall_self (by norm_num)⟩
    obtain ⟨p,hp,hmax⟩ := hCompact.exists_isMaxOn hne hcont.continuousOn
    refine ⟨_,norm_nonneg (iteratedFDeriv ℝ n (midBump χ) p),fun x=>?_⟩
    by_cases hx : x∈Metric.closedBall (0:Pos) 2
    · exact hmax hx
    · have hx' : 2<‖x‖ := by simpa [Metric.mem_closedBall,dist_zero_right,not_le] using hx
      rw [midBump_jet_zero χ hχ x n (Or.inr hx'),norm_zero]
      exact norm_nonneg _
  choose Bs hBs using hb
  exact ⟨Bs,hBs⟩

end ChaosF.Proofs
