module

public import VPFPChaos.Tracking.H4.Close.BDomain
public import VPFPChaos.Tracking.H4.Close.DAlive
public import VPFPChaos.Tracking.H4.Close.DBounds
public import VPFPChaos.Tracking.H4.Close.DDens2
public import VPFPChaos.Tracking.H4.Close.Defs2

/-!
# Pointwise facts for the flux bound

A positive weight forces the configuration to be alive, so the `c`-values are below `B` and the
pairwise distances are at least `N^{-4}`. A bounded measurable function is locally integrable, and
the flux identity tested against `ψ e_l` bounds the scalar test pairing by a lintegral.

Main declarations: `trkH4b_lt_tau_of_weight_ne`, `trkH4b_alive_pt`, `trkH4b_weight_nonneg`,
`trkH4b_locInt_of_bdd`, `trkH4b_flux_test`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The H2 weight is nonnegative. -/
theorem trkH4b_weight_nonneg {φ : Pos → ℝ} {m b M0 T : ℝ} {E : ℝ → Pos → Pos} {N n k : ℕ}
    (hk : k ≤ n) {α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} (ω : Config n × Noise n) :
    0 ≤ trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω := by
  unfold trkH2_weight trkH2_chi
  apply mul_nonneg
  · split_ifs <;> norm_num
  · exact (Real.exp_pos _).le

/-- A nonzero H2 weight at time `s` lies before the stopping time. -/
theorem trkH4b_lt_tau_of_weight_ne {φ : Pos → ℝ} {m b M0 T : ℝ} {E : ℝ → Pos → Pos} {N n k : ℕ}
    (hk : k ≤ n) {α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} (ω : Config n × Noise n)
    (hw : trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω ≠ 0) :
    s < trkH2_tau φ m N b M0 T E (Z ω) := by
  by_contra h
  apply hw
  unfold trkH2_weight trkH2_chi
  rw [if_neg h, zero_mul]

/-- On the support of a nonzero weight, the `c`-values are bounded by `B` and the configuration
is separated. -/
theorem trkH4b_alive_pt {φ : Pos → ℝ} {m b M0 T : ℝ} {E : ℝ → Pos → Pos} {N n k : ℕ}
    (hk : k ≤ n) {α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} (ω : Config n × Noise n)
    (hs0 : 0 ≤ s) (hsT : s ≤ T)
    (hw : trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω ≠ 0) :
    (∀ i, ‖trkH2_c φ (trkH2_a N) N E (Z ω) s i‖ ≤ trkH2_B b N) ∧
    (∀ i j, i ≠ j → (N : ℝ) ^ (-4 : ℝ) ≤ ‖(Z ω s i).1 - (Z ω s j).1‖) := by
  obtain ⟨hc, -, -, hsep⟩ :=
    trkH2_alive_bounds (Z ω) hs0 hsT (trkH4b_lt_tau_of_weight_ne hk ω hw)
  exact ⟨fun i => (hc i).le, fun i j hij => (hsep i j hij).le⟩

/-- A bounded measurable real function is locally integrable on a space where closed balls have
finite measure. -/
theorem trkH4b_locInt_of_bdd {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    LocallyIntegrable f μ := by
  intro x
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
  have hfin : μ (Metric.closedBall x 1) ≠ ⊤ :=
    (ProperSpace.isCompact_closedBall x 1).measure_lt_top.ne
  refine Integrable.mono' (g := fun _ => M) (integrableOn_const hfin ?_).integrable
    hf.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  · exact enorm_ne_top
  · simpa [Real.norm_eq_abs] using hM y

end VPFPChaos.Tracking.H4.Close
