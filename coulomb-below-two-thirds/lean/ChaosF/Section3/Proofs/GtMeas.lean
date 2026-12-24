module

public import ChaosF.Section3.Proofs.GtEdge
public import ChaosF.Section3.Proofs.GtTypes

/-! # Part F, Section 3: measurability of the hit sets of the general test (File 2, part 2)

The hit set `gS φ t₀ g K` of a test is closed when the slab `[s, s+l]` lies in the padded window:
it is the preimage of the closed set of pairs `gt_meet_closed` under `y ↦ (g.z, y)`. The velocity
ball `gV` is the intersection with a closed ball. Closed sets are measurable. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- The hit set of a general test is closed. -/
lemma gm_gS_closed (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (g : GTest) (K : ℝ) (hs : 0 ≤ g.s) (hsl : g.s + g.l < pad) :
    IsClosed (gS φ t₀ g K) := by
  have hpt : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hwin : ∀ u ∈ Icc g.s (g.s + g.l), t₀ + u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [ht₀.1, hu.1], by linarith [ht₀.2, hu.2]⟩
  have hC := gt_meet_closed T pad f φ hφ t₀ hpt (Icc g.s (g.s + g.l)) isCompact_Icc hwin
    g.B (K * g.U)
  have hcont : Continuous fun y : Phase => (g.z, y) :=
    continuous_const.prodMk continuous_id
  have hpre := hC.preimage hcont
  convert hpre using 1
  ext y
  exact Iff.rfl

/-- The velocity-ball hit set of a general test is closed. -/
lemma gm_gV_closed (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (g : GTest) (K : ℝ) (hs : 0 ≤ g.s) (hsl : g.s + g.l < pad) (v : Pos) (R : ℝ) :
    IsClosed (gV φ t₀ g K v R) := by
  have hball : IsClosed {y : Phase | ‖y.2 - v‖ ≤ R} :=
    isClosed_le (by fun_prop) continuous_const
  exact (gm_gS_closed T pad f φ hφ hpad t₀ ht₀ g K hs hsl).inter hball

/-- The hit set of a general test is measurable. -/
lemma gm_gS_measurable (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (g : GTest) (K : ℝ) (hs : 0 ≤ g.s) (hsl : g.s + g.l < pad) :
    MeasurableSet (gS φ t₀ g K) :=
  (gm_gS_closed T pad f φ hφ hpad t₀ ht₀ g K hs hsl).measurableSet

/-- The velocity-ball hit set of a general test is measurable. -/
lemma gm_gV_measurable (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (g : GTest) (K : ℝ) (hs : 0 ≤ g.s) (hsl : g.s + g.l < pad) (v : Pos) (R : ℝ) :
    MeasurableSet (gV φ t₀ g K v R) :=
  (gm_gV_closed T pad f φ hφ hpad t₀ ht₀ g K hs hsl v R).measurableSet

end ChaosF.Proofs

end
