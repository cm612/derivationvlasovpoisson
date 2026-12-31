module

public import VPFPChaos.Tracking.A1.PotentialGradient
public import VPFPChaos.Tracking.A1.BallAverage
public import VPFPChaos.Tracking.A1.TwoBall

/-!
# Block A1: Newton identities and ball averages

Assembly of the three pointwise Newton identities, the two one-ball clauses and the
two two-ball clauses into the exact frozen interface proposition `trkA1All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open VPFPChaos.Tracking.Interface

/-- **Block A1.** Newton's theorem for the twice-mollified Coulomb interaction and the
one-ball and two-ball averaging formulas. -/
theorem trkA1_all : trkA1All := by
  intro φ hφ a ha
  exact ⟨trkA1_g_nonneg hφ ha, trkA1_A_eq_neg_gradient hφ ha,
    trkA1_A_norm_bound hφ ha, (trkA1_oneBall hφ ha).1, (trkA1_oneBall hφ ha).2,
    (trkA1_twoBall_conjuncts hφ ha).1, (trkA1_twoBall_conjuncts hφ ha).2⟩

end VPFPChaos.Tracking.A1
