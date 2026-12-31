module

public import RieszChaos.ProofsB.Cut.SubMixtureShift
public import RieszChaos.ProofsB.Mid.MidVectorTriangularDrift

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

/-- The annulus average used by the shift, with its physical centring
formed under the sampling density. -/
noncomputable def cut_sub_mix_annulus_signal (D : CutTrial) (N : ℕ)
    (c B ν s : ℝ) (p z : Phase) (t : ℝ) : Pos :=
  let r := micClamp D.T t
  midAnnulusClamped D.α D.T D.χ c B ν (D.F N) r (D.flow.Φ r s p) (D.flow.Φ r s z)

/-- The free drift only uses the composition law of the generating
flow. The physical centring remains inside the signal under (F_N). -/
theorem cut_sub_mix_annulus_drift (D : CutTrial) (N : ℕ) (c B ν : ℝ) {L s : ℝ}
    (hL : 0 < L) (hs : s ∈ profileTimeInterval D.T) (p z : Phase)
    (hG : Continuous (cut_sub_mix_annulus_signal D N c B ν s p z)) :
    let G := cut_sub_mix_annulus_signal D N c B ν s p z
    HasDerivWithinAt (fun r =>
      midAClamped D.α D.T D.χ c B ν L (D.F N) D.flow.Φ r
        (D.flow.Φ r s p) (D.flow.Φ r s z))
      (L⁻¹ • (∫ u in (0:ℝ)..L, G (s+u)) -
        midAnnulusClamped D.α D.T D.χ c B ν (D.F N) s p z)
      (profileTimeInterval D.T) s := by
  intro G
  have hrep (r : ℝ) (hr : r ∈ profileTimeInterval D.T) :
      midAClamped D.α D.T D.χ c B ν L (D.F N) D.flow.Φ r
        (D.flow.Φ r s p) (D.flow.Φ r s z) =
      ∫ u in (0:ℝ)..L, (1-u/L) • G (r+u) := by
    unfold midAClamped
    rw [micClamp_of_mem hr]
    apply intervalIntegral.integral_congr
    intro u _
    let t := micClamp D.T (r+u)
    have ht : t ∈ profileTimeInterval D.T := micClamp_mem D.hT _
    change (1-u/L) • midAnnulusClamped D.α D.T D.χ c B ν (D.F N) t
        (D.flow.Φ t r (D.flow.Φ r s p)) (D.flow.Φ t r (D.flow.Φ r s z)) =
      (1-u/L) • midAnnulusClamped D.α D.T D.χ c B ν (D.F N) t (D.flow.Φ t s p) (D.flow.Φ t s z)
    rw [D.frame.characteristics.composition t ht r hr s hs p,
      D.frame.characteristics.composition t ht r hr s hs z]
  have hg0 : G s = midAnnulusClamped D.α D.T D.χ c B ν (D.F N) s p z := by
    unfold G cut_sub_mix_annulus_signal
    simp only [micClamp_of_mem hs,D.frame.characteristics.identity s hs p,
      D.frame.characteristics.identity s hs z]
  have hd := mid_vector_tri_drift G hG hL s
  rw [hg0] at hd
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall hrep) (hrep s hs)

theorem cut_sub_mix_primitive_drift (D : CutTrial) (N : ℕ) (r : ℝ) {h s : ℝ}
    (hh : 0 < h) (hs : s ∈ profileTimeInterval D.T) (z w : Phase)
    (hβ : ContinuousOn (fun q : ℝ × Phase × Phase =>
      shellSymmetrisedKernel D.α D.χ r (D.F N) q.1 q.2.1 q.2.2)
      (profileTimeInterval D.T ×ˢ (univ : Set (Phase × Phase)))) :
    HasDerivWithinAt (fun t =>
      shlP D.T h D.α D.χ r (D.F N) D.flow.Φ (micClamp D.T t)
        (D.flow.Φ t s z) (D.flow.Φ t s w))
      (micTriDrift D.T h (shellSymmetrisedKernel D.α D.χ r (D.F N)) D.flow.Φ s z w)
      (profileTimeInterval D.T) s := by
  have hd := mic_tri_hasDerivWithinAt D.hT D.frame hh hβ hs z w
  have he (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :
      shlP D.T h D.α D.χ r (D.F N) D.flow.Φ (micClamp D.T t)
        (D.flow.Φ t s z) (D.flow.Φ t s w) =
      micTriKernel D.T h (shellSymmetrisedKernel D.α D.χ r (D.F N)) D.flow.Φ t
        (D.flow.Φ t s z) (D.flow.Φ t s w) := by
    rw [micClamp_of_mem ht]
    rfl
  exact hd.congr he (he s hs)

end RieszChaos.ProofsB
