module
public import ChaosF.Section5.Proofs.FutureMixedVelocity

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S3

/-- A positive one-visit occupation test supplies a genuine enlarged-ball
hit on the tested interval. -/
theorem future_one_witness (E : Env) (t₀ H r v : ℝ) (hH : 0≤H) (hr : 0<r) (hv : 0<v)
    (back vel : Bool) (x y : Phase) (h : 0<futureOneKernel E t₀ H r v back vel x y) :
    ∃ s∈Icc 0 H, ‖(ref E.φ t₀ ((if back then -1 else 1)*s) x).1-
      (ref E.φ t₀ ((if back then -1 else 1)*s) y).1‖≤2*r ∧
        (vel=true → ‖(ref E.φ t₀ ((if back then -1 else 1)*s) x).2-
          (ref E.φ t₀ ((if back then -1 else 1)*s) y).2‖≤2*v) := by
  unfold futureOneKernel at h
  split at h
  · next hOcc =>
    by_contra! hno
    have hEq : (∫ t in Ioc 0 H,futureOneIndicator E t₀ H r v back vel ((x,y),t))=0 := by
      calc
        _ = ∫ _ in Ioc 0 H,(0:ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro t ht
          dsimp only [futureOneIndicator]
          rw [RepulsiveChaos.tpClamp_of_mem (Ioc_subset_Icc_self ht)]
          exact if_neg (fun h=>let hh := hno t (Ioc_subset_Icc_self ht) h.1; (not_le_of_gt hh.2) (h.2 hh.1))
        _ = 0 := by simp
    unfold futureOneOccupation at hOcc
    rw [hEq] at hOcc
    exact (not_le_of_gt (div_pos hr (by positivity))) hOcc
  · simp at h
end ChaosF.Proofs
