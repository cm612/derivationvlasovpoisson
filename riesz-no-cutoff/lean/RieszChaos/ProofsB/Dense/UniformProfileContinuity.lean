module

public import RieszChaos.ProofsB.Dense.AffinityContinuityFromLogs
public import RieszChaos.ProofsB.Dense.VlasovLogStability
public import RieszChaos.ProofsB.Dense.FiniteLogDistance
public import RieszChaos.ProofsB.Dense.InitialLogLipschitz

/-! # Uniform field and score bounds imply continuity of the true affinities -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

structure DenseCommonFrameBounds (A T : ℝ) (X : CbSmoothProfile  →  FixedDatumRaw) where
  frame : CbSmoothProfile  →  ℝ  →  ℝ  →  Phase  →  Phase
  hFrame : ∀ u ∈ profileOA A, DenseShortFrame 2 T (fixedDatumProfile (X u)) (frame u)
  C : ℝ
  R : ℝ
  Q : ℝ
  hC : 0 ≤ C
  hR : 0 ≤ R
  hQ : 0 ≤ Q
  timeSmall : ((8*Real.pi*R+2)*Q)*T ≤ 1/2
  field : ∀ u ∈ profileOA A, ∀ t ∈ fixedTimeInterval T, ∀ x,
    ‖rieszField 2 (fixedDatumProfile (X u)) t x‖ ≤ C
  density : ∀ u ∈ profileOA A, ∀ t ∈ fixedTimeInterval T, ∀ x,
    |spatialDensity (fixedDatumProfile (X u)) t x| ≤ R
  score : ∀ u ∈ profileOA A, ∀ t ∈ fixedTimeInterval T, ∀ z,
    ‖velocityScore (fixedDatumProfile (X u)) t z‖ ≤ Q

/-- The actual observed affinity depends continuously on the profile,
using only uniform local analytical bounds and the canonical flow.
No stability assumption on already-evolved densities is needed. -/
theorem dense_canonical_affinity_continuity_of_uniform_frame {A T t : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hN : 1 ≤ N) (ht : t∈fixedTimeInterval T) (k : ℕ → ℕ) (hk : k N ≤ N)
    (X : CbSmoothProfile → FixedDatumRaw)
    (hData : ∀ u∈profileOA A, IsSmoothFixedDatum T (X u))
    (hInit : ∀ u∈profileOA A, fixedDatumInitial (X u)=normalizedExpDensity u)
    (B : DenseCommonFrameBounds A T X) (choice : FixedQChoice) :
    ContinuousOn (fun u=>denseProfileAffinity k (denseCanonicalDatum ∘ X) u N choice t)
      (profileOA A) := by
  apply dense_canonical_affinity_continuous_from_logs hN ht k hk X hData hInit 4 (by norm_num)
    ?_ choice
  intro u hu v hv z
  have hX := (hData u hu).toFinite 1
  have hY := (hData v hv).toFinite 1
  let d := cbSmoothSeminorm 0 (u-v)
  have hinit (q : Phase) :
      |Real.log (fixedDatumProfile (X u) 0 q)-Real.log (fixedDatumProfile (X v) 0 q)| ≤ 2*d := by
    rw [hX.initial_eq,hY.initial_eq,hInit u hu,hInit v hv]
    exact dense_initial_log_modulus u v q
  have hLip (q p : Phase) :
      |Real.log (fixedDatumProfile (X v) 0 q)-Real.log (fixedDatumProfile (X v) 0 p)|
        ≤ (2+A)*‖q-p‖ := by
    rw [hY.initial_eq,hInit v hv]
    exact dense_initial_log_lipschitz hv q p
  have hfinite := dense_vlasov_finite_log_distance hX hY (B.hFrame u hu) (B.hFrame v hv)
    B.C (2*d) (2+A) B.hC (by linarith) (B.field u hu) (B.field v hv) hinit hLip
  have H := dense_vlasov_log_stability hX hY (B.hFrame u hu)
    B.R B.Q (2*d) B.hR B.hQ B.timeSmall (B.density u hu) (B.density v hv)
    (B.score v hv) hinit ⟨_,hfinite⟩ t ht z
  exact H.trans_eq (by dsimp [d]; ring)

end RieszChaos.ProofsB
