module

public import ChaosF.Section7.Proofs.SignedNearTubeEnvelope

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 Classical

/-- The conditional replacement envelope as a sum of retained tube
masses, with coefficients given by the actual capped near-source bound.
This identity is pointwise on the source box, before taking the
conditional mean or variance. -/
theorem signed_near_replacement_envelope {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (ha : L.I.a ∈ paddedWindow F.E.T pad)
    (hW : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad)
    (hsmall : Cf*L.I.h^2 ≤ 1/24)
    (hε : 0 < F.E.ε N) (hh : 0 < L.I.h) (hd : 0 < rr L)
    (y : ℝ) (hy : 2*rr L ≤ y) (K : ℕ) (hK : y/rr L ≤ (2:ℝ)^K)
    (R : ℝ) (V : ℕ → ℕ) (hv : ∀ k∈Finset.range (K+1),
      2*(R+Cf*L.I.h) ≤ (2:ℝ)^(V k)*(y/(2:ℝ)^k/L.I.h))
    {ι : Type*} [Fintype ι] (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (x : ι → Phase) (hx : ∀ i, ‖(x i).2‖ ≤ R)
    (z : Phase) (hz : ‖z.2‖ ≤ R) (cap : ℝ) (hcap : 0 ≤ cap) :
    let r := fun k : ℕ => y/(2:ℝ)^k
    let U := fun k => (Finset.range (V k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
    let hit := fun k u i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
      ‖(F.E.φ t L.I.a (x i)).1-(F.E.φ t L.I.a z).1‖ ≤ r k ∧
      ‖(F.E.φ t L.I.a (x i)).2-(F.E.φ t L.I.a z).2‖ ≤ u
    let B := fun p => outForce χ F.E.ζ (F.E.ε N) (rr L) p-outForce χ F.E.ζ (F.E.ε N) y p
    (∑ i, π i*min cap ‖signedKernelImpulse F L B (x i) z‖) ≤
      ∑ k∈Finset.range (K+1), ∑ u∈U k,
        min cap (1600*charge N/(r k*u))*(∑ i∈Finset.univ.filter (fun i => hit k u i), π i) := by
  classical
  let r := fun k : ℕ => y/(2:ℝ)^k
  let U := fun k => (Finset.range (V k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
  let hit := fun k u i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
    ‖(F.E.φ t L.I.a (x i)).1-(F.E.φ t L.I.a z).1‖ ≤ r k ∧
    ‖(F.E.φ t L.I.a (x i)).2-(F.E.φ t L.I.a z).2‖ ≤ u
  let K' := Finset.range (K+1)
  let C := fun k u => min cap (1600*charge N/(r k*u))
  let D := fun i k u => if hit k u i then C k u else 0
  have hdom (i) := signed_near_tube_envelope L χ hχ P Bs T pad Cf cf h hL ha hW
    hsmall hε hh hd y hy K hK R (x i) z (hx i) hz V hv cap hcap
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdom i) (hπ i))).trans_eq ?_
  change (∑ i, π i*(∑ k∈K',∑ u∈U k,D i k u)) = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  change π i*D i k u = (if hit k u i then C k u*π i else 0)
  unfold D
  split_ifs <;> simp [C,mul_comm]

end ChaosF.S7
