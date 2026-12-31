module

public import RieszChaos.ProofsB.SignCore.SgeReadout
public import RieszChaos.ProofsB.SignCore.SgePathTarget

/-! # The endpoint cap from the shared estimate on the two paths -/
@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

theorem sge_mark_endpoint {D : CutTrial} {N₀ r n J m : ℕ} {δ δ₀ κ C : ℝ} (hC : 0 ≤ C)
    (hp : ∀ (p : SgmPar D r N₀) (e : Fin r) (k : Fin p.N),
      (k = sgaLeft (p.blocks e) ∨ k = sgaRight (p.blocks e)) →
      ContDiffOn ℝ (⊤ : ℕ∞) (sgeMarkPath n p e k) (sgmU δ δ₀ p) ∧
      ∀ x ∈ sgmU δ δ₀ p, ∀ j : ℕ, 1 ≤ j → j ≤ J →
        ∀ a : Fin j → Fin r × SgmK,
          ‖iteratedFDeriv ℝ j (sgeMarkPath n p e k) x (fun i => Pi.single (a i) 1)‖ ≤
            C * (if ∀ i, (a i).1 = e then 1 else (p.N : ℝ) ^ (-(κ / 2))) *
              sgmW κ m p (insert e (Finset.univ.image fun i => (a i).1)) x) :
    (∀ p : SgmPar D r N₀, ContDiffOn ℝ ∞ (sgmY n p) (sgmU δ δ₀ p)) ∧
    ∃ B : ℝ, 0 ≤ B ∧
      SgeEndpointCap (sgmU (D := D) (N₀ := N₀) (r := r) δ δ₀) (sgmW κ m) (sgmY n)
        (fun p => (p.N : ℝ) ^ (-(κ / 2))) J B := by
  let A := ∑ j, ‖phaseCoordB j‖
  have hA : 0 ≤ A := by unfold A; positivity
  have hL (j) : ‖phaseCoordB j‖ ≤ A :=
    Finset.single_le_sum (fun i _ => norm_nonneg (phaseCoordB i)) (Finset.mem_univ j)
  have hright (p : SgmPar D r N₀) (e : Fin r) := hp p e _ (Or.inr rfl)
  have hleft (p : SgmPar D r N₀) (e : Fin r) := hp p e _ (Or.inl rfl)
  have heq (p : SgmPar D r N₀) (i : Fin r × SgmK) :
      (fun y => sgmY n p y i) = fun y => phaseCoordB i.2
        (sgeMarkPath n p i.1 (sgaRight (p.blocks i.1)) y -
         sgeMarkPath n p i.1 (sgaLeft (p.blocks i.1)) y) := by
    funext y
    simp only [sgmY, sgaEndpoint, scalePhase_sub, sgeMarkPath, sgmZ]
  refine ⟨?_, 2 * A * C, by positivity, ?_⟩
  · intro p
    apply contDiffOn_pi.mpr
    intro i
    change ContDiffOn ℝ ∞ (fun y => sgmY n p y i) _
    rw [heq]
    exact (phaseCoordB i.2).contDiff.comp_contDiffOn
      ((hright p i.1).1.sub (hleft p i.1).1)
  · intro p x hx i j hj hJ a
    rw [heq]
    have ho : IsOpen (sgmU δ δ₀ p) := Metric.isOpen_thickening
    have ht := sge_coordinate_sub (phaseCoordB i.2)
      ((hright p i.1).1.contDiffAt (ho.mem_nhds hx))
      ((hleft p i.1).1.contDiffAt (ho.mem_nhds hx))
      (fun t => Pi.single (a t) 1) (hL i.2)
      ((hright p i.1).2 x hx j hj hJ a)
      ((hleft p i.1).2 x hx j hj hJ a)
    simp only [mul_assoc] at ht ⊢
    exact ht

#print axioms sge_mark_endpoint
end RieszChaos.ProofsB
