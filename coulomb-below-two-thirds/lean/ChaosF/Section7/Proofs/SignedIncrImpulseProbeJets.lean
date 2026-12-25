module
public import ChaosF.Section7.Proofs.SignedIncrPathJets

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs
open scoped ContDiff

/-- The two actual impulse probes have jets proportional to their
individual fixed coarse impulses, regardless of which label is free. -/
theorem signed_incr_impulse_probe_jets (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ) (ho : L.Outer)
    (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
    (hR : 0 ≤ scRf N) (hRτ : scRf N ≤ scTau N)
    (Zh : Config N) (ξ : Fin N → Pos) (e k : Fin N) (u : ℝ) (hu : u ∈ Icc L.I.b L.T'),
    let U := fun x => Uhat F L χ Zh (signedIncrRawProbe Zh ξ e x) k u
    ContDiff ℝ 2 U ∧ ∀ x, ∀ j ≤ (2:ℕ),
      ‖iteratedFDeriv ℝ j U x‖ ≤ C*scTau N*‖Jhat F L χ Zh k‖ := by
  obtain ⟨C,hC,hjets⟩ := signed_incr_pinc_jets Cf hCf
  let D := 1+Real.exp (max 1 Cf)
  refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
  intro F N L χ P Bs T pad cf h Λ hL ho hτ hτs hR hRτ Zh ξ e k u hu
  by_cases he : k=e
  · subst k
    have hh := hjets L P Bs T pad cf h hL ho hτ hτs hR hRτ (Zh e) (Jhat F L χ Zh e) u hu
    simp only [Uhat,signedIncrRawProbe,shift,Function.update_self]
    exact ⟨hh.1,fun x j hj => (hh.2 x j hj).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.le) (norm_nonneg _))⟩
  · let z := shift Zh ξ k
    let w := Jhat F L χ Zh k
    have hEq : (fun x => Uhat F L χ Zh (signedIncrRawProbe Zh ξ e x) k u) =
        fun _ : Pos => pinc F L z u w := by
      funext x
      simp [Uhat,signedIncrRawProbe,shift,Function.update_of_ne he,z,w]
    simp only [hEq]
    refine ⟨contDiff_const,fun x j _ => ?_⟩
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (signed_incr_pinc_propagation L P Bs T pad Cf cf h hL ho z w u hu).1.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ.le) (norm_nonneg _))
    | succ j =>
      rw [iteratedFDeriv_succ_const]
      simp only [Pi.zero_apply,norm_zero]
      positivity

end ChaosF.S7
