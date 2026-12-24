module
public import ChaosF.Section5.Proofs.LagReferenceBounds

@[expose] public section
namespace ChaosF.S6
open Set CoulombCutoff RepulsiveChaos ChaosF.Proofs

/-- The lag used to certify derivatives may be fixed independently of the
small offset radius. Rescaling *after* that estimate gives the full
factor (r^j) for each derivative in the frozen left offset. -/
theorem frozen_reference_jets (C : ℝ) (hC : 0≤C) :
    ∃ B : ℝ, 0≤B ∧ ∀ {T pad c : ℝ} {f : ℝ → Phase → ℝ}
      {φ : ℝ → ℝ → Phase → Phase}, ChaosData T pad C c f →
      ReferenceFlow T pad f φ → ∀ {s v r : ℝ}, 0<v → v≤1 → 0≤r →
      s∈paddedWindow T pad → (∀ σ∈Icc (0:ℝ) 1,s+v*σ∈Icc (-pad/2) (T+pad/2)) →
      ∀ z : Phase, ∀ a ∈ Icc (0:ℝ) v,
        let X := fun x : Pos => (φ (s+a) s (z.1-r • x,z.2)).1
        ContDiff ℝ 3 X ∧
          ∀ j, 1≤j → j≤3 → ∀ x, ‖iteratedFDeriv ℝ j X x‖ ≤ (B*v)*(r/v)^j := by
  obtain ⟨B,hB,h⟩ := lagReference_bounds C hC
  refine ⟨B,hB,?_⟩
  intro T pad c f φ hf hφ s v r hv hv1 hr hs hw z a ha
  let G := fun e : Phase => (φ (s+a) s (z+(v • e.1,e.2))).1
  let L : Pos →L[ℝ] Phase := (-r/v) • (ContinuousLinearMap.inl ℝ Pos Pos)
  obtain ⟨hG,hGb⟩ := h hf hφ hv hv1 hv.le le_rfl hs hw z a ha
  have he (x : Pos) : (φ (s+a) s (z.1-r • x,z.2)).1 = G (L x) := by
    unfold G
    congr 2
    change (z.1-r • x,z.2) = (z.1+v • ((-r/v) • x),z.2+(-r/v) • 0)
    rw [smul_zero,add_zero,smul_smul,show v*(-r/v) = -r by field_simp,neg_smul,sub_eq_add_neg]
  have hL : ‖L‖≤r/v := by
    rw [show L = (-r/v) • (ContinuousLinearMap.inl ℝ Pos Pos) by rfl,
      norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg hr,abs_of_pos hv]
    apply mul_le_of_le_one_right (div_nonneg hr hv.le)
    apply (ContinuousLinearMap.inl ℝ Pos Pos).opNorm_le_bound zero_le_one
    intro x
    simp [Prod.norm_def]
  change ContDiff ℝ 3 (fun x : Pos => (φ (s+a) s (z.1-r • x,z.2)).1) ∧ _
  simp only [he]
  refine ⟨hG.fst.comp L.contDiff,?_⟩
  intro j hj hj3 x
  have hh := norm_iteratedFDeriv_affine_le G L 0 j (hG.fst.of_le (by exact_mod_cast hj3)) x
  simp only [add_zero] at hh
  exact hh.trans (mul_le_mul ((hGb j hj hj3 (L x)).1)
    (pow_le_pow_left₀ (norm_nonneg _) hL _) (pow_nonneg (norm_nonneg _) _) (mul_nonneg hB hv.le))

end ChaosF.S6
