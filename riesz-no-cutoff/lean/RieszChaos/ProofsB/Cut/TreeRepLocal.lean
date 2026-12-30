module

public import RieszChaos.ProofsB.Cut.ForestMarked

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology

/-- On small ordinary marks the actual symbol can be evaluated using a
Lipschitz symbol with arbitrarily small power cost. -/
theorem cut_tree_rep_local (D : CutTrial) (hD : cut_forest_ordinary D)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∃ a : ℝ → Phase → Pos,
    (∀ t z z', ‖a t z - a t z'‖ ≤ C*(N:ℝ)^η * phaseDist z z') ∧
    ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (i j k : Fin N) (Z : Config N), i ≠ j → (k = i ∨ k = j) →
    Z ∈ cut_tri_good_marks D s N δ → ∀ u ∈ Icc 0 (signH D.row N),
    let z := predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z
    D.a N (flowClamp D.T (s+u)) z = a (s+u) z := by
  rcases hD with h | ⟨_,hf,a,ha,he⟩
  · obtain ⟨L,hL,H⟩ := h.1.toBaseProfile.score_boundedLipschitz.lipschitz
    refine ⟨η,hη,L,hL,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
    refine ⟨fun t => velocityScore D.g (flowClamp D.T t), ?_, ?_⟩
    · intro t z z'
      refine (H _ (flowClamp_mem D.hT _) z z').trans ?_
      have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hL (Real.one_le_rpow hN hη.le)) (phaseDist_nonneg _ _)
    · intros
      rw [h.2.2 N]
  · obtain ⟨τ,hτ,L,hL,HL⟩ := cut_repeat_sym_truncated_bounds D.hT ha D.hχ hη
    obtain ⟨B,hB,HB⟩ := cut_repeat_sym_good_phase (flow := D.flow) D.hα hf D.hχ D.hrow D.hd
    have ht : Tendsto (fun N : ℕ => B * (N:ℝ)^(τ/2-τ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((tendsto_rpow_neg_atTop (show 0 < τ-τ/2 by linarith)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul B
    refine ⟨τ/2,by positivity,L,hL,?_⟩
    filter_upwards [HB,ht.eventually (Iic_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℕ)]
      with N H hb hn
    refine ⟨fun t => mthree_truncated_symbol D.χ ((N:ℝ)^τ) a (flowClamp D.T t),
      (HL N hn).2.2,?_⟩
    intro s hs n hp i j k Z hij hk hz u hu z
    have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
    have hsmall : B * (N:ℝ)^(τ/2) ≤ (N:ℝ)^τ := by
      have h := mul_le_mul_of_nonneg_right (show B * (N:ℝ)^(τ/2-τ) ≤ 1 from hb)
        (Real.rpow_nonneg hN.le τ)
      rwa [mul_assoc,← Real.rpow_add hN,sub_add_cancel,one_mul] at h
    have hp' : phaseNorm z ≤ (N:ℝ)^τ := (H s hs n hp i j k Z hij hk hz.1 u hu).trans
      ((mul_le_mul_of_nonneg_left (hz.2 k).le hB).trans hsmall)
    rw [he N]; exact (mthree_truncated_symbol_one D.hχ (Real.rpow_pos_of_pos hN τ) _ hp').symm

end RieszChaos.ProofsB
