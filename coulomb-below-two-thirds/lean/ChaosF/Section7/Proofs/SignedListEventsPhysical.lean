module
public import ChaosF.Section7.Proofs.SignedFirstListPhysical
public import ChaosF.Section7.Proofs.SignedSecondListPhysical
public import ChaosF.Section7.Proofs.SignedCrossListPhysical
public import ChaosF.Section7.Proofs.SignedExteriorListPhysical
public import ChaosF.Section7.Proofs.SignedMatchingAssembly

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical

set_option maxHeartbeats 1400000 in
/-- Put the four estimates on the same coarse product-law event, using
the identical survivor list supplied by the coarse tests. -/
theorem signed_list_events_physical (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A)
    (Cl : ℝ) (ml : ℕ)
    (hCoarse : ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ μ : Measure Phase, μ = F.hatLaw N s ∨ μ = RepulsiveChaos.markLaw F.E.f s →
        ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧ ∀ Zh ∈ G,
          ((F.canon s Zh A m₁)ᶜ.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
          ∃ S ⊆ F.canon s Zh A m₁, F.Coarse s Zh A (C * logScale N ^ m) S) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
      ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N L.I.a) G ∧
        ∀ Zh ∈ G, ∃ S ⊆ F.canon L.I.a Zh A m₁, F.Coarse L.I.a Zh A (C*logScale N^m) S ∧
          SignedListBudgets F L χ A (C*logScale N^m) Zh S := by
  by_cases hData : 0 < pad ∧ 0 < Cf ∧ 0 < cf
  · obtain ⟨hpad,hCf,hcf⟩ := hData
    obtain ⟨m₀,h₀⟩ := hCoarse
    refine ⟨m₀,?_⟩
    intro m₁ hm₁ a ha
    obtain ⟨Cg,hCg,mg,Ng,hG⟩ := h₀ m₁ hm₁ (a+1) (by linarith)
    let CΛ := 1+Cg+max 0 Cl
    let mΛ := max mg ml
    have hCΛ : 0 < CΛ := by unfold CΛ; linarith [le_max_left (0:ℝ) Cl]
    have hA₀ : 0 < A := by linarith
    obtain ⟨C₁,hC₁,N₁,h₁⟩ := signed_first_list_physical P hP Bs T pad Cf cf ((a+3)+1) A CΛ
      hpad hCf hcf (by linarith) hA₀ hCΛ.le mΛ
    obtain ⟨C₂,hC₂,N₂,h₂⟩ := signed_second_list_physical P hP Bs T pad Cf cf ((a+3)+1) A CΛ
      hpad hCf hcf (by linarith) hA₀ hCΛ.le mΛ
    obtain ⟨C₃,hC₃,N₃,h₃⟩ := signed_cross_list_physical P hP Bs T pad Cf cf ((a+2)+1) A CΛ
      hpad hCf hcf (by linarith) hA₀ hCΛ.le mΛ
    obtain ⟨C₄,hC₄,N₄,h₄⟩ := signed_exterior_list_physical P hP Bs T pad Cf cf ((a+1)+1) A CΛ
      hpad hCf hcf (by linarith) hA₀ hCΛ.le mΛ
    let C := CΛ+C₁+C₂+C₃+C₄
    let m := max mΛ 15
    refine ⟨C,by unfold C; positivity,m,max Ng (max N₁ (max N₂ (max N₃ N₄))),?_⟩
    intro F N L hN h hOut
    obtain ⟨hgN,h₁N,h₂N,h₃N,h₄N⟩ : Ng≤N ∧ N₁≤N ∧ N₂≤N ∧ N₃≤N ∧ N₄≤N := by
      simpa only [max_le_iff] using hN
    let μ := F.hatLaw N L.I.a
    let ν := Measure.pi fun _ : Fin N => μ
    let ℓ := logScale N
    let Λ := CΛ*ℓ^mΛ
    have hℓ : 1 ≤ ℓ := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
    have hℓ₀ : 0 ≤ ℓ := by linarith
    have hCgΛ : Cg ≤ CΛ := by unfold CΛ; linarith [le_max_left (0:ℝ) Cl]
    have hClΛ : max 0 Cl ≤ CΛ := by unfold CΛ; linarith
    have hgΛ : Cg*ℓ^mg ≤ Λ :=
      mul_le_mul hCgΛ (pow_le_pow_right₀ hℓ (le_max_left _ _)) (by positivity) hCΛ.le
    have hlΛ : Cl*ℓ^ml ≤ Λ := (mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) Cl) (by positivity)).trans
      (mul_le_mul hClΛ (pow_le_pow_right₀ hℓ (le_max_right _ _)) (by positivity) hCΛ.le)
    have hΛ : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le
      (by unfold CΛ; linarith [le_max_left (0:ℝ) Cl]) (one_le_pow₀ hℓ)
    have hL : L.Ok F Λ := by
      have hLp := (signed_outer_likelihood_le_pPlus L hOut.2.1 (by have := h.two; omega : 1 ≤ N)).2
      have hp : 0 ≤ pPlus L.I.h N := (show 0 ≤ likelihoodScale N by unfold likelihoodScale; positivity).trans hLp
      exact { hOut.1 with allow := ⟨hOut.1.allow.1,
        hOut.1.allow.2.trans (mul_le_mul_of_nonneg_right hlΛ hp)⟩ }
    obtain ⟨Gg,hsGg,hg⟩ := hG F N L.I.a hgN h μ (Or.inl rfl)
    obtain ⟨G₁,hs₁,hg₁⟩ := h₁ L χ hχ h h₁N hOut.2.1 Λ hΛ le_rfl hL
    obtain ⟨G₂,hs₂,hg₂⟩ := h₂ L χ hχ h h₂N hOut.2.1 Λ hΛ le_rfl hL
    obtain ⟨G₃,hs₃,hg₃⟩ := h₃ L χ hχ h h₃N hOut.2.1 Λ hΛ le_rfl hL
    obtain ⟨G₄,hs₄,hg₄⟩ := h₄ L χ hχ h h₄N hOut.2.1 Λ hΛ le_rfl hL hOut.2.2.2
    have hs₁₂ := canon_inter_good h.two (a+3) ν G₁ G₂ hs₁ hs₂
    rw [show a+3=(a+2)+1 by ring] at hs₁₂
    have hs₁₂₃ := canon_inter_good h.two (a+2) ν (G₁∩G₂) G₃ hs₁₂ hs₃
    rw [show a+2=(a+1)+1 by ring] at hs₁₂₃
    have hs₁₂₃₄ := canon_inter_good h.two (a+1) ν ((G₁∩G₂)∩G₃) G₄ hs₁₂₃ hs₄
    refine ⟨Gg∩(((G₁∩G₂)∩G₃)∩G₄),canon_inter_good h.two a ν _ _ hsGg hs₁₂₃₄,?_⟩
    intro Z hZ
    obtain ⟨S,hS,hCo⟩ := (hg Z hZ.1).2
    have hCo' := signed_coarse_widen hCo hgΛ
    have hWiden (D : ℝ) (d : ℕ) (hD : D ≤ C) (hd : d ≤ m) : D*ℓ^d ≤ C*ℓ^m :=
      mul_le_mul hD (pow_le_pow_right₀ hℓ hd) (by positivity) (by unfold C; positivity)
    have h10 : 10 ≤ m := (by decide : 10≤15).trans (le_max_right _ _)
    have h12 : 12 ≤ m := (by decide : 12≤15).trans (le_max_right _ _)
    have h15 : 15 ≤ m := le_max_right _ _
    have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
    have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
    have hff : 0 ≤ ff N := by unfold ff scTau scRf powScale; positivity
    have hgg : 0 ≤ gg N := by unfold gg charge scTau scRf powScale; positivity
    refine ⟨S,hS,signed_coarse_widen hCo' (hWiden CΛ mΛ (by unfold C; linarith) (le_max_left _ _)),?_⟩
    exact ⟨(hg₁ Z hZ.2.1.1.1 S hCo').trans (mul_le_mul_of_nonneg_right
        (hWiden C₁ 10 (by unfold C; linarith) h10) (by positivity)),
      (hg₂ Z hZ.2.1.1.2 S hCo').trans (mul_le_mul_of_nonneg_right
        (hWiden C₂ 15 (by unfold C; linarith) h15) (by positivity)),
      (hg₃ Z hZ.2.1.2 S hCo').trans (mul_le_mul_of_nonneg_right
        (hWiden C₃ 12 (by unfold C; linarith) h12) (by positivity)),
      (hg₄ Z hZ.2.2 S hCo').trans (mul_le_mul_of_nonneg_right
        (hWiden C₄ 15 (by unfold C; linarith) h15) (by positivity))⟩
  · refine ⟨0,fun _ _ _ _ => ⟨1,one_pos,0,0,?_⟩⟩
    intro F N L _ h _
    exact (hData ⟨h.env.data.pad_pos,h.env.data.C_pos,h.env.data.c_pos⟩).elim

end ChaosF.S7
