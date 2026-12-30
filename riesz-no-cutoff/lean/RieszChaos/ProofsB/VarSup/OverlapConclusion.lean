module

public import RieszChaos.ProofsB.VarSup.OverlapRate
public import RieszChaos.ProofsB.VarSup.OverlapBound
public import RieszChaos.ProofsB.VarSup.OverlapSelf
public import RieszChaos.ProofsB.VarSup.OverlapChoices

/-! # From the microscopic correction to the uniform overlap bound (TeX 225–233, 368–429) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

/-- The Coulomb microscopic estimate is the only input besides the profile.
Its definitions are expanded here to keep this module independent of the
file stating that estimate. The zero-particle case is separate. -/
theorem varSup_overlap {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    (h : ∀ S : (N : ℕ) → ℝ → Config N → Config N,
      (∀ N, IsRieszParticleFlow 2 (S N)) →
      ∃ P : (N : ℕ) → ℝ → Config N → ℝ,
        (∀ N, Measurable (Function.uncurry (P N))) ∧
        (∀ N, VarSupTransport T (S N) (P N)) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ N r, r ∈ Icc (0 : ℝ) T → ∀ z, |P N r z| ≤ C) ∧
        (∀ N r, r ∈ Icc (0 : ℝ) T →
          Integrable (P N r) (productLaw f r N) ∧
          Integrable (varSupResidualAt T f (S N) (P N) r) (productLaw f r N)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
          sSup (range fun r : Icc (0 : ℝ) T =>
            ENNReal.ofReal ((N : ℝ)^coulombOmega * (∫ z, |P N r z| ∂productLaw f r N) +
              (N : ℝ)^(-coulombOmega) *
                (∫ z, |varSupResidualAt T f (S N) (P N) r z| ∂productLaw f r N)))
            ≤ ENNReal.ofReal (K * (N : ℝ)^ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ), 0 < n → ∀ S : ℝ → Config n → Config n,
        IsRieszParticleFlow 2 S → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
          tvDistPaper (particleLaw S (f s) (t-s)) (productLaw f t n) ≤
            C * (n : ℝ)^ε * varSupOverlapRate n (t-s) := by
  obtain ⟨B,hB,hV⟩ := varSup_overlap_self hf
  intro ε hε
  apply varSup_overlap_choices hf hε
  intro S hS
  obtain ⟨P,hm,hP,⟨C,hC,hc⟩,hi,hp⟩ := h S hS
  obtain ⟨K,hK,hk⟩ := hp ε hε
  refine ⟨Real.exp C * (2 * K + B),by positivity,?_⟩
  filter_upwards [hk,eventually_gt_atTop 0] with N hN hn
  intro s t hs hst ht
  have bounds (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) :
      (∫ z, |P N r z| ∂productLaw f r N) ≤ K * (N : ℝ)^ε * (N : ℝ)^(-coulombOmega) ∧
      (∫ z, |varSupResidualAt T f (S N) (P N) r z| ∂productLaw f r N) ≤
        K * (N : ℝ)^ε * (N : ℝ)^coulombOmega := by
    apply varSup_overlap_split hn (integral_nonneg fun z => abs_nonneg _)
      (integral_nonneg fun z => abs_nonneg _) (by positivity)
    refine le_trans ?_ hN
    exact le_sSup ⟨⟨r,hr⟩,rfl⟩
  apply varSup_overlap_rate hn hε hC hK hB hst le_rfl le_rfl
  exact varSup_overlap_bound hf (hS N) hn (hP N) (hm N) hs hst ht hB (by positivity)
    (fun _ hr => varSup_overlap_prob hf hr N) (hV N hn) (hc N) (hi N)
    (fun r hr => (bounds r hr).1) (fun r hr => (bounds r hr).2)

end RieszChaos.ProofsB
