module

public import RieszChaos.ProofsB.ZeroSub.ZsbTailBack
public import RieszChaos.ProofsB.ZeroSub.ZsbFixed

/-! # Mean error from the duration estimate, with the same representatives -/
@[expose] public section

open MeasureTheory Set RieszChaos.Proofs

namespace RieszChaos.ProofsB

variable {α T : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}
  {D : LinearisedData α T f}

theorem zsb_small (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (hχ : SmoothCutoff χ)
    {P : ZsbArray D (zsbF hα hf g) χ} (hfixed : ZsbFixed P)
    (hdur : ∀ d : ℝ, 0 < d → d ≤ 2 - α → d < 1/2 → ∀ l : ℝ, 0 < l → l < 1/8 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, R ≤ 1 →
        ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ processTimeInterval T,
        ∀ t ∈ processTimeInterval T, s ≤ t → ∀ z w,
        |(P R hR N hN).P s t z w| ≤ C * R^(-1+d) *
          (zsbF hα hf g N 0 z)^(-(2*l)) * (zsbF hα hf g N 0 w)^(-(2*l))) :
    ZsbSmall P := by
  refine ⟨hdur, fun d hd hd' hd'' => ?_⟩
  let l : ℝ := 1/16
  have hl : 0 < l := by unfold l; norm_num
  have hu : l < 1/8 := by unfold l; norm_num
  obtain ⟨A,hA,ha⟩ := hdur d hd hd' hd'' l hl hu
  obtain ⟨B,hB,hb⟩ := zsb_tail_back hα hf hg D hχ hd' hl hu
  refine ⟨A * B, by positivity, fun R hR hR' n hn s hs t ht hst => ?_⟩
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have ht' : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨hm,hi,hb'⟩ := hb R hR hR' n hn s hs'
  obtain ⟨_,_,hfix⟩ := hfixed R hR l hl hu
  have hp := ((hfix n hn).2 s hs' t ht').1.continuous.measurable
  haveI : IsProbabilityMeasure (vlasovMeasure (zsbF hα hf g n) 0) :=
    zer_oneParticle_isProb _ ((zsb_family hα hf hg).prob n 0 (FlatM4.pr_zero_mem_interval hf))
  have h := zsb_tail_pairing
    (P := (P R hR n hn).P s t)
    (Q := fun z y => pulledBackKernel α (zsbF hα hf g n) D.Φ s z y -
      regularisedPulledBackKernel α χ R (zsbF hα hf g n) D.Φ s z y)
    (w := fun z => zsbF hα hf g n 0 z ^ (-(2*l)))
    (hp.mul hm).aestronglyMeasurable hi hb'
    (show 0 ≤ A * R^(-1+d) by positivity) (ha R hR hR' n hn s hs t ht hst)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [mul_mul_mul_comm, ← Real.rpow_add hR, show -1+d+(1+d) = 2*d by ring]

#print axioms zsb_small

end RieszChaos.ProofsB
