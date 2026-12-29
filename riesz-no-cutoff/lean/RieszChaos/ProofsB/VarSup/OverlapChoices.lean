module

public import RieszChaos.ProofsB.VarSup.OverlapData
public import RieszChaos.ProofsB.VarSup.OverlapUniform
public import RieszChaos.Proofs.VlasovFrame

/-! # Uniformity in the choice of the particle flow -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set MeasureTheory

theorem varSup_overlap_prob {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {s : ℝ} (hs : s ∈ Icc 0 T) (n : ℕ) : IsProbabilityMeasure (productLaw f s n) := by
  obtain ⟨Φ,hΦ⟩ := Proofs.exists_vlasovFrame_proof hf.toC2
    (show IsRieszExponent 2 from ⟨by norm_num,by norm_num⟩)
  exact isProbabilityMeasure_productLaw
    (hf.isProbabilityMeasure_vlasovMeasure hΦ ⟨hs.1,by linarith [hs.2]⟩)

/-- From an eventual bound for each family of flows obtain a common
constant for every positive particle number, flow, and time window. -/
theorem varSup_overlap_choices {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ S : (n : ℕ) → ℝ → Config n → Config n,
      (∀ n, IsRieszParticleFlow 2 (S n)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        tvDistPaper (particleLaw (S n) (f s) (t-s)) (productLaw f t n) ≤
          C * (n : ℝ) ^ ε * varSupOverlapRate n (t-s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ S : ℝ → Config n → Config n,
      IsRieszParticleFlow 2 S → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        tvDistPaper (particleLaw S (f s) (t-s)) (productLaw f t n) ≤
          C * (n : ℝ) ^ ε * varSupOverlapRate n (t-s) := by
  let X (n : ℕ) := {S : ℝ → Config n → Config n // IsRieszParticleFlow 2 S} ×
    {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
  let : ∀ n, Nonempty (X n) := by
    intro n
    obtain ⟨S,hS⟩ := exists_rieszParticleFlow 2 ⟨by norm_num,by norm_num⟩ n
    exact ⟨⟨⟨S,hS⟩,⟨(0,0),le_rfl,le_rfl,hf.hT.le⟩⟩⟩
  let c (n : ℕ) (τ : ℝ) := (n : ℝ)^ε * varSupOverlapRate n τ
  have hc (n : ℕ) (hn : 0 < n) {τ : ℝ} (hτ : 0 ≤ τ) : 0 < c n τ := by
    unfold c varSupOverlapRate
    positivity
  let r (n : ℕ) (x : X n) :=
    tvDistPaper (particleLaw x.1.1 (f x.2.1.1) (x.2.1.2-x.2.1.1))
      (productLaw f x.2.1.2 n) / c n (x.2.1.2-x.2.1.1)
  have hb (n) : BddAbove (range (r n)) := by
    refine ⟨1 / c n 0,?_⟩
    rintro _ ⟨⟨⟨S,hS⟩,⟨⟨s,t⟩,hs,hst,ht⟩⟩,rfl⟩
    change tvDistPaper (particleLaw S (f s) (t-s)) (productLaw f t n) / c n (t-s) ≤ _
    by_cases hn : n = 0
    · simp [c,hn,Real.zero_rpow hε.ne']
    have hst' : 0 ≤ t-s := sub_nonneg.mpr hst
    let _ := varSup_overlap_prob hf ⟨hs.trans hst,ht⟩ n
    let _ := isProbabilityMeasure_particleLaw
      (show IsProbabilityMeasure (initialProductLaw (f s) n) from
        varSup_overlap_prob hf ⟨hs,hst.trans ht⟩ n) S (t-s)
    apply div_le_div₀ zero_le_one (tvDistPaper_le_one _ _)
      (hc n (Nat.pos_of_ne_zero hn) le_rfl)
    unfold c varSupOverlapRate
    gcongr
  obtain ⟨C,hC,hR⟩ := varSup_overlap_uniform r hb (by
    intro x
    obtain ⟨K,hK,hx⟩ := h (fun n => (x n).1.1) (fun n => (x n).1.2)
    refine ⟨K,hK,?_⟩
    filter_upwards [hx,eventually_gt_atTop 0] with n hn hn0
    obtain ⟨hs,hst,ht⟩ := (x n).2.2
    exact (div_le_iff₀ (hc n hn0 (sub_nonneg.mpr hst))).mpr
      (by rw [show K * c n _ = _ from (mul_assoc K ((n : ℝ)^ε) _).symm]; exact hn _ _ hs hst ht))
  refine ⟨C,hC,?_⟩
  intro n hn S hS s t hs hst ht
  rw [mul_assoc]
  exact (div_le_iff₀ (hc n hn (sub_nonneg.mpr hst))).mp
    (hR n ⟨⟨S,hS⟩,⟨(s,t),hs,hst,ht⟩⟩)

end RieszChaos.ProofsB
