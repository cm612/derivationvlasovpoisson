module

public import RieszChaos.ProofsB.Zero.ZovBound
public import RieszChaos.ProofsB.VarSup.OverlapUniform
public import RieszChaos.ProofsB.VarSup.OverlapRate
public import RieszChaos.Main.TheoremOverlap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- With zero particles the configuration space is a point, so both laws coincide. -/
theorem zov_tv_config_zero {S : ℝ → Config 0 → Config 0} (hS : IsRieszParticleFlow 2 S)
    (fin : Phase → ℝ) (G : ℝ → Phase → ℝ) (τ t : ℝ) :
    tvDistPaper (particleLaw S fin τ) (productLaw G t 0) = 0 := by
  have h1 : particleLaw S fin τ = productLaw G t 0 := by
    unfold particleLaw pushforwardLaw initialProductLaw productLaw productMeasure
    rw [Measure.pi_of_empty, Measure.pi_of_empty, Measure.map_dirac' (hS.measurable τ)]
    congr 1
    exact Subsingleton.elim _ _
  rw [h1, tvDistPaper_self]

/-- From an eventual bound for each family of flows obtain a common constant for every
positive particle number, flow, and time window (copy of `varSup_overlap_choices`, with the
density `F n` depending on the particle number). -/
theorem zov_overlap_choices {T : ℝ} {F : ℕ → ℝ → Phase → ℝ} (hT : 0 < T)
    (hpr : ∀ n : ℕ, 0 < n → ∀ s ∈ Icc (0 : ℝ) T, IsProbabilityMeasure (productLaw (F n) s n))
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ S : (n : ℕ) → ℝ → Config n → Config n,
      (∀ n, IsRieszParticleFlow 2 (S n)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        tvDistPaper (particleLaw (S n) (F n s) (t - s)) (productLaw (F n) t n) ≤
          C * (n : ℝ) ^ ε * varSupOverlapRate n (t - s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ S : ℝ → Config n → Config n,
      IsRieszParticleFlow 2 S → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        tvDistPaper (particleLaw S (F n s) (t - s)) (productLaw (F n) t n) ≤
          C * (n : ℝ) ^ ε * varSupOverlapRate n (t - s) := by
  let X (n : ℕ) := {S : ℝ → Config n → Config n // IsRieszParticleFlow 2 S} ×
    {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ T}
  let : ∀ n, Nonempty (X n) := by
    intro n
    obtain ⟨S, hS⟩ := exists_rieszParticleFlow 2 ⟨by norm_num, by norm_num⟩ n
    exact ⟨⟨⟨S, hS⟩, ⟨(0, 0), le_rfl, le_rfl, hT.le⟩⟩⟩
  let c (n : ℕ) (τ : ℝ) := (n : ℝ) ^ ε * varSupOverlapRate n τ
  have hc (n : ℕ) (hn : 0 < n) {τ : ℝ} (hτ : 0 ≤ τ) : 0 < c n τ := by
    unfold c varSupOverlapRate
    positivity
  let r (n : ℕ) (x : X n) :=
    tvDistPaper (particleLaw x.1.1 (F n x.2.1.1) (x.2.1.2 - x.2.1.1))
      (productLaw (F n) x.2.1.2 n) / c n (x.2.1.2 - x.2.1.1)
  have hb (n : ℕ) : BddAbove (range (r n)) := by
    refine ⟨1 / c n 0, ?_⟩
    rintro _ ⟨⟨⟨S, hS⟩, ⟨⟨s, t⟩, hs, hst, ht⟩⟩, rfl⟩
    change tvDistPaper (particleLaw S (F n s) (t - s)) (productLaw (F n) t n) / c n (t - s) ≤ _
    by_cases hn : n = 0
    · simp [c, hn, Real.zero_rpow hε.ne']
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hst' : 0 ≤ t - s := sub_nonneg.mpr hst
    let _ := hpr n hn' t ⟨hs.trans hst, ht⟩
    let _ := isProbabilityMeasure_particleLaw
      (show IsProbabilityMeasure (initialProductLaw (F n s) n) from
        hpr n hn' s ⟨hs, hst.trans ht⟩) S (t - s)
    apply div_le_div₀ zero_le_one (tvDistPaper_le_one _ _) (hc n hn' le_rfl)
    unfold c varSupOverlapRate
    gcongr
  obtain ⟨C, hC, hR⟩ := varSup_overlap_uniform r hb (by
    intro x
    obtain ⟨K, hK, hx⟩ := h (fun n => (x n).1.1) (fun n => (x n).1.2)
    refine ⟨K, hK, ?_⟩
    filter_upwards [hx, eventually_gt_atTop 0] with n hn hn0
    obtain ⟨hs, hst, ht⟩ := (x n).2.2
    exact (div_le_iff₀ (hc n hn0 (sub_nonneg.mpr hst))).mpr
      (by rw [show K * c n _ = _ from (mul_assoc K ((n : ℝ) ^ ε) _).symm]; exact hn _ _ hs hst ht))
  refine ⟨C, hC, ?_⟩
  intro n hn S hS s t hs hst ht
  rw [mul_assoc]
  exact (div_le_iff₀ (hc n hn (sub_nonneg.mpr hst))).mp
    (hR n ⟨⟨S, hS⟩, ⟨(s, t), hs, hst, ht⟩⟩)

end RieszChaos.ProofsB
