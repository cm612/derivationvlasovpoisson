module

public import RieszChaos.ProofsB.MaxwellLayer.MxzFseq
public import RieszChaos.ProofsB.MaxwellLayer.MxeB
public import RieszChaos.Infra.TV
public import RieszChaos.Setting.Measures
public import RieszChaos.Infra.Asymptotics

/-! # The target `eq:maxwell` from the estimate for sequences (TeX 2162–2166)

For each particle number the normalised distances over all flows and times have a supremum; a
nearly worst pair for each `N` forms a sequence to which `MxzSeq` applies. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The weight `N^ε (N^(-ω) + √t + t³ N^ω)` of `eq:maxwell`. -/
noncomputable def mxzWeight (ε : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (N : ℝ) ^ ε * ((N : ℝ) ^ (-coulombOmega) + Real.sqrt t + t ^ 3 * (N : ℝ) ^ coulombOmega)

/-- The normalised distances at `N` over all flows and times in `[0,T]`. -/
noncomputable def mxzRatSet (T : ℝ) (f : ℝ → Phase → ℝ) (ε : ℝ) (N : ℕ) : Set ℝ :=
  {x | ∃ S : ℝ → Config N → Config N, IsRieszParticleFlow 2 S ∧ ∃ t ∈ Icc (0 : ℝ) T,
    x = tvDistPaper (particleLaw S (f 0) t) (productLaw f t N) / mxzWeight ε N t}

/-- Two probability measures on a subsingleton space are equal. -/
theorem mxz_eq_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  refine Measure.ext fun s _ => ?_
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · have hs : s = univ := Set.eq_univ_of_forall fun y => by
      rw [Subsingleton.elim y x]; exact hx
    rw [hs, measure_univ, measure_univ]

/-- The total variation distance of the particle law and the product law is at most one, for
times in `[0,T]`. -/
theorem mxz_tv_le_one {T : ℝ} {f : ℝ → Phase → ℝ} (hP : PolyProfile T f) (N : ℕ)
    (S : ℝ → Config N → Config N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    tvDistPaper (particleLaw S (f 0) t) (productLaw f t N) ≤ 1 := by
  obtain ⟨Φ, hΦ⟩ := mxe_frame hP
  have hmem : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2, hP.hT]⟩
  have hone : IsProbabilityMeasure (oneParticleMeasure (f t)) := mxe_prob hP hΦ hmem
  have hprod : IsProbabilityMeasure (productLaw f t N) := isProbabilityMeasure_productLaw hone
  have h0 : IsProbabilityMeasure (oneParticleMeasure (f 0)) := mxe_prob_zero hP
  have hpart : IsProbabilityMeasure (particleLaw S (f 0) t) :=
    isProbabilityMeasure_particleLaw (isProbabilityMeasure_initialProductLaw h0) S t
  exact tvDistPaper_le_one _ _

/-- The weight dominates `N^(-ω)` for `N ≥ 1`. -/
theorem mxz_weight_ge {ε : ℝ} (hε : 0 ≤ ε) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    (N : ℝ) ^ (-coulombOmega) ≤ mxzWeight ε N t := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 := Real.sqrt_nonneg t
  have h2 : 0 ≤ t ^ 3 * (N : ℝ) ^ coulombOmega :=
    mul_nonneg (pow_nonneg ht 3) (Real.rpow_nonneg hN0.le _)
  have hX : (N : ℝ) ^ (-coulombOmega) ≤
      (N : ℝ) ^ (-coulombOmega) + Real.sqrt t + t ^ 3 * (N : ℝ) ^ coulombOmega := by
    linarith
  unfold mxzWeight
  exact le_trans hX (le_mul_of_one_le_left (le_trans (Real.rpow_nonneg hN0.le _) hX)
    (Real.one_le_rpow hN1 hε))

/-- The weight vanishes at `N = 0` for `ε > 0`. -/
theorem mxz_weight_zero {ε : ℝ} (hε : 0 < ε) (t : ℝ) : mxzWeight ε 0 t = 0 := by
  unfold mxzWeight
  simp [Real.zero_rpow hε.ne']

/-- The target `eq:maxwell` follows from the estimate for sequences. -/
theorem mxz_target_of_seq (h0 : StepProfile) (h : MxzSeq) : Target := by
  intro β T ρ₀ f hM hSI ε hε
  have hT : 0 < T := hM.hT
  have hP : PolyProfile T f := h0 hM
  have hω : 0 < coulombOmega := coulombOmega_pos
  -- the supremum over flows and times is bounded for each `N ≥ 1`
  have hbdd : ∀ N : ℕ, 1 ≤ N → BddAbove (mxzRatSet T f ε N) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    refine ⟨(N : ℝ) ^ coulombOmega, ?_⟩
    rintro x ⟨S, hS, t, ht, rfl⟩
    have hQ := mxz_weight_ge hε.le hN ht.1
    have hQpos : 0 < mxzWeight ε N t :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hQ
    rw [div_le_iff₀ hQpos]
    have hD := mxz_tv_le_one hP N S ht
    have hprod : (N : ℝ) ^ coulombOmega * (N : ℝ) ^ (-coulombOmega) = 1 := by
      rw [← Real.rpow_add hN0]; simp
    have hm := mul_le_mul_of_nonneg_left hQ (Real.rpow_nonneg hN0.le coulombOmega)
    linarith
  -- a nearly worst pair for each `N`
  have hpick : ∀ N : ℕ, ∃ p : (ℝ → Config N → Config N) × ℝ,
      IsRieszParticleFlow 2 p.1 ∧ p.2 ∈ Icc (0 : ℝ) T ∧
      (1 ≤ N → sSup (mxzRatSet T f ε N) - 1 <
        tvDistPaper (particleLaw p.1 (f 0) p.2) (productLaw f p.2 N) / mxzWeight ε N p.2) := by
    intro N
    obtain ⟨S0, hS0⟩ := exists_rieszParticleFlow 2 ⟨by norm_num, by norm_num⟩ N
    by_cases hN : 1 ≤ N
    · have hne : (mxzRatSet T f ε N).Nonempty := by
        refine ⟨tvDistPaper (particleLaw S0 (f 0) 0) (productLaw f 0 N) / mxzWeight ε N 0, ?_⟩
        simp only [mxzRatSet, Set.mem_setOf_eq]
        exact ⟨S0, hS0, 0, ⟨le_rfl, hT.le⟩, rfl⟩
      obtain ⟨x, ⟨S, hS, t, ht, rfl⟩, hx⟩ :=
        exists_lt_of_lt_csSup hne (show sSup (mxzRatSet T f ε N) - 1 <
          sSup (mxzRatSet T f ε N) by linarith)
      exact ⟨(S, t), hS, ht, fun _ => hx⟩
    · exact ⟨(S0, 0), hS0, ⟨le_rfl, hT.le⟩, fun h' => absurd h' hN⟩
  choose p hp using hpick
  obtain ⟨C0, hC0, hev⟩ := h hM hSI ε hε (fun N => (p N).1) (fun N => (hp N).1)
    (fun N => (p N).2) (fun N => (hp N).2.1)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  set N1 : ℕ := max N0 1 with hN1def
  have hN1ge : 1 ≤ N1 := le_max_right _ _
  have hN1N0 : N0 ≤ N1 := le_max_left _ _
  set K : ℝ := max (C0 + 1) ((N1 : ℝ) ^ coulombOmega) with hKdef
  have hK0 : 0 ≤ C0 + 1 := by linarith
  have hKC : C0 + 1 ≤ K := le_max_left _ _
  have hKN : (N1 : ℝ) ^ coulombOmega ≤ K := le_max_right _ _
  have hK0' : 0 ≤ K := le_trans hK0 hKC
  -- for `N ≥ N1` every pair has normalised distance at most `C0 + 1`
  have hlarge : ∀ N : ℕ, N1 ≤ N → ∀ S : ℝ → Config N → Config N, IsRieszParticleFlow 2 S →
      ∀ t ∈ Icc (0 : ℝ) T,
        tvDistPaper (particleLaw S (f 0) t) (productLaw f t N) ≤ (C0 + 1) * mxzWeight ε N t := by
    intro N hNN S hS t ht
    have hN1 : 1 ≤ N := le_trans hN1ge hNN
    have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hN0r : (0 : ℝ) < N := by linarith
    have hQp : 0 < mxzWeight ε N (p N).2 :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hN0r _) (mxz_weight_ge hε.le hN1 (hp N).2.1.1)
    -- the chosen pair has ratio at most `C0`
    have hchosen : tvDistPaper (particleLaw (p N).1 (f 0) (p N).2) (productLaw f (p N).2 N) ≤
        C0 * (N : ℝ) ^ ε * ((N : ℝ) ^ (-coulombOmega) + Real.sqrt (p N).2 +
          (p N).2 ^ 3 * (N : ℝ) ^ coulombOmega) := hN0 N (le_trans hN1N0 hNN)
    have hratio : tvDistPaper (particleLaw (p N).1 (f 0) (p N).2) (productLaw f (p N).2 N) /
        mxzWeight ε N (p N).2 ≤ C0 := by
      rw [div_le_iff₀ hQp]
      have e : (C0 * (N : ℝ) ^ ε * ((N : ℝ) ^ (-coulombOmega) + Real.sqrt (p N).2 +
          (p N).2 ^ 3 * (N : ℝ) ^ coulombOmega)) = C0 * mxzWeight ε N (p N).2 := by
        unfold mxzWeight; ring
      linarith [hchosen, e]
    have hlt : sSup (mxzRatSet T f ε N) < C0 + 1 := by
      have := (hp N).2.2 hN1
      linarith
    have hle : tvDistPaper (particleLaw S (f 0) t) (productLaw f t N) / mxzWeight ε N t ≤
        sSup (mxzRatSet T f ε N) :=
      le_csSup (hbdd N hN1) ⟨S, hS, t, ht, rfl⟩
    have hQt : 0 < mxzWeight ε N t :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hN0r _) (mxz_weight_ge hε.le hN1 ht.1)
    rw [div_le_iff₀ hQt] at hle
    nlinarith [hle, hlt, hQt]
  -- the constant `K` for the finitely many `1 ≤ N < N1`, and `N = 0`
  refine ⟨K, hK0', fun N S hS t ht => ?_⟩
  have key : tvDistPaper (particleLaw S (f 0) t) (productLaw f t N) ≤ K * mxzWeight ε N t := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · -- `N = 0`: the configuration space is a point and the distance vanishes
      subst hN
      have hsub : tvDistPaper (particleLaw S (f 0) t) (productLaw f t 0) = 0 := by
        have h0' : IsProbabilityMeasure (oneParticleMeasure (f 0)) := mxe_prob_zero hP
        have hpart : IsProbabilityMeasure (particleLaw S (f 0) t) :=
          isProbabilityMeasure_particleLaw (isProbabilityMeasure_initialProductLaw h0') S t
        obtain ⟨Φ, hΦ⟩ := mxe_frame hP
        have hmem : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2, hP.hT]⟩
        have hone : IsProbabilityMeasure (oneParticleMeasure (f t)) := mxe_prob hP hΦ hmem
        have hprod : IsProbabilityMeasure (productLaw f t 0) :=
          isProbabilityMeasure_productLaw hone
        rw [mxz_eq_of_subsingleton (particleLaw S (f 0) t) (productLaw f t 0), tvDistPaper_self]
      rw [hsub]; simp [mxz_weight_zero hε t]
    · by_cases hlt : N < N1
      · -- finitely many `N`: the distance is at most one
        have hN1 : 1 ≤ N := hN
        have hNr : (N : ℝ) ≤ N1 := by exact_mod_cast hlt.le
        have hN0r : (0 : ℝ) < N := by exact_mod_cast hN
        have hD := mxz_tv_le_one hP N S ht
        have hQ := mxz_weight_ge hε.le hN1 ht.1
        have hpow : (N : ℝ) ^ coulombOmega ≤ (N1 : ℝ) ^ coulombOmega :=
          Real.rpow_le_rpow hN0r.le hNr hω.le
        have hprod : (N : ℝ) ^ coulombOmega * (N : ℝ) ^ (-coulombOmega) = 1 := by
          rw [← Real.rpow_add hN0r]; simp
        have hm2 : (N1 : ℝ) ^ coulombOmega * (N : ℝ) ^ (-coulombOmega) ≤
            K * mxzWeight ε N t := by
          have h3 : (N1 : ℝ) ^ coulombOmega * (N : ℝ) ^ (-coulombOmega) ≤
              K * (N : ℝ) ^ (-coulombOmega) :=
            mul_le_mul_of_nonneg_right hKN (Real.rpow_nonneg hN0r.le _)
          have h4 : K * (N : ℝ) ^ (-coulombOmega) ≤ K * mxzWeight ε N t :=
            mul_le_mul_of_nonneg_left hQ hK0'
          linarith
        have hone : (1 : ℝ) ≤ (N1 : ℝ) ^ coulombOmega * (N : ℝ) ^ (-coulombOmega) := by
          have := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hN0r.le (-coulombOmega))
          linarith
        linarith
      · -- large `N`: the estimate of the chosen sequence
        have hNN : N1 ≤ N := by omega
        have hQ0 : 0 ≤ mxzWeight ε N t :=
          le_trans (Real.rpow_nonneg (Nat.cast_nonneg N) _) (mxz_weight_ge hε.le hN ht.1)
        exact (hlarge N hNN S hS t ht).trans (mul_le_mul_of_nonneg_right hKC hQ0)
  calc tvDistPaper (particleLaw S (f 0) t) (productLaw f t N) ≤ K * mxzWeight ε N t := key
    _ = K * (N : ℝ) ^ ε * ((N : ℝ) ^ (-coulombOmega) + Real.sqrt t +
          t ^ 3 * (N : ℝ) ^ coulombOmega) := by
      unfold mxzWeight; ring

end RieszChaos.ProofsB.Mxw
