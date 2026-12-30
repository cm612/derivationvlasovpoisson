module

public import RieszChaos.ProofsB.Zero.ZovZeroB
public import RieszChaos.ProofsB.Zero.ZovOverlap
public import RieszChaos.ProofsB.Zero.ZerRed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

/-- The micro hypothesis of `zov_overlap` for a family `F` (the binder `hmicro` of
`zov_overlap`, as a named proposition). -/
def ZovMicro (T : ℝ) (F : ℕ → ℝ → Phase → ℝ) : Prop :=
∀ S : (N : ℕ) → ℝ → Config N → Config N,
      (∀ N, IsRieszParticleFlow 2 (S N)) →
      ∃ P : (N : ℕ) → ℝ → Config N → ℝ,
        (∀ N, Measurable (Function.uncurry (P N))) ∧
        (∀ N, VarSupTransport T (S N) (P N)) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ N r, r ∈ Icc (0 : ℝ) T → ∀ z, |P N r z| ≤ C) ∧
        (∀ N r, r ∈ Icc (0 : ℝ) T →
          Integrable (P N r) (productLaw (F N) r N) ∧
          Integrable (varSupResidualAt T (F N) (S N) (P N) r) (productLaw (F N) r N)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
          sSup (range fun r : Icc (0 : ℝ) T =>
            ENNReal.ofReal ((N : ℝ) ^ coulombOmega * (∫ z, |P N r z| ∂productLaw (F N) r N) +
              (N : ℝ) ^ (-coulombOmega) *
                (∫ z, |varSupResidualAt T (F N) (S N) (P N) r z| ∂productLaw (F N) r N)))
            ≤ ENNReal.ofReal (K * (N : ℝ) ^ ε)

/-- Initial product laws of probability densities are probability measures. -/
theorem zz_init_prob {g : Phase → ℝ} (hg : ZerProbDens g) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw g N) :=
  isProbabilityMeasure_productLaw (f := fun _ => g) (t := 0) (N := N)
    (zer_oneParticle_isProb g hg)

/-- The arithmetic of the mixing parameter: `2 N η_N ≤ 2 / N`. -/
theorem zov_eta_mass (N : ℕ) : (N : ℝ) * zovEta N + (N : ℝ) * zovEta N ≤ 2 / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    simp
  · have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hNp : (0 : ℝ) < N := by linarith
    have hpow : (N : ℝ) ^ (-2 : ℝ) = ((N : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNp.le, Real.rpow_natCast]
    have hle : zovEta N ≤ ((N : ℝ) ^ 2)⁻¹ := by
      rw [← hpow]
      exact zovEta_le_pow N
    have h2 : (N : ℝ) * zovEta N ≤ (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hle hNp.le
    have h3 : (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ = 1 / (N : ℝ) := by
      field_simp
    have h4 : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
    linarith

/-- The comparison of the regularised and the true particle laws:
`TV(particleLaw S f_s, productLaw f_t) ≤ TV(particleLaw S g_s, productLaw g_t) + 2/N`. -/
theorem zov_hcpl {T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile 2 T f) {g0 : Phase → ℝ}
    (hE : ZlgEnvelope f g0) (N : ℕ) (S : ℝ → Config N → Config N)
    (hS : IsRieszParticleFlow 2 S) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t N) ≤
      tvDistPaper (particleLaw S (zlgF zov_riesz_two hf g0 (zovEta N) s) (t - s))
          (productLaw (zlgF zov_riesz_two hf g0 (zovEta N)) t N) + 2 / (N : ℝ) := by
  have hsI : s ∈ profileTimeInterval T := ⟨hs, by linarith⟩
  have htI : t ∈ profileTimeInterval T := ⟨by linarith, by linarith⟩
  have hη0 : 0 ≤ zovEta N := zovEta_nonneg N
  have hη1 : zovEta N ≤ 1 := by linarith [zovEta_le_half N]
  have hPfs : ZerProbDens (f s) :=
    ⟨hf.nonnegative s hsI, hf.classical.integrable s hsI, zz_f_mass hf hsI⟩
  have hPft : ZerProbDens (f t) :=
    ⟨hf.nonnegative t htI, hf.classical.integrable t htI, zz_f_mass hf htI⟩
  have hGs : ZerProbDens (zlgG zov_riesz_two hf g0 s) :=
    ⟨fun z => (zlgG_pos zov_riesz_two hf hE s z).le, (zlgG_integral zov_riesz_two hf hE hsI).1,
      (zlgG_integral zov_riesz_two hf hE hsI).2⟩
  have hGt : ZerProbDens (zlgG zov_riesz_two hf g0 t) :=
    ⟨fun z => (zlgG_pos zov_riesz_two hf hE t z).le, (zlgG_integral zov_riesz_two hf hE htI).1,
      (zlgG_integral zov_riesz_two hf hE htI).2⟩
  have hMs : ZerProbDens (zlgF zov_riesz_two hf g0 (zovEta N) s) :=
    zz_zlgF_prob hf hE hη0 hη1 hsI
  have hMt : ZerProbDens (zlgF zov_riesz_two hf g0 (zovEta N) t) :=
    zz_zlgF_prob hf hE hη0 hη1 htI
  haveI := zz_init_prob hPfs N
  haveI := zz_init_prob hMs N
  haveI := zz_init_prob hMt N
  haveI : IsProbabilityMeasure (productLaw (zlgF zov_riesz_two hf g0 (zovEta N)) t N) :=
    zz_init_prob hMt N
  -- (1) initial laws: `TV(init f_s, init g_s) ≤ N η`
  have hinit : tvDistPaper (initialProductLaw (f s) N)
      (initialProductLaw (zlgF zov_riesz_two hf g0 (zovEta N) s) N) ≤ (N : ℝ) * zovEta N := by
    rw [tvDistPaper_comm]
    exact zer_tv_product (f s) (zlgG zov_riesz_two hf g0 s) hPfs hGs hη0 hη1 N
  -- (2) push forward by the particle map: `TV(particleLaw f_s, particleLaw g_s) ≤ N η`
  have hstep1 : tvDistPaper (particleLaw S (f s) (t - s))
      (particleLaw S (zlgF zov_riesz_two hf g0 (zovEta N) s) (t - s)) ≤ (N : ℝ) * zovEta N := by
    have hm := zer_tv_map (initialProductLaw (f s) N)
      (initialProductLaw (zlgF zov_riesz_two hf g0 (zovEta N) s) N) (hS.measurable (t - s))
    unfold particleLaw pushforwardLaw
    exact hm.trans hinit
  -- (3) the mixing step in time `t`: `TV(productLaw g_t, productLaw f_t) ≤ N η`
  have hstep3 : tvDistPaper (productLaw (zlgF zov_riesz_two hf g0 (zovEta N)) t N)
      (productLaw f t N) ≤ (N : ℝ) * zovEta N :=
    zer_tv_product (f t) (zlgG zov_riesz_two hf g0 t) hPft hGt hη0 hη1 N
  -- (4) triangle inequalities through `particleLaw g_s` and `productLaw g_t`
  haveI : IsProbabilityMeasure (particleLaw S (zlgF zov_riesz_two hf g0 (zovEta N) s) (t - s)) := by
    unfold particleLaw pushforwardLaw
    exact Measure.isProbabilityMeasure_map_iff (hS.measurable (t - s)).aemeasurable |>.mpr inferInstance
  have htri1 := tvDistPaper_triangle (particleLaw S (f s) (t - s))
    (particleLaw S (zlgF zov_riesz_two hf g0 (zovEta N) s) (t - s))
    (productLaw f t N)
  have htri2 := tvDistPaper_triangle (particleLaw S (zlgF zov_riesz_two hf g0 (zovEta N) s) (t - s))
    (productLaw (zlgF zov_riesz_two hf g0 (zovEta N)) t N) (productLaw f t N)
  have key := zov_eta_mass N
  have hstep2 : tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t N) ≤
      tvDistPaper (particleLaw S (f s) (t - s))
          (particleLaw S (zlgF zov_riesz_two hf g0 (zovEta N) s) (t - s)) +
        tvDistPaper (particleLaw S (zlgF zov_riesz_two hf g0 (zovEta N) s) (t - s))
          (productLaw f t N) := htri1
  have hstep4 : tvDistPaper (particleLaw S (zlgF zov_riesz_two hf g0 (zovEta N) s) (t - s))
      (productLaw f t N) ≤
      tvDistPaper (particleLaw S (zlgF zov_riesz_two hf g0 (zovEta N) s) (t - s))
          (productLaw (zlgF zov_riesz_two hf g0 (zovEta N)) t N) +
        tvDistPaper (productLaw (zlgF zov_riesz_two hf g0 (zovEta N)) t N) (productLaw f t N) :=
    htri2
  linarith [hstep1, hstep3, hstep2, hstep4, key]

/-- The overlap estimate of the regularised family `F N = zlgF (min (1/2) (N^{-2}))`
with field `rieszField 2 f`, given the micro hypothesis `ZovMicro`. -/
theorem zov_corollary {T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile 2 T f) (g0 : Phase → ℝ)
    (hE : ZlgEnvelope f g0)
    (hmicro : ZovMicro T (fun N => zlgF zov_riesz_two hf g0 (zovEta N))) :
    ZeroOverlapEstimate T f :=
  corollary_zero_overlap_of_regularised hf (fun N => zlgF zov_riesz_two hf g0 (zovEta N))
    (fun N S hS s t hs hst htT => zov_hcpl hf hE N S hS s t hs hst htT)
    (zov_overlap (zov_family hf hE) hmicro)

end RieszChaos.ProofsB
