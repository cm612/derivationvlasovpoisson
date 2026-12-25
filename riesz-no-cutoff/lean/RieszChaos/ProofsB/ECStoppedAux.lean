module

public import RieszChaos.ProofsB.ExactCoulombIdentityDiagonal
public import RieszChaos.ProofsB.SoftMeasureBochner
public import RieszChaos.ProofsB.SoftFlowTransport
public import RieszChaos.Loss.PathLossGaussianSupport

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- If `Λ` is continuous on `[0,T]`, starts below `level`, and `s ≤ τ` where
`τ` is the first passage time of `level` (or the horizon `T`), then
`Λ s ≤ level`. -/
lemma softFirstPassage_ge_imp_le {Λ : ℝ → ℝ} {level T s : ℝ}
    (hcont : ContinuousOn Λ (Set.Icc (0 : ℝ) T)) (h0 : Λ 0 ≤ level)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hτ : s ≤ softFirstPassage Λ level T) : Λ s ≤ level := by
  classical
  unfold softFirstPassage at hτ
  set P : Set ℝ := Set.Icc (0 : ℝ) T ∩ Λ ⁻¹' Set.Ici level with hPdef
  by_cases hne : P.Nonempty
  · rw [dite_eq_left hne] at hτ
    by_contra hgt
    push Not at hgt
    have hsT : s ∈ Set.Icc (0 : ℝ) T := hs
    have hsc : ContinuousWithinAt Λ (Set.Icc (0 : ℝ) T) s := hcont s hsT
    set ε : ℝ := (Λ s - level) / 2 with hεdef
    have hε : 0 < ε := by rw [hεdef]; linarith
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.mp hsc ε hε
    have hs_pos : 0 < s := by
      by_contra hle
      have hs0 : s = 0 := le_antisymm (not_lt.mp hle) hs.1
      rw [hs0] at hgt
      linarith
    set δ' : ℝ := min (δ / 2) (s / 2) with hδ'def
    have hδ'pos : 0 < δ' := lt_min (half_pos hδpos) (half_pos hs_pos)
    have hδ'δ : δ' < δ := (min_le_left _ _).trans_lt (half_lt_self hδpos)
    have hδ's : δ' ≤ s / 2 := min_le_right _ _
    set r : ℝ := s - δ' with hrdef
    have hrpos : 0 ≤ r := by rw [hrdef]; linarith
    have hrT : r ≤ T := by rw [hrdef]; linarith [hs.2, hδ'pos]
    have hrlt : r < s := by rw [hrdef]; linarith
    have hdist : dist r s < δ := by
      rw [Real.dist_eq, hrdef]
      have : |s - δ' - s| = δ' := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ'pos]
      rw [this]
      exact hδ'δ
    have hΛr : dist (Λ r) (Λ s) < ε := hδ ⟨hrpos, hrT⟩ hdist
    rw [Real.dist_eq] at hΛr
    have hlevelr : level < Λ r := by
      have := abs_lt.mp hΛr
      rw [hεdef] at this
      linarith
    have hrP : r ∈ P := ⟨⟨hrpos, hrT⟩, le_of_lt hlevelr⟩
    have hbdd : BddBelow P := ⟨0, fun x hx => hx.1.1⟩
    have hle : sInf P ≤ r := csInf_le hbdd hrP
    linarith
  · rw [dite_eq_right hne] at hτ
    have hsT : s ∈ Set.Icc (0 : ℝ) T := hs
    have hnot : ¬ level ≤ Λ s := by
      intro hle
      exact hne ⟨s, ⟨hsT, hle⟩⟩
    exact le_of_lt (not_le.mp hnot)

/-- The collision set is null under the initial product law of a soft
Coulomb profile. -/
lemma soft_initialProductLaw_collisionSet_eq_zero {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (N : ℕ) :
    initialProductLaw (f 0) N (collisionSet N) = 0 := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hf0m : Measurable (f 0) :=
    (hf.regularity.slice_contDiff 0 h0).continuous.measurable
  have hf0nn : ∀ z : Phase, 0 ≤ f 0 z := fun z =>
    (SoftProfileCoulomb.positive_at hf h0 z).le
  rw [initialProductLaw_eq_withDensity_productDensity hf0m hf0nn]
  exact withDensity_absolutelyContinuous (volume : Measure (Config N)) _
    (volume_collisionSet_eq_zero N)

/-- The collision set is null under every time-`s` product law of a soft
Coulomb profile. -/
lemma soft_productLaw_collisionSet_eq_zero {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0) (N : ℕ) :
    productLaw f s N (collisionSet N) = 0 := by
  have hfsm : Measurable (f s) :=
    (hf.regularity.slice_contDiff s hs).continuous.measurable
  rw [productLaw_eq_withDensity hfsm]
  exact withDensity_absolutelyContinuous (volume : Measure (Config N)) _
    (volume_collisionSet_eq_zero N)

/-- The particle law of an exact-Coulomb flow has density
`densityRatio S f (f 0) s` with respect to the time-`s` product law
`productLaw f s N`. -/
lemma soft_particleLaw_eq_withDensity_densityRatio
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    (N : ℕ) :
    particleLaw (D.S N) (f 0) s =
      (productLaw f s N).withDensity
        (fun Z : Config N => ENNReal.ofReal
          (densityRatio (D.S N) f (f 0) s Z)) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hS : IsRieszParticleFlow 2 (D.S N) := D.flow N
  let JOINT : Config N → ℝ := jointDensity (D.S N) (f 0) s
  let QD : Config N → ℝ := productDensity (f s)
  let ratioR : Config N → ℝ := fun Z => JOINT Z / QD Z
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hfin : Measurable (f 0) :=
    (hf.regularity.slice_contDiff 0 h0).continuous.measurable
  have hnn0 : ∀ z : Phase, 0 ≤ f 0 z := fun z =>
    (SoftProfileCoulomb.positive_at hf h0 z).le
  have hqmeas : Measurable (f s) :=
    (hf.regularity.slice_contDiff s hs).continuous.measurable
  have hqnn : ∀ z : Phase, 0 ≤ f s z := fun z =>
    (SoftProfileCoulomb.positive_at hf hs z).le
  have hqpos : ∀ z : Phase, 0 < f s z := fun z =>
    SoftProfileCoulomb.positive_at hf hs z
  have hJoint_meas : Measurable JOINT :=
    measurable_jointDensity (D.S N) hfin s (hS.measurable (-s))
  have hQD_meas : Measurable QD := by
    dsimp [QD, productDensity]
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hqmeas.comp (measurable_pi_apply i)
  have hQD_nn : ∀ Z : Config N, 0 ≤ QD Z := by
    intro Z
    dsimp [QD, productDensity]
    exact Finset.prod_nonneg fun i _ => hqnn (Z i)
  have hQD_pos : ∀ Z : Config N, 0 < QD Z := by
    intro Z
    dsimp [QD, productDensity]
    exact Finset.prod_pos fun i _ => hqpos (Z i)
  have hratio_meas : Measurable (fun Z : Config N => ENNReal.ofReal (ratioR Z)) :=
    ENNReal.measurable_ofReal.comp (hJoint_meas.div hQD_meas)
  have hFQ : particleLaw (D.S N) (f 0) s =
      (productLaw f s N).withDensity
        (fun Z : Config N => ENNReal.ofReal (ratioR Z)) := by
    rw [particleLaw_eq_withDensity_jointDensity_of_flow hS hfin hnn0 s]
    rw [productLaw_eq_withDensity_productDensity hqmeas hqnn]
    rw [← withDensity_mul (volume : Measure (Config N))
      (f := fun Z => ENNReal.ofReal (QD Z))
      (g := fun Z => ENNReal.ofReal (ratioR Z))
      (ENNReal.measurable_ofReal.comp hQD_meas) hratio_meas]
    congr 1
    funext Z
    change ENNReal.ofReal (JOINT Z) =
      ENNReal.ofReal (QD Z) * ENNReal.ofReal (ratioR Z)
    rw [← ENNReal.ofReal_mul (hQD_nn Z)]
    congr 1
    dsimp [ratioR]
    exact (mul_div_cancel₀ (JOINT Z) (hQD_pos Z).ne').symm
  rw [hFQ]
  rfl

/-- Along the exact flow, the density ratio is the exponential of the exact
path log-likelihood. -/
lemma soft_densityRatio_along_eq_exp_lambda
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {s : ℝ}
    (hs : s ∈ softTimeInterval T0) {Z0 : Config N} (hZ : IsCollisionFree Z0) :
    densityRatio (D.S N) f (f 0) s (D.S N s Z0) =
      Real.exp (exactCoulombLambda (D.S N) f s Z0) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hpos0 : ∀ i : Fin N, 0 < f 0 (Z0 i) := fun i =>
    SoftProfileCoulomb.positive_at hf h0 (Z0 i)
  have hposs : ∀ i : Fin N, 0 < f s ((D.S N s Z0) i) := fun i =>
    SoftProfileCoulomb.positive_at hf hs ((D.S N s Z0) i)
  have hinv : D.S N (-s) (D.S N s Z0) = Z0 :=
    (D.flow N).flow_neg_apply s hZ
  have hlog := logDensityRatio_along_trajectory_eq_pathLogRatio (D.S N) f (f 0) s Z0
    hinv hpos0 hposs
  have hRpos : 0 < densityRatio (D.S N) f (f 0) s (D.S N s Z0) := by
    unfold densityRatio jointDensity productDensity
    have hnum : 0 < ∏ i : Fin N, f 0 ((D.S N (-s) (D.S N s Z0)) i) :=
      Finset.prod_pos fun i _ => SoftProfileCoulomb.positive_at hf h0 _
    have hden : 0 < ∏ i : Fin N, f s ((D.S N s Z0) i) :=
      Finset.prod_pos fun i _ => hposs i
    exact div_pos hnum hden
  have hexp : Real.exp (logDensityRatio (D.S N) f (f 0) s (D.S N s Z0)) =
      densityRatio (D.S N) f (f 0) s (D.S N s Z0) := by
    unfold logDensityRatio
    exact Real.exp_log hRpos
  rw [← hexp, hlog]
  rfl

end RieszChaos.ProofsB
