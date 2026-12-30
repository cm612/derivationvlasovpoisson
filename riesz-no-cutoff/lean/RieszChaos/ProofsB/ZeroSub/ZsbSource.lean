module

public import RieszChaos.ProofsB.ZeroSub.ZsbDefs
public import RieszChaos.ProofsB.Zero.ZovSelf

/-! # First moment of the additional source in the likelihood derivative -/
@[expose] public section

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {E : ℝ → Pos → Pos}

/-- Uniform moments cost one small power per score. -/
theorem zsb_score_moment (H : ZsbFamily α T f F E) (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
      Integrable (fun z => ‖velocityScore (F N) t z‖ ^ p) (oneParticleMeasure (F N t)) ∧
      (∫ z, ‖velocityScore (F N) t z‖ ^ p ∂oneParticleMeasure (F N t)) ≤ C := by
  let l := 1 / (8 * (1 + p))
  have hl : 0 < l := by unfold l; positivity
  have hlu : l < 1 / 4 := by
    unfold l
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlp : l * p ≤ 1 / 2 := by
    unfold l
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨A,hA0,hA⟩ := H.decay 28
  obtain ⟨K,hK0,hK⟩ := H.score l hl hlu
  refine ⟨K ^ p * (max A 1 * Zmo.zmoI14),
    mul_nonneg (Real.rpow_nonneg hK0 _) (mul_nonneg (le_max_of_le_right zero_le_one)
      Zmo.zmoI14_nonneg), fun N hN t ht => ?_⟩
  have hm := H.meas N t ht
  have hpos := (H.trans N hN).positive t ht
  have hnn := (H.prob N t ht).1
  have h := Zmo.zmo_score_moment hm hpos hA0 (hA N hN t ht)
    (H.score_meas N hN t ht) hK0 hl.le hp hlp (hK N hN t ht).1
  refine ⟨zov_withDensity_integrable hm hnn h.1, ?_⟩
  rw [zov_withDensity_integral hm hnn]
  exact h.2

noncomputable def zsbExtra (α : ℝ) (E : ℝ → Pos → Pos) (g : ℝ → Phase → ℝ)
    (t : ℝ) {N : ℕ} (Z : Config N) : ℝ :=
  ∑ i : Fin N, inner ℝ (velocityScore g t (Z i))
    (E t (position (Z i)) - rieszField α g t (position (Z i)))

/-- The field discrepancy contributes at most C/N in product first norm.
No uniform pointwise bound on the score is used. -/
theorem zsb_extra_L1 (H : ZsbFamily α T f F E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
      Integrable (zsbExtra α E (F N) t) (productLaw (F N) t N) ∧
      (∫ Z : Config N, |zsbExtra α E (F N) t Z| ∂productLaw (F N) t N) ≤ C / N := by
  obtain ⟨B,hB,hscore⟩ := zsb_score_moment H 1 zero_le_one
  obtain ⟨K,hK,hfield⟩ := H.field
  refine ⟨K*B, mul_nonneg hK hB, fun N hN t ht => ?_⟩
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let μ := oneParticleMeasure (F N t)
  haveI : IsProbabilityMeasure μ := zer_oneParticle_isProb _ (H.prob N t ht)
  let g := fun z => ‖velocityScore (F N) t z‖
  have hg : Integrable g μ ∧ (∫ z, g z ∂μ) ≤ B := by
    simpa only [Real.rpow_one] using hscore N hN t ht
  let k : ℝ := K * (N : ℝ)^(-2 : ℝ)
  have hk : 0 ≤ k := by unfold k; positivity
  let b := fun z => inner ℝ (velocityScore (F N) t z)
    (E t (position z) - rieszField α (F N) t (position z))
  have hb : Measurable b := (H.score_meas N hN t ht).inner
    (((H.E_meas t ht).comp measurable_fst).sub ((H.field_meas N hN t ht).comp measurable_fst))
  have hle (z : Phase) : |b z| ≤ k * g z := by
    rw [mul_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hfield N hN t ht _).2 (norm_nonneg _))
  let P := productMeasure μ N
  let G := fun Z : Config N => ∑ i, k * g (Z i)
  have hGI : Integrable G P :=
    integrable_finsetSum _ fun i _ => (zov_marginal_integrable i hg.1).const_mul k
  have hpt (Z : Config N) : |zsbExtra α E (F N) t Z| ≤ G Z :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hle (Z i))
  have hi : Integrable (zsbExtra α E (F N) t) P := by
    refine hGI.mono' (Finset.measurable_sum _ (fun i _ =>
      hb.comp (measurable_pi_apply i))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun Z => by rw [Real.norm_eq_abs]; exact hpt Z
  refine ⟨hi, (integral_mono hi.abs hGI hpt).trans ?_⟩
  change (∫ Z : Config N, ∑ i, k * g (Z i) ∂productMeasure μ N) ≤ _
  rw [integral_finsetSum _ fun i _ => (zov_marginal_integrable i hg.1).const_mul k]
  simp only [integral_const_mul, zov_marginal_integral _ hg.1.aestronglyMeasurable,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg.2 hk) hpos.le).trans
  unfold k
  rw [Real.rpow_neg hpos.le, Real.rpow_two]
  exact le_of_eq (by field_simp)

#print axioms zsb_score_moment
#print axioms zsb_extra_L1

end RieszChaos.ProofsB
