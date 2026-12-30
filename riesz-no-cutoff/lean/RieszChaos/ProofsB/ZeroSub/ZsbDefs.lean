module

public import RieszChaos.ProofsB.ZeroSub.ZsbMix
public import RieszChaos.ProofsB.Zero.ZerEnv

/-! # Subcritical mixtures with a common transport field -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

structure ZsbFamily (α T : ℝ) (f : ℝ → Phase → ℝ) (F : ℕ → ℝ → Phase → ℝ)
    (E : ℝ → Pos → Pos) : Prop where
  hT : 0 < T
  generates : E = rieszField α f
  trans : ∀ N : ℕ, 1 ≤ N → ZplTransported α T (F N) E
  smooth : ∀ N : ℕ, ∀ t ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (F N t)
  meas : ∀ N : ℕ, ∀ t ∈ profileTimeInterval T, Measurable (F N t)
  prob : ∀ N : ℕ, ∀ t ∈ profileTimeInterval T, ZerProbDens (F N t)
  coupling : ∀ N k : ℕ, ∀ t ∈ profileTimeInterval T,
    tvDistPaper (productLaw (F N) t k) (productLaw f t k) ≤ k * zovEta N
  decay : ∀ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    ∀ z : Phase, (1 + ‖z‖) ^ k * F N t z ≤ A
  deriv : ∀ n : ℕ, 0 < n → ∀ lam : ℝ, 0 < lam → lam < 1/2 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (F N t) z‖ ≤ C * F N t z ^ (1 - lam) ∧
      ‖iteratedFDeriv ℝ n (F N t) z‖ ≤ C * zovEta N ^ (-(2 * lam)) * F N t z
  score : ∀ lam : ℝ, 0 < lam → lam < 1 / 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ t ∈ profileTimeInterval T,
      (∀ z : Phase, ‖velocityScore (F N) t z‖ ≤ C * F N t z ^ (-lam)) ∧
      (∀ z z' : Phase, ‖velocityScore (F N) t z - velocityScore (F N) t z'‖ ≤
        C * ‖z - z'‖ * (F N t z ^ (-(2 * lam)) + F N t z' ^ (-(2 * lam))))
  score_meas : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    Measurable (fun z : Phase => velocityScore (F N) t z)
  field_meas : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    Measurable (fun x : Pos => rieszField α (F N) t x)
  E_meas : ∀ t ∈ profileTimeInterval T, Measurable (fun x : Pos => E t x)
  field : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
    ‖rieszField α (F N) t x‖ ≤ C ∧ ‖E t x - rieszField α (F N) t x‖ ≤ C * (N : ℝ) ^ (-2 : ℝ)
  field_deriv : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    let δ := rieszField α (F N) t - E t
    ContDiff ℝ 1 δ ∧ ∀ x : Pos, ‖fderiv ℝ δ x‖ ≤ C * (N : ℝ)^(-2 : ℝ)

theorem zsb_f_decay {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      (1 + ‖z‖) ^ k * f t z ≤ C := by
  obtain ⟨C, hC0, hC⟩ := h.schwartz.bound 0 k
  refine ⟨2 ^ k * C, by positivity, fun t ht z => ?_⟩
  have h1 := hC t ht z
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (h.nonnegative t ht z)] at h1
  have h2 : (1 + ‖z‖) ^ k ≤ (2 * japaneseBracket z) ^ k :=
    pow_le_pow_left₀ (by positivity) (zz_norm_le_jb z) k
  rw [mul_pow] at h2
  have hf0 := h.nonnegative t ht z
  calc (1 + ‖z‖) ^ k * f t z ≤ ((2:ℝ) ^ k * japaneseBracket z ^ k) * f t z :=
        mul_le_mul_of_nonneg_right h2 hf0
    _ = 2 ^ k * (japaneseBracket z ^ k * f t z) := by ring
    _ ≤ 2 ^ k * C := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem zsb_f_mass {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) : ∫ z : Phase, f t z = 1 := by
  obtain ⟨Φ, hframe⟩ := RieszChaos.FlatM4.exists_vlasovFrame_proof hf hα
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := hf.isProbabilityMeasure_vlasovMeasure_zero
  haveI : IsProbabilityMeasure (vlasovMeasure f t) :=
    hframe.isProbabilityMeasure_vlasovMeasure hf.isProbabilityMeasure_vlasovMeasure_zero ht
  have hint : Integrable (f t) (volume : Measure Phase) := hf.classical.integrable t ht
  have hnn : 0 ≤ᵐ[volume] f t := by
    filter_upwards with z
    exact hf.nonnegative t ht z
  have h1 : vlasovMeasure f t Set.univ = 1 := measure_univ
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn] at h1
  exact ENNReal.ofReal_eq_one.mp h1


theorem zsb_family {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hf : FlatProfile α T f) {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) :
    ZsbFamily α T f (fun N => zlgF hα hf g0 (zovEta N)) (rieszField α f) := by
  have pf : ∀ t ∈ profileTimeInterval T, ZerProbDens (f t) :=
    fun t ht => ⟨hf.nonnegative t ht, hf.classical.integrable t ht, zsb_f_mass hα hf ht⟩
  have pg : ∀ t ∈ profileTimeInterval T, ZerProbDens (zlgG hα hf g0 t) :=
    fun t ht => ⟨fun z => (zlgG_pos hα hf hE t z).le, zlgG_integral hα hf hE ht⟩
  have le1 : ∀ N, zovEta N ≤ 1 := fun N => by linarith [zovEta_le_half N]
  have cd : ∀ N t, t ∈ profileTimeInterval T →
      ContDiff ℝ (⊤ : ℕ∞) (zlgF hα hf g0 (zovEta N) t) :=
    fun N t ht => (contDiff_const.mul (hf.schwartz.contDiff t ht)).add
      (contDiff_const.mul (zlgG_contDiff hα hf hE ht))
  have tr : ∀ N : ℕ, 1 ≤ N →
      ZplTransported α T (zlgF hα hf g0 (zovEta N)) (rieszField α f) :=
    fun N hN => zpl_mix_transported hf (zlgPhi_spec hα hf).1 g0 hE.smooth hE.pos
      (zovEta_pos hN) (zovEta_le_half N)
  obtain ⟨M, hM0, hM⟩ := zlg_fieldBound hα hf
  obtain ⟨C1, hC10, hC1⟩ := zlg_field hα hf hE
  refine ⟨hf.hT, rfl, tr, cd, fun N t ht => (cd N t ht).continuous.measurable,
    fun N t ht => zer_mix_isDens _ _ (pf t ht) (pg t ht)
    (zovEta_nonneg N) (le1 N), fun N k t ht => zer_tv_product _ _ (pf t ht) (pg t ht)
    (zovEta_nonneg N) (le1 N) k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, zsb_field_C1 hα hf hE⟩
  · intro k
    obtain ⟨Cf,hCf0,hCf⟩ := zsb_f_decay hf k
    obtain ⟨CG,hCG0,hCG⟩ := zsb_G_decay hα hf hE k
    refine ⟨Cf + CG, add_nonneg hCf0 hCG0, fun N hN t ht z => ?_⟩
    have hη0 := zovEta_nonneg N
    have hη1 : zovEta N ≤ 1 := by linarith [zovEta_le_half N]
    show (1 + ‖z‖) ^ k * ((1 - zovEta N) * f t z + zovEta N * zlgG hα hf g0 t z)
      ≤ Cf + CG
    have hX1 : 0 ≤ (1 + ‖z‖) ^ k * f t z :=
      mul_nonneg (by positivity) (hf.nonnegative t ht z)
    have hX2 : 0 ≤ (1 + ‖z‖) ^ k * zlgG hα hf g0 t z :=
      mul_nonneg (by positivity) (zlgG_pos hα hf hE t z).le
    have e : (1 + ‖z‖) ^ k * ((1 - zovEta N) * f t z + zovEta N * zlgG hα hf g0 t z)
        = (1 - zovEta N) * ((1 + ‖z‖) ^ k * f t z)
          + zovEta N * ((1 + ‖z‖) ^ k * zlgG hα hf g0 t z) := by ring
    have b1 : (1 - zovEta N) * ((1 + ‖z‖) ^ k * f t z) ≤ Cf := by
      nlinarith [mul_nonneg hη0 hX1, hCf t ht z]
    have b2 : zovEta N * ((1 + ‖z‖) ^ k * zlgG hα hf g0 t z) ≤ CG := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hη1) hX2, hCG t ht z]
    rw [e]
    linarith

  · intro n hn lam hl hu
    obtain ⟨C,hC,H⟩ := zlg_deriv hα hf hE hn hl hu
    exact ⟨C,hC, fun N hN => H _ ⟨zovEta_pos hN, zovEta_le_half N⟩⟩
  · intro lam hl hu
    obtain ⟨C,hC,H⟩ := zlg_score hα hf hE hl hu
    exact ⟨C,hC, fun N hN => H _ ⟨zovEta_pos hN, zovEta_le_half N⟩⟩
  · exact fun N hN t ht => zz_score_meas (G := zlgF hα hf g0 (zovEta N))
      (cd N t ht) ((tr N hN).positive t ht)
  · exact fun N _ t ht => zz_rieszField_meas α _ (cd N t ht).continuous
  · exact fun _ ht => m2_flat_rieszField_measurable hf ht
  · -- field bounds
    refine ⟨M + C1, add_nonneg hM0 hC10, fun N hN t ht x => ⟨?_, ?_⟩⟩
    · have hd := hC1 (zovEta N) ⟨zovEta_pos hN, by linarith [zovEta_le_half N]⟩ t ht x
      have hM' := hM t ht x
      have hC1η : C1 * zovEta N ≤ C1 := by
        nlinarith [mul_nonneg hC10 (by linarith [zovEta_le_half N] : (0:ℝ) ≤ 1 - zovEta N)]
      have tri := norm_sub_norm_le (rieszField α (zlgF hα hf g0 (zovEta N)) t x)
        (rieszField α f t x)
      linarith
    · have hd := hC1 (zovEta N) ⟨zovEta_pos hN, by linarith [zovEta_le_half N]⟩ t ht x
      have hM' := hM t ht x
      have hs : ‖rieszField α f t x - rieszField α (zlgF hα hf g0 (zovEta N)) t x‖
          ≤ C1 * (N : ℝ) ^ (-2 : ℝ) := by
        rw [norm_sub_rev]
        exact hd.trans (mul_le_mul_of_nonneg_left (zovEta_le_pow N) hC10)
      have hpow : (0 : ℝ) ≤ (N : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      calc ‖rieszField α f t x - rieszField α (zlgF hα hf g0 (zovEta N)) t x‖
          ≤ C1 * (N : ℝ) ^ (-2 : ℝ) := hs
        _ ≤ (M + C1) * (N : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hpow


theorem zsb_envelope {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) :
    ∃ g0, ZlgEnvelope f g0 := by
  obtain ⟨g, hp, hs, hi, hm, hd, hl, hb⟩ := zer_envelope hf
  exact ⟨g, hp, hs, hi, hm, hd, hl, hb⟩

#print axioms zsb_f_decay
#print axioms zsb_f_mass
#print axioms zsb_family
#print axioms zsb_envelope

end RieszChaos.ProofsB
