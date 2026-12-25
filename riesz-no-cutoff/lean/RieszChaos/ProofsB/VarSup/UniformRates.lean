module

public import RieszChaos.ProofsB.VarSup.FieldRow
public import RieszChaos.ProofsB.VarSup.RateIntegral
public import RieszChaos.ProofsB.VarSup.ReferenceRate
public import RieszChaos.ProofsB.VarSup.Modulus

/-! # Uniform integrated rates for one smooth datum -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal

theorem varSup_uniform_rates {α T : ℝ} (hα : 2 < α ∧ α < 3)
    {f : Phase → ℝ} (hf : IsPositiveProbabilityDensity f) (hd : ContDiff ℝ 1 f)
    (g : ℕ → ℝ → Phase → ℝ)
    (hzero : g 2 0 = f) (hT : 0 < T)
    (hreg : ∀ N, 2 ≤ N → ContDiffOn ℝ 1 (fun p : ℝ × Phase => g N p.1 p.2) (Icc 0 T ×ˢ univ))
    (he : ∀ N, 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ z,
      fderivWithin ℝ (fun p : ℝ × Phase => g N p.1 p.2) (Icc 0 T ×ˢ univ) (t,z)
        (1,(velocity z,rieszField α (g N) t (position z))) = 0)
    (hp : ∀ N, 2 ≤ N → ∀ t ∈ Icc 0 T, IsPositiveProbabilityDensity (g N t) ∧ Measurable (g N t))
    (hdec : ∀ j k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ z,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (g N t) z‖ ≤ C) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ N, 2 ≤ N →
      (∫⁻ Z : Config N, ‖varSupRate α f Z‖ₑ) ≤ ENNReal.ofReal (C*N) ∧
      ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, (∫ z, |g N t z - g N s z|) ≤ D * |t-s| := by
  obtain ⟨A,hA,h0⟩ := hdec 0 8
  obtain ⟨B,hB,h1⟩ := hdec 1 10
  obtain ⟨R,hR,hr⟩ := varSup_field_row hα A hA
  have hrow N hN t ht := hr (g N) t (hp N hN t ht).2 (hp N hN t ht).1.positive
    (fun z => by simpa only [norm_iteratedFDeriv_zero] using h0 N hN t ht z)
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hrow0 := (hrow 2 le_rfl 0 hz).1
  change ∀ x, (∫⁻ y, varSupSing α x y.1 ∂oneParticleMeasure (g 2 0)) ≤ R at hrow0
  rw [hzero] at hrow0
  have h1' := h1 2 le_rfl 0 hz
  rw [hzero] at h1'
  obtain ⟨hu,hv⟩ := varSup_rapid_moment hd hB h1'
  let M := (∫⁻ x, ‖fderiv ℝ f x‖ₑ * ‖x.2‖ₑ) + (∫⁻ x, ‖fderiv ℝ f x‖ₑ) * R
  have hm : M < ⊤ := ENNReal.add_lt_top.mpr ⟨hu,ENNReal.mul_lt_top hv hR⟩
  have hw : 0 ≤ ∫ z : Phase, (japaneseBracket z ^ 8)⁻¹ :=
    integral_nonneg (fun z => inv_nonneg.mpr (by positivity))
  refine ⟨M.toReal,B*(1+R.toReal)*(∫ z : Phase, (japaneseBracket z ^ 8)⁻¹),
    ENNReal.toReal_nonneg, by positivity, fun N hN => ⟨?_,?_⟩⟩
  · refine (varSup_rate_integral hα hf hd N hN R hrow0).trans_eq ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm.ne,
      ENNReal.ofReal_natCast, mul_comm]
  · intro t ht s hs
    exact varSup_reference_dist (hreg N hN) (E := fun t z => rieszField α (g N) t (position z))
      (he N hN) (fun r h => (hp N hN r h).1.integrable) ENNReal.toReal_nonneg
      (fun r h z => (hrow N hN r h).2 (position z)) (h1 N hN) ht hs

end RieszChaos.ProofsB
