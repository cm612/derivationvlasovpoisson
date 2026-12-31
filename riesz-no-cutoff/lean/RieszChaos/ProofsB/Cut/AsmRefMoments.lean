module

public import RieszChaos.ProofsB.Cut.ForestCases
public import RieszChaos.ProofsB.Cut.MixTail
public import RieszChaos.ProofsB.Cut.RepSymMark

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal

theorem cut_asm_bracket_cont : Continuous (fun z : Phase => japaneseBracket z) := by
  unfold japaneseBracket phaseNormSq
  fun_prop

theorem cut_asm_velocity_bracket (z : Phase) : ‖velocity z‖ ≤ japaneseBracket z := by
  rw [← sq_le_sq₀ (norm_nonneg _) (japaneseBracket_pos z).le,japaneseBracket_sq]
  change ‖velocity z‖ ^ 2 ≤ 1+(‖position z‖^2+‖velocity z‖^2)
  nlinarith [sq_nonneg ‖position z‖]

set_option maxHeartbeats 600000 in
/-- Every fixed moment of the mixture sampling mark is finite and bounded
uniformly in the particle number and start time. -/
theorem cut_asm_mix_bracket_moment (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T,
      Integrable (fun z : Phase => japaneseBracket z^k) (vlasovMeasure (D.F N) s) ∧
      (∫ z, japaneseBracket z^k ∂vlasovMeasure (D.F N) s) ≤ C := by
  obtain ⟨B,hB,hdec⟩ := cut_mix_density_decay D hm (k+8)
  let C := B*(2:ℝ)^(k+8)
  let G (z : Phase) := japaneseBracket z ^ (-(8:ℝ))
  have hG : Integrable G := pr_jb_rpow_integrable (r := 8) (by norm_num)
  have hGn (z : Phase) : 0 ≤ G z := by positivity [japaneseBracket_pos z]
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C*(∫ z,G z),mul_nonneg hC (integral_nonneg hGn),?_⟩
  intro N hN s hs
  let μ := vlasovMeasure (D.F N) s
  let J (z : Phase) := japaneseBracket z^k
  have hJ : Measurable J := cut_asm_bracket_cont.measurable.pow_const _
  have hJn (z : Phase) : 0 ≤ J z := by unfold J; positivity [japaneseBracket_pos z]
  have hD := D.meas N hN s hs
  have he : (∫⁻ z, ENNReal.ofReal (J z) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (D.F N s z)*ENNReal.ofReal (J z) ∂volume := by
    unfold μ vlasovMeasure
    exact lintegral_withDensity_eq_lintegral_mul _ hD.ennreal_ofReal hJ.ennreal_ofReal
  have hb (z : Phase) : D.F N s z * J z ≤ C*G z := by
    obtain ⟨hz,hp⟩ := hdec N s hs z
    have hJb : japaneseBracket z ≤ 2*(1+‖z‖) := by
      rw [← sq_le_sq₀ (japaneseBracket_pos z).le (by positivity),japaneseBracket_sq]
      have hx : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
      have hy : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
      change 1 + (‖z.1‖^2 + ‖z.2‖^2) ≤ _
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2,
        pow_le_pow_left₀ (norm_nonneg _) hy 2, norm_nonneg z, sq_nonneg ‖z‖]
    have hCz : D.F N s z * japaneseBracket z^(k+8) ≤ C := calc
      _ ≤ D.F N s z * (2*(1+‖z‖))^(k+8) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (japaneseBracket_pos z).le hJb _) hz
      _ = (D.F N s z*(1+‖z‖)^(k+8))*(2:ℝ)^(k+8) := by rw [mul_pow]; ring
      _ ≤ C := mul_le_mul_of_nonneg_right hp (by positivity)
    unfold J G
    rw [Real.rpow_neg (japaneseBracket_pos z).le,Real.rpow_ofNat,
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos (japaneseBracket_pos z) _),mul_assoc,← pow_add]
    exact hCz
  have hBound : (∫⁻ z, ENNReal.ofReal (J z) ∂μ) ≤ ENNReal.ofReal (C*(∫ z,G z)) := by
    rw [he]
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (C*G z) ∂volume := by
        apply lintegral_mono
        intro z
        change ENNReal.ofReal (D.F N s z)*ENNReal.ofReal (J z) ≤ ENNReal.ofReal (C*G z)
        rw [← ENNReal.ofReal_mul (hdec N s hs z).1]
        exact ENNReal.ofReal_le_ofReal (hb z)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hG.const_mul C)
          (ae_of_all _ fun z => mul_nonneg hC (hGn z)),integral_const_mul]
  have hI : Integrable J μ := by
    refine ⟨hJ.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩
    simpa only [Real.norm_eq_abs,fun z => abs_of_nonneg (hJn z)] using
      hBound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (integral_nonneg hGn))).1
  exact (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hJn)).trans_le hBound

/-- Bracket moments of every order for all three sampling regimes. -/
theorem cut_asm_bracket_moment (D : CutTrial) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T,
      Integrable (fun z : Phase => japaneseBracket z^k) (vlasovMeasure (D.F N) s) ∧
      (∫ z, japaneseBracket z^k ∂vlasovMeasure (D.F N) s) ≤ C := by
  let P (D : CutTrial) := ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T,
    Integrable (fun z : Phase => japaneseBracket z^k) (vlasovMeasure (D.F N) s) ∧
    (∫ z, japaneseBracket z^k ∂vlasovMeasure (D.F N) s) ≤ C
  apply cut_forest_cases (P := P) _ _ D
  · intro D hD
    obtain ⟨hf,hF⟩ := cut_forest_base hD
    obtain ⟨C,hC,H⟩ := cut_repeat_sym_mark_moment hf k
    refine ⟨C,hC,?_⟩
    intro N hN s hs
    rw [hF N]
    exact ⟨cut_repeat_sym_mark_integrable hf hs k,H s hs⟩
  · exact fun D hm _ => cut_asm_mix_bracket_moment D hm k

/-- All powers of a coordinate bracket inherit the one-mark moments. -/
theorem cut_asm_bracket_eval_integrable (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ profileTimeInterval D.T) (k : ℕ) (i : Fin N) :
    Integrable (fun Z : Config N => japaneseBracket (Z i)^k) (productLaw (D.F N) s N) := by
  obtain ⟨C,hC,H⟩ := cut_asm_bracket_moment D k
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs
  rw [productLaw_eq_pi]
  exact integrable_comp_eval (μ := fun _ : Fin N => vlasovMeasure (D.F N) s)
    (i := i) (f := fun z : Phase => japaneseBracket z^k) (H N hN s hs).1

/-- In each sampling regime the total speed has finite second moment. -/
theorem cut_asm_velocity_sum_memLp (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) :
    MemLp (fun Z : Config N => ∑ i : Fin N, ‖velocity (Z i)‖) 2
      (productLaw (D.F N) s N) := by
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  refine memLp_finsetSum (f := fun i (Z : Config N) => ‖velocity (Z i)‖) Finset.univ ?_
  intro i _
  have hmeas : Measurable (fun Z : Config N => ‖velocity (Z i)‖) :=
    (measurable_snd.comp (measurable_pi_apply i)).norm
  apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
  refine (cut_asm_bracket_eval_integrable D hN s hs' 2 i).mono'
    (hmeas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun Z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (cut_asm_velocity_bracket (Z i)) 2

end RieszChaos.ProofsB
