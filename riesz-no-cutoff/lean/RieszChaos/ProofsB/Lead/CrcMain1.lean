module

public import RieszChaos.ProofsB.Lead.CrcKernel

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

lemma crc_gW_eq (t : Pos) : (1 + ‖t‖) ^ (-(4 : ℝ)) = ((1 + ‖t‖) ^ 4)⁻¹ := by
  rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma crc_gW_int : Integrable (fun t : Pos => (1 + ‖t‖) ^ (-(4 : ℝ))) := by
  apply integrable_one_add_norm
  rw [finrank_euclideanSpace_fin]
  norm_num

lemma crc_bracket_one (z : Phase) : 1 ≤ japaneseBracket z := by
  have h1 : japaneseBracket z ^ 2 = 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    unfold japaneseBracket phaseNormSq
    rw [Real.sq_sqrt (by positivity)]
    ring
  have h0 : 0 ≤ japaneseBracket z := by unfold japaneseBracket; exact Real.sqrt_nonneg _
  nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

lemma crc_wt_pair {z : Phase} {F C : ℝ} (hC : 0 ≤ C)
    (h : japaneseBracket z ^ 8 * F ≤ C) :
    F ≤ 16 * C * ((1 + ‖z.1‖) ^ 4)⁻¹ * ((1 + ‖z.2‖) ^ 4)⁻¹ := by
  have hs1 := crc_bracket_one z
  have hs0 : 0 < japaneseBracket z := by linarith
  have hs8 : 0 < japaneseBracket z ^ 8 := by positivity
  have hF : F ≤ C * (japaneseBracket z ^ 8)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hs8]
    linarith [h, mul_comm F (japaneseBracket z ^ 8)]
  have hM : (1 + ‖z.1‖) * (1 + ‖z.2‖) ≤ 2 * japaneseBracket z ^ 2 := crc_bracket_fst_snd z
  have hM0 : 0 ≤ (1 + ‖z.1‖) * (1 + ‖z.2‖) := by positivity
  have hM4 : ((1 + ‖z.1‖) * (1 + ‖z.2‖)) ^ 4 ≤ 16 * japaneseBracket z ^ 8 := by
    have := pow_le_pow_left₀ hM0 hM 4
    nlinarith [this]
  have hinv : (japaneseBracket z ^ 8)⁻¹ ≤ 16 * (((1 + ‖z.1‖) * (1 + ‖z.2‖)) ^ 4)⁻¹ := by
    have hpos : 0 < ((1 + ‖z.1‖) * (1 + ‖z.2‖)) ^ 4 := by positivity
    calc (japaneseBracket z ^ 8)⁻¹ ≤ (((1 + ‖z.1‖) * (1 + ‖z.2‖)) ^ 4 / 16)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
      _ = 16 * (((1 + ‖z.1‖) * (1 + ‖z.2‖)) ^ 4)⁻¹ := by
          rw [inv_div]; ring
  calc F ≤ C * (japaneseBracket z ^ 8)⁻¹ := hF
    _ ≤ C * (16 * (((1 + ‖z.1‖) * (1 + ‖z.2‖)) ^ 4)⁻¹) := mul_le_mul_of_nonneg_left hinv hC
    _ = 16 * C * ((1 + ‖z.1‖) ^ 4)⁻¹ * ((1 + ‖z.2‖) ^ 4)⁻¹ := by
          rw [mul_pow, mul_inv]; ring

lemma crc_wt_snd4 {z : Phase} {F C : ℝ} (hC : 0 ≤ C)
    (h : japaneseBracket z ^ 4 * F ≤ C) :
    F ≤ 4 * C * ((1 + ‖z.2‖) ^ 4)⁻¹ := by
  have hs1 := crc_bracket_one z
  have hs0 : 0 < japaneseBracket z := by linarith
  have hs4 : 0 < japaneseBracket z ^ 4 := by positivity
  have hF : F ≤ C * (japaneseBracket z ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hs4]
    linarith [h, mul_comm F (japaneseBracket z ^ 4)]
  have hq : (1 + ‖z.2‖) ^ 2 ≤ 2 * japaneseBracket z ^ 2 := crc_bracket_snd z
  have hq0 : 0 ≤ 1 + ‖z.2‖ := by positivity
  have hq4 : (1 + ‖z.2‖) ^ 4 ≤ 4 * japaneseBracket z ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hq 2
    nlinarith [this]
  have hinv : (japaneseBracket z ^ 4)⁻¹ ≤ 4 * ((1 + ‖z.2‖) ^ 4)⁻¹ := by
    have hpos : 0 < (1 + ‖z.2‖) ^ 4 := by positivity
    calc (japaneseBracket z ^ 4)⁻¹ ≤ ((1 + ‖z.2‖) ^ 4 / 4)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
      _ = 4 * ((1 + ‖z.2‖) ^ 4)⁻¹ := by rw [inv_div]; ring
  calc F ≤ C * (japaneseBracket z ^ 4)⁻¹ := hF
    _ ≤ C * (4 * ((1 + ‖z.2‖) ^ 4)⁻¹) := mul_le_mul_of_nonneg_left hinv hC
    _ = 4 * C * ((1 + ‖z.2‖) ^ 4)⁻¹ := by ring

lemma crc_wt_snd8 {z : Phase} {F C : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F)
    (h : japaneseBracket z ^ 8 * F ≤ C) :
    F ≤ 4 * C * ((1 + ‖z.2‖) ^ 4)⁻¹ := by
  have hs1 := crc_bracket_one z
  have h4 : japaneseBracket z ^ 4 ≤ japaneseBracket z ^ 8 :=
    pow_le_pow_right₀ hs1 (by norm_num)
  apply crc_wt_snd4 hC _ 
  calc japaneseBracket z ^ 4 * F ≤ japaneseBracket z ^ 8 * F :=
        mul_le_mul_of_nonneg_right h4 hF
    _ ≤ C := h

lemma crc_f_lip_x {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) {C1 : ℝ} (hC0 : 0 ≤ C1)
    (hC1 : ∀ z : Phase, japaneseBracket z ^ 4 * ‖iteratedFDeriv ℝ 1 (f t) z‖ ≤ C1)
    (w : Pos) {b c : Phase} (hb2 : b.2 = w) (hc2 : c.2 = w) :
    ‖f t b - f t c‖ ≤ 4 * C1 * ((1 + ‖w‖) ^ 4)⁻¹ * ‖b - c‖ := by
  set S : Set Phase := {z : Phase | z.2 = w} with hS
  have hdiff : ∀ z : Phase, DifferentiableAt ℝ (f t) z := fun z =>
    ((hb.regularity.slice_contDiff t ht).differentiable (by simp)) z
  have hconv : Convex ℝ S := by
    intro z1 hz1 z2 hz2 a c' ha hc' hac
    simp only [hS, Set.mem_setOf_eq, Prod.snd_add, Prod.smul_snd] at hz1 hz2 ⊢
    rw [hz1, hz2, ← add_smul, hac, one_smul]
  have hbound : ∀ z ∈ S, ‖fderiv ℝ (f t) z‖ ≤ 4 * C1 * ((1 + ‖w‖) ^ 4)⁻¹ := by
    intro z hz
    have hzw : z.2 = w := hz
    have h1 := hC1 z
    rw [norm_iteratedFDeriv_one] at h1
    have h2 := crc_wt_snd4 hC0 h1
    rw [hzw] at h2
    exact h2
  have hb' : b ∈ S := hb2
  have hc' : c ∈ S := hc2
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le (f := f t)
    (fun z _ => hdiff z) hbound hconv hc' hb'
  exact key

end RieszChaos.ProofsB
