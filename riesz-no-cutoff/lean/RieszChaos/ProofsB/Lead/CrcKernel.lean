module

public import RieszChaos.ProofsB.Lead.CrsDefs

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

lemma crc_rpow_neg3 {a : ℝ} (ha : 0 < a) :
    a ^ (-(1 + 2 : ℝ)) = (a ^ 3)⁻¹ := by
  rw [show -(1 + 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]

lemma crc_kernel_norm {u : Pos} (hu : u ≠ 0) :
    ‖rieszKernel 2 u‖ = (‖u‖ ^ 2)⁻¹ := by
  have ha : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [rieszKernel_of_ne_zero 2 hu, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
    crc_rpow_neg3 ha]
  field_simp

lemma crc_scalar {ρ a b : ℝ} (hρ : 0 < ρ) (ha : ρ ≤ a) (hb : ρ ≤ b) :
    |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * b ≤ 3 * (ρ ^ 3)⁻¹ * |a - b| := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have e : (a ^ 3)⁻¹ - (b ^ 3)⁻¹ = -((a - b) * (a ^ 2 + a * b + b ^ 2)) / (a ^ 3 * b ^ 3) := by
    field_simp; ring
  have hab : ρ ^ 3 ≤ a * b ^ 2 := by
    have := mul_le_mul ha (pow_le_pow_left₀ hρ.le hb 2) (by positivity) (by positivity)
    nlinarith
  have hab' : ρ ^ 3 ≤ a ^ 2 * b := by
    have := mul_le_mul (pow_le_pow_left₀ hρ.le ha 2) hb (by positivity) (by positivity)
    nlinarith
  have hρ3 : ρ ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hρ.le ha 3
  have h1 : a ^ 2 * b * ρ ^ 3 ≤ a ^ 2 * b * (a * b ^ 2) := mul_le_mul_of_nonneg_left hab (by positivity)
  have h2 : a * b ^ 2 * ρ ^ 3 ≤ a * b ^ 2 * (a ^ 2 * b) := mul_le_mul_of_nonneg_left hab' (by positivity)
  have h3 : b ^ 3 * ρ ^ 3 ≤ b ^ 3 * a ^ 3 := mul_le_mul_of_nonneg_left hρ3 (by positivity)
  have key : (a ^ 2 + a * b + b ^ 2) * b / (a ^ 3 * b ^ 3) ≤ 3 / ρ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have lhs : |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| * b = |a - b| * ((a ^ 2 + a * b + b ^ 2) * b / (a ^ 3 * b ^ 3)) := by
    rw [e, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < a ^ 3 * b ^ 3),
      abs_of_pos (by positivity : (0:ℝ) < a ^ 2 + a * b + b ^ 2)]
    field_simp
  rw [lhs]
  calc |a - b| * ((a ^ 2 + a * b + b ^ 2) * b / (a ^ 3 * b ^ 3)) ≤ |a - b| * (3 / ρ ^ 3) :=
        mul_le_mul_of_nonneg_left key (abs_nonneg _)
    _ = 3 * (ρ ^ 3)⁻¹ * |a - b| := by ring

lemma crc_kernel_lip {ρ : ℝ} (hρ : 0 < ρ) {u u' : Pos} (hu : ρ ≤ ‖u‖) (hu' : ρ ≤ ‖u'‖) :
    ‖rieszKernel 2 u - rieszKernel 2 u'‖ ≤ 4 * (ρ ^ 3)⁻¹ * ‖u - u'‖ := by
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; linarith
  have hu0' : u' ≠ 0 := by
    intro h; rw [h, norm_zero] at hu'; linarith
  have eK : ∀ {t : Pos}, t ≠ 0 → rieszKernel 2 t = (‖t‖ ^ 3)⁻¹ • t := by
    intro t ht
    rw [rieszKernel_of_ne_zero 2 ht, crc_rpow_neg3 (norm_pos_iff.mpr ht)]
  rw [eK hu0, eK hu0']
  have hdec : (‖u‖ ^ 3)⁻¹ • u - (‖u'‖ ^ 3)⁻¹ • u' =
      (‖u‖ ^ 3)⁻¹ • (u - u') + ((‖u‖ ^ 3)⁻¹ - (‖u'‖ ^ 3)⁻¹) • u' := by
    rw [smul_sub, sub_smul]; abel
  rw [hdec]
  have hρi : 0 ≤ (ρ ^ 3)⁻¹ := by positivity
  have h1 : ‖(‖u‖ ^ 3)⁻¹ • (u - u')‖ ≤ (ρ ^ 3)⁻¹ * ‖u - u'‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ hρ.le hu 3
  have h2 : ‖((‖u‖ ^ 3)⁻¹ - (‖u'‖ ^ 3)⁻¹) • u'‖ ≤ 3 * (ρ ^ 3)⁻¹ * ‖u - u'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hs := crc_scalar hρ hu hu'
    have ht : |‖u‖ - ‖u'‖| ≤ ‖u - u'‖ := abs_norm_sub_norm_le u u'
    have hn : 0 ≤ 3 * (ρ ^ 3)⁻¹ := by positivity
    calc |(‖u‖ ^ 3)⁻¹ - (‖u'‖ ^ 3)⁻¹| * ‖u'‖ ≤ 3 * (ρ ^ 3)⁻¹ * |‖u‖ - ‖u'‖| := hs
      _ ≤ 3 * (ρ ^ 3)⁻¹ * ‖u - u'‖ := mul_le_mul_of_nonneg_left ht hn
  calc _ ≤ ‖(‖u‖ ^ 3)⁻¹ • (u - u')‖ + ‖((‖u‖ ^ 3)⁻¹ - (‖u'‖ ^ 3)⁻¹) • u'‖ := norm_add_le _ _
    _ ≤ (ρ ^ 3)⁻¹ * ‖u - u'‖ + 3 * (ρ ^ 3)⁻¹ * ‖u - u'‖ := add_le_add h1 h2
    _ ≤ 4 * (ρ ^ 3)⁻¹ * ‖u - u'‖ := by nlinarith [norm_nonneg (u - u')]

lemma crc_phys_kernel {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {d h : ℝ} {y : Pos}
    (hd : 0 < d) (hh : 0 < h) (hy : 2 * d ≤ ‖h • y‖) :
    h ^ 2 • regularisedKernel 2 χ d (h • y) = rieszKernel 2 y := by
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, smul_zero, norm_zero] at hy
    linarith
  have hhy0 : h • y ≠ 0 := smul_ne_zero hh.ne' hy0
  have hn : ‖h • y‖ = h * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
  have hchi : χ (‖h • y‖ / d) = 0 := hχ.eq_zero _ (by rw [le_div_iff₀ hd]; linarith)
  rw [regularisedKernel_of_pos hd, hchi, sub_zero, one_smul, rieszKernel_of_ne_zero 2 hhy0,
    rieszKernel_of_ne_zero 2 hy0, hn, Real.mul_rpow hh.le (norm_nonneg _)]
  have hpow : h ^ (-(1 + 2 : ℝ)) * h ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hh]
    norm_num
  rw [smul_smul, smul_smul]
  congr 1
  linear_combination (‖y‖ ^ (-(1 + 2 : ℝ))) * hpow

lemma crc_bracket_sq (z : Phase) :
    japaneseBracket z ^ 2 = 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  unfold japaneseBracket phaseNormSq
  rw [Real.sq_sqrt (by positivity)]
  ring

lemma crc_bracket_fst_snd (z : Phase) :
    (1 + ‖z.1‖) * (1 + ‖z.2‖) ≤ 2 * japaneseBracket z ^ 2 := by
  rw [crc_bracket_sq]
  nlinarith [sq_nonneg (‖z.1‖ - 1), sq_nonneg (‖z.2‖ - 1), sq_nonneg (‖z.1‖ - ‖z.2‖),
    norm_nonneg z.1, norm_nonneg z.2]

lemma crc_bracket_snd (z : Phase) :
    (1 + ‖z.2‖) ^ 2 ≤ 2 * japaneseBracket z ^ 2 := by
  rw [crc_bracket_sq]
  nlinarith [sq_nonneg (‖z.2‖ - 1), sq_nonneg ‖z.1‖]

/-- Algebra of the four-term telescoping, with the physical and free integrands. -/
lemma crc_telescope {Fb Fc Bd M δ δ' ta tb : ℝ} {D D0 D' Ta Tb u u' U : Pos}
    (hFb : 0 ≤ Fb) (hBd : 0 ≤ Bd) (hM : 0 ≤ M)
    (hD0 : ‖D0‖ ≤ Bd) (hD : ‖D‖ ≤ Bd) (hD' : ‖D'‖ ≤ Bd)
    (hu : ‖u‖ ≤ M) (hu' : ‖u'‖ ≤ M) (hU : ‖U‖ ≤ M)
    (hDD0 : ‖D - D0‖ ≤ δ) (hUu : ‖U - u'‖ ≤ δ')
    (hsplit : D' - D0 = (Ta - Tb) + (D - D0))
    (hTa : Fb * ‖Ta‖ ≤ ta) (hTb : Fb * ‖Tb‖ ≤ tb) :
    |Fb * inner ℝ D u * inner ℝ D' U - Fc * inner ℝ D0 u * inner ℝ D0 u'| ≤
      2 * Fb * δ * Bd * M ^ 2 + Fb * Bd ^ 2 * M * δ' + Bd * M ^ 2 * (ta + tb)
        + |Fb - Fc| * Bd ^ 2 * M ^ 2 := by
  have hδ : 0 ≤ δ := le_trans (norm_nonneg _) hDD0
  have hδ' : 0 ≤ δ' := le_trans (norm_nonneg _) hUu
  have hI : inner ℝ D' U - inner ℝ D0 u' =
      inner ℝ D' (U - u') + inner ℝ (Ta - Tb) u' + inner ℝ (D - D0) u' := by
    have h2 : inner ℝ D' (U - u') + inner ℝ (D' - D0) u' = inner ℝ D' U - inner ℝ D0 u' := by
      rw [inner_sub_right, inner_sub_left]; ring
    have h3 : inner ℝ (D' - D0) u' = inner ℝ (Ta - Tb) u' + inner ℝ (D - D0) u' := by
      rw [hsplit, inner_add_left]
    linarith
  have e : Fb * inner ℝ D u * inner ℝ D' U - Fc * inner ℝ D0 u * inner ℝ D0 u' =
      Fb * inner ℝ (D - D0) u * inner ℝ D' U
        + Fb * inner ℝ D0 u * (inner ℝ D' (U - u') + inner ℝ (Ta - Tb) u' + inner ℝ (D - D0) u')
        + (Fb - Fc) * inner ℝ D0 u * inner ℝ D0 u' := by
    rw [← hI, inner_sub_left]; ring
  rw [e]
  have bA1 : |inner ℝ (D - D0) u| ≤ δ * M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hDD0 hu (norm_nonneg _) hδ)
  have bA2 : |inner ℝ D' U| ≤ Bd * M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hD' hU (norm_nonneg _) hBd)
  have bP : |inner ℝ D0 u| ≤ Bd * M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hD0 hu (norm_nonneg _) hBd)
  have bX1 : |inner ℝ D' (U - u')| ≤ Bd * δ' :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hD' hUu (norm_nonneg _) hBd)
  have bX2 : |inner ℝ (Ta - Tb) u'| ≤ M * (‖Ta‖ + ‖Tb‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖Ta - Tb‖ ≤ ‖Ta‖ + ‖Tb‖ := norm_sub_le Ta Tb
    calc ‖Ta - Tb‖ * ‖u'‖ ≤ (‖Ta‖ + ‖Tb‖) * M :=
          mul_le_mul h1 hu' (norm_nonneg _) (by positivity)
      _ = M * (‖Ta‖ + ‖Tb‖) := by ring
  have bX3 : |inner ℝ (D - D0) u'| ≤ δ * M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hDD0 hu' (norm_nonneg _) hδ)
  have bX : |inner ℝ D' (U - u') + inner ℝ (Ta - Tb) u' + inner ℝ (D - D0) u'| ≤
      Bd * δ' + M * (‖Ta‖ + ‖Tb‖) + δ * M := by
    have := abs_add_three (inner ℝ D' (U - u')) (inner ℝ (Ta - Tb) u') (inner ℝ (D - D0) u')
    linarith
  have hA : |Fb * inner ℝ (D - D0) u * inner ℝ D' U| ≤ Fb * (δ * M) * (Bd * M) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hFb]
    exact mul_le_mul (mul_le_mul_of_nonneg_left bA1 hFb) bA2 (abs_nonneg _)
      (mul_nonneg hFb (mul_nonneg hδ hM))
  have hB : |Fb * inner ℝ D0 u * (inner ℝ D' (U - u') + inner ℝ (Ta - Tb) u' + inner ℝ (D - D0) u')|
      ≤ Fb * (Bd * M) * (Bd * δ' + M * (‖Ta‖ + ‖Tb‖) + δ * M) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hFb]
    exact mul_le_mul (mul_le_mul_of_nonneg_left bP hFb) bX (abs_nonneg _)
      (mul_nonneg hFb (mul_nonneg hBd hM))
  have hC : |(Fb - Fc) * inner ℝ D0 u * inner ℝ D0 u'| ≤ |Fb - Fc| * (Bd * M) * (Bd * M) := by
    have bP' : |inner ℝ D0 u'| ≤ Bd * M :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hD0 hu' (norm_nonneg _) hBd)
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left bP (abs_nonneg _)) bP' (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (mul_nonneg hBd hM))
  have hT : 0 ≤ Bd * M ^ 2 := by positivity
  have eB : Fb * (Bd * M) * (Bd * δ' + M * (‖Ta‖ + ‖Tb‖) + δ * M) =
      Fb * Bd ^ 2 * M * δ' + Bd * M ^ 2 * (Fb * ‖Ta‖) + Bd * M ^ 2 * (Fb * ‖Tb‖)
        + Fb * Bd * M ^ 2 * δ := by ring
  have eA : Fb * (δ * M) * (Bd * M) = Fb * δ * Bd * M ^ 2 := by ring
  have eC : |Fb - Fc| * (Bd * M) * (Bd * M) = |Fb - Fc| * Bd ^ 2 * M ^ 2 := by ring
  have hTa' := mul_le_mul_of_nonneg_left hTa hT
  have hTb' := mul_le_mul_of_nonneg_left hTb hT
  have htri := abs_add_three (Fb * inner ℝ (D - D0) u * inner ℝ D' U)
    (Fb * inner ℝ D0 u * (inner ℝ D' (U - u') + inner ℝ (Ta - Tb) u' + inner ℝ (D - D0) u'))
    ((Fb - Fc) * inner ℝ D0 u * inner ℝ D0 u')
  have hFδ : 0 ≤ Fb * Bd * M ^ 2 * δ := by positivity
  nlinarith [htri, hA, hB, hC, eB, eA, eC, hTa', hTb', hFδ]

end RieszChaos.ProofsB
