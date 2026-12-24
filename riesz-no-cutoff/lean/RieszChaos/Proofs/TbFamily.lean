module

public import RieszChaos.Proofs.TbGram3
public import RieszChaos.Proofs.TbGramLA

/-!
# `tb_family`: the explicit orthonormal family for `lemma_tubes` (brief Part B, final step)

For `m ≥ 1` the family `φ_a = ∑_c Φ_ac (√d_c)⁻¹ (h_c - μ_c)` (with `Φ = 1 + κ w wᵀ`,
`w_c = μ_c/√d_c`, `κ = 1/(r(1+r))`, `r = √(1 - ∑ w²)`) is an orthonormal family of centred
tests with `C_b^j` norms `≤ C_j m^{3+j}`, and it satisfies the Frobenius comparison of
`tb_gram_abstract` against the normalised centred bumps `ẽ_c = (√d_c)⁻¹ (h_c - μ_c)`.

Main result: `tb_family`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- The explicit orthonormal family of `lemma_tubes` at the cube centres (brief Part B). -/
theorem tb_family [IsFiniteMeasure (vlasovMeasure f 0)] (h : PathLossProfile T f) (R₀ : ℝ)
    (hR₀ : 0 ≤ R₀) :
    ∃ (m0 : ℕ) (C6 : ℝ) (Cj : ℕ → ℝ), 1 ≤ m0 ∧ 0 < C6 ∧ (∀ j : ℕ, 0 < Cj j) ∧
      ∀ m : ℕ, m0 ≤ m → ∃ (l : ℕ) (φ : Fin l → Phase → ℝ)
        (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
        (l : ℝ) ≤ C6 * (m : ℝ) ^ 6 ∧
        Orthonormal ℝ (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) ∧
        (∀ j : ℕ, ∀ a : Fin l, tubeCbNorm j (φ a) ≤ ENNReal.ofReal (Cj j * (m : ℝ) ^ (3 + j))) ∧
        ∀ X : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
          ∑ a ∈ tbCentres R₀ m, ∑ b ∈ tbCentres R₀ m,
              (⟪tbNormLp (vlasovMeasure f 0) m a, X (tbNormLp (vlasovMeasure f 0) m b)⟫_ℝ) ^ 2 ≤
            tubeMatrixSqSum X (centredTestFamily (vlasovMeasure f 0) φ hφ) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := h.isProbabilityMeasure_vlasovMeasure_zero
  obtain ⟨F, hF0, hFd⟩ := tb_density_upper h (2 * R₀ + 5) (by linarith)
  obtain ⟨lo, hlo, hlod⟩ := tb_dens_lower h (2 * R₀ + 7) (by linarith)
  have hlo1 : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), lo ≤ f 0 q :=
    fun q hq => hlod q (closedBall_subset_closedBall (by linarith) hq)
  have hCb : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → ∀ c : Phase,
      tubeCbNorm j (centredBump (vlasovMeasure f 0) m c) ≤
        ENNReal.ofReal (C * (m : ℝ) ^ (3 + j)) :=
    fun j => centredBump_tubeCbNorm_le_uniform (μ := vlasovMeasure f 0) j
  choose Cb hCb0 hCb using hCb
  have hLd0 : 0 < lo * tbW ^ 2 / 4096 := div_pos (mul_pos hlo (pow_pos tbW_pos 2)) (by norm_num)
  have hsLd : 0 < Real.sqrt (lo * tbW ^ 2 / 4096) := Real.sqrt_pos.2 hLd0
  have hc₀ : 0 < lo * ((1 / 2 : ℝ) ^ 3 * tbW) ^ 2 :=
    mul_pos hlo (pow_pos (mul_pos (by norm_num) tbW_pos) 2)
  have hUd0 : 0 ≤ F * tbW ^ 2 / 64 := div_nonneg (mul_nonneg hF0 (sq_nonneg _)) (by norm_num)
  have hBw0 : 0 ≤ (F * tbW ^ 2 / 64) / Real.sqrt (lo * tbW ^ 2 / 4096) :=
    div_nonneg hUd0 hsLd.le
  have hQ0 : 0 ≤ (2 * R₀ + 5) ^ 6 * ((F * tbW ^ 2 / 64) / Real.sqrt (lo * tbW ^ 2 / 4096)) ^ 2
      / (lo * ((1 / 2 : ℝ) ^ 3 * tbW) ^ 2) :=
    div_nonneg (mul_nonneg (pow_nonneg (by linarith) 6) (sq_nonneg _)) hc₀.le
  obtain ⟨Krow, hKrow⟩ : ∃ K : ℝ, K = (1 + (2 * R₀ + 5) ^ 6 *
      ((F * tbW ^ 2 / 64) / Real.sqrt (lo * tbW ^ 2 / 4096)) ^ 2
      / (lo * ((1 / 2 : ℝ) ^ 3 * tbW) ^ 2)) * (Real.sqrt (lo * tbW ^ 2 / 4096))⁻¹ := ⟨_, rfl⟩
  have hKrow0 : 0 ≤ Krow := by
    rw [hKrow]; exact mul_nonneg (by linarith) (inv_nonneg.2 hsLd.le)
  refine ⟨1, (2 * R₀ + 5) ^ 6, fun j => (Krow + 1) * (Cb j + 1), le_rfl,
    pow_pos (by linarith) 6, fun j => mul_pos (by linarith) (by linarith [hCb0 j]), ?_⟩
  intro m hm
  have hm0 : 0 < m := hm
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- the centres, their masses and second moments
  have hd_lo : ∀ i : Fin (Fintype.card {x // x ∈ tbCentres R₀ m}),
      lo * tbW ^ 2 / 4096 ≤ tbDen (vlasovMeasure f 0) m (tbCen R₀ m i) :=
    fun i => tb_bumpSq_lower h hR₀ hlo hlo1 hm (tb_centres_mem_ball hR₀ hm (tbCen_mem R₀ m i))
  have hd_pos : ∀ i : Fin (Fintype.card {x // x ∈ tbCentres R₀ m}),
      0 < tbDen (vlasovMeasure f 0) m (tbCen R₀ m i) :=
    fun i => lt_of_lt_of_le hLd0 (hd_lo i)
  obtain ⟨w, hw⟩ : ∃ w : Fin (Fintype.card {x // x ∈ tbCentres R₀ m}) → ℝ,
      ∀ i, w i = tbW' (vlasovMeasure f 0) m (tbCen R₀ m i) := ⟨_, fun i => rfl⟩
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i => by
    rw [hw]; exact div_nonneg (integral_nonneg (fun z => bumpAt_nonneg m (tbCen R₀ m i) z))
      (Real.sqrt_nonneg _)
  have hw_le : ∀ i, w i ≤ (F * tbW ^ 2 / 64 / Real.sqrt (lo * tbW ^ 2 / 4096)) *
      (1 / (m : ℝ)) ^ 3 := by
    intro i
    have hmu := tb_bumpMass_upper h hR₀ hF0 hFd hm (tb_centres_mem_ball hR₀ hm (tbCen_mem R₀ m i))
    have hsd : Real.sqrt (lo * tbW ^ 2 / 4096) ≤ Real.sqrt (tbDen (vlasovMeasure f 0) m (tbCen R₀ m i)) :=
      Real.sqrt_le_sqrt (hd_lo i)
    rw [hw]
    calc tbW' (vlasovMeasure f 0) m (tbCen R₀ m i)
        = bumpMass (vlasovMeasure f 0) m (tbCen R₀ m i) /
            Real.sqrt (tbDen (vlasovMeasure f 0) m (tbCen R₀ m i)) := rfl
      _ ≤ (F * tbW ^ 2 / 64 * (1 / (m : ℝ)) ^ 3) / Real.sqrt (lo * tbW ^ 2 / 4096) :=
          div_le_div₀ (mul_nonneg hUd0 (by positivity)) hmu hsLd hsd
      _ = (F * tbW ^ 2 / 64 / Real.sqrt (lo * tbW ^ 2 / 4096)) * (1 / (m : ℝ)) ^ 3 := by ring
  have hsumw : ∑ i, w i ^ 2 ≤ 1 - lo * ((1 / 2 : ℝ) ^ 3 * tbW) ^ 2 := by
    have := tb_sum_w_le hR₀ hm hlo hlod hd_pos
    simpa only [hw] using this
  have hs0 : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hlt : ∑ i, w i ^ 2 < 1 := by linarith
  obtain ⟨hκ0, hκ1⟩ := tb_kap_bounds hc₀ hs0 (by linarith)
  -- the family and its row sums
  set G : Fin (Fintype.card {x // x ∈ tbCentres R₀ m}) → Phase → ℝ :=
    fun c => centredBump (vlasovMeasure f 0) m (tbCen R₀ m c) with hGdef
  have hG : ∀ c, IsCentredTest (vlasovMeasure f 0) (G c) := fun c =>
    centredBump_isCentredTest m (tbCen R₀ m c)
  obtain ⟨A, hAdef⟩ : ∃ A : Matrix (Fin (Fintype.card {x // x ∈ tbCentres R₀ m}))
      (Fin (Fintype.card {x // x ∈ tbCentres R₀ m})) ℝ,
      ∀ a c, A a c = tbPhi w a c * (Real.sqrt (tbDen (vlasovMeasure f 0) m (tbCen R₀ m c)))⁻¹ :=
    ⟨_, fun a c => rfl⟩
  have hN : ((Fintype.card {x // x ∈ tbCentres R₀ m} : ℕ) : ℝ) ≤ (2 * R₀ + 5) ^ 6 * (m : ℝ) ^ 6 := by
    rw [card_tbCen]; exact tb_centres_card hR₀ hm
  have hrow : ∀ a, ∑ c, |A a c| ≤ Krow := by
    intro a
    have hβ : 0 ≤ (F * tbW ^ 2 / 64 / Real.sqrt (lo * tbW ^ 2 / 4096)) * (1 / (m : ℝ)) ^ 3 :=
      mul_nonneg hBw0 (by positivity)
    have hwb : ∀ c, |w c| ≤ (F * tbW ^ 2 / 64 / Real.sqrt (lo * tbW ^ 2 / 4096)) *
        (1 / (m : ℝ)) ^ 3 := fun c => by
      rw [abs_of_nonneg (hw_nonneg c)]; exact hw_le c
    have hrowsum := tb_row_abs_le w a (κ := tbKap (∑ c, w c ^ 2)) (hκ0) rfl hβ hwb hN
      (by positivity)
    have hkey : tbKap (∑ c, w c ^ 2) * ((F * tbW ^ 2 / 64 / Real.sqrt (lo * tbW ^ 2 / 4096)) *
        (1 / (m : ℝ)) ^ 3) * (((2 * R₀ + 5) ^ 6 * (m : ℝ) ^ 6) *
        ((F * tbW ^ 2 / 64 / Real.sqrt (lo * tbW ^ 2 / 4096)) * (1 / (m : ℝ)) ^ 3))
        ≤ (2 * R₀ + 5) ^ 6 * ((F * tbW ^ 2 / 64 / Real.sqrt (lo * tbW ^ 2 / 4096)) ^ 2)
          / (lo * ((1 / 2 : ℝ) ^ 3 * tbW) ^ 2) := by
      have e : ((F * tbW ^ 2 / 64 / Real.sqrt (lo * tbW ^ 2 / 4096)) * (1 / (m : ℝ)) ^ 3) *
          (((2 * R₀ + 5) ^ 6 * (m : ℝ) ^ 6) *
          ((F * tbW ^ 2 / 64 / Real.sqrt (lo * tbW ^ 2 / 4096)) * (1 / (m : ℝ)) ^ 3))
          = (2 * R₀ + 5) ^ 6 * ((F * tbW ^ 2 / 64 / Real.sqrt (lo * tbW ^ 2 / 4096)) ^ 2) := by
        have hm0' : (m : ℝ) ≠ 0 := by positivity
        field_simp
      calc _ = tbKap (∑ c, w c ^ 2) * (((F * tbW ^ 2 / 64 / Real.sqrt (lo * tbW ^ 2 / 4096)) *
            (1 / (m : ℝ)) ^ 3) * (((2 * R₀ + 5) ^ 6 * (m : ℝ) ^ 6) *
            ((F * tbW ^ 2 / 64 / Real.sqrt (lo * tbW ^ 2 / 4096)) * (1 / (m : ℝ)) ^ 3))) := by ring
        _ = tbKap (∑ c, w c ^ 2) * ((2 * R₀ + 5) ^ 6 * ((F * tbW ^ 2 / 64 /
              Real.sqrt (lo * tbW ^ 2 / 4096)) ^ 2)) := by rw [e]
        _ ≤ (1 / (lo * ((1 / 2 : ℝ) ^ 3 * tbW) ^ 2)) * ((2 * R₀ + 5) ^ 6 *
              ((F * tbW ^ 2 / 64 / Real.sqrt (lo * tbW ^ 2 / 4096)) ^ 2)) :=
            mul_le_mul_of_nonneg_right hκ1 (mul_nonneg (pow_nonneg (by linarith) 6) (sq_nonneg _))
        _ = _ := by ring
    have hsumA : ∑ c, |A a c| ≤ (∑ c, |tbPhi w a c|) * (Real.sqrt (lo * tbW ^ 2 / 4096))⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun c _ => ?_)
      have hs' : (Real.sqrt (tbDen (vlasovMeasure f 0) m (tbCen R₀ m c)))⁻¹ ≤
          (Real.sqrt (lo * tbW ^ 2 / 4096))⁻¹ :=
        inv_anti₀ hsLd (Real.sqrt_le_sqrt (hd_lo c))
      rw [hAdef, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left hs' (abs_nonneg _)
    have hmain : ∑ c, |tbPhi w a c| ≤ 1 + (2 * R₀ + 5) ^ 6 * ((F * tbW ^ 2 / 64 /
        Real.sqrt (lo * tbW ^ 2 / 4096)) ^ 2) / (lo * ((1 / 2 : ℝ) ^ 3 * tbW) ^ 2) := by
      linarith [hrowsum, hkey]
    have hfin := mul_le_mul_of_nonneg_right hmain (inv_nonneg.2 hsLd.le)
    rw [hKrow]
    linarith [hsumA, hfin]
  have hψ : ∀ a, smoothBoundedLp (vlasovMeasure f 0) (linCombFun A G a)
      (linCombFun_isSmoothBounded (fun c => (hG c).smoothBounded) a) =
        ∑ c, tbPhi w a c • tbNormLp (vlasovMeasure f 0) m (tbCen R₀ m c) := by
    intro a
    rw [smoothBoundedLp_linCombFun A (fun c => (hG c).smoothBounded) a]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    unfold tbNormLp
    rw [hAdef, mul_smul]
  have hgram : ∀ a b, ⟪tbNormLp (vlasovMeasure f 0) m (tbCen R₀ m a),
      tbNormLp (vlasovMeasure f 0) m (tbCen R₀ m b)⟫_ℝ =
        (if a = b then 1 else 0) - w a * w b := by
    intro a b
    have key := tb_normLp_inner (vlasovMeasure f 0) hm0 (hd_pos a) (hd_pos b)
      (fun hne => tb_centres_sep hm0 (tbCen_mem R₀ m a) (tbCen_mem R₀ m b) hne)
    rw [key, hw, hw]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab, if_neg (fun e => hab (tbCen_injective R₀ m e))]
  obtain ⟨hor, hfrob⟩ := tb_gram_abstract (E := Lp ℝ 2 (vlasovMeasure f 0))
    (fun i => tbNormLp (vlasovMeasure f 0) m (tbCen R₀ m i)) w hlt hgram
    (fun a => smoothBoundedLp (vlasovMeasure f 0) (linCombFun A G a)
      (linCombFun_isSmoothBounded (fun c => (hG c).smoothBounded) a)) hψ
  refine ⟨Fintype.card {x // x ∈ tbCentres R₀ m}, fun a => linCombFun A G a,
    fun a => linCombFun_isCentredTest A hG a, ?_, ?_, ?_, ?_⟩
  · exact hN
  · rw [orthonormal_iff_ite] at hor ⊢
    intro a b
    rw [← CentredL2.inner_coe (vlasovMeasure f 0)
      (centredTestClass (vlasovMeasure f 0) (linCombFun A G a) (linCombFun_isCentredTest A hG a))
      (centredTestClass (vlasovMeasure f 0) (linCombFun A G b) (linCombFun_isCentredTest A hG b))]
    exact hor a b
  · intro j a
    have hcb : ∀ c, IsCbBound j (G c) (Cb j * (m : ℝ) ^ (3 + j)) := fun c =>
      tb_isCbBound_of_tubeCbNorm (mul_nonneg (hCb0 j) (pow_nonneg (by positivity) _))
        (centredBump_isSmoothBounded m (tbCen R₀ m c)).contDiff (hCb j m hm (tbCen R₀ m c))
    have hM : 0 ≤ (m : ℝ) ^ (3 + j) := pow_nonneg (by positivity) _
    calc tubeCbNorm j (linCombFun A G a)
        ≤ ENNReal.ofReal ((∑ c, |A a c|) * (Cb j * (m : ℝ) ^ (3 + j))) :=
          tubeCbNorm_linCombFun_le hcb a
      _ ≤ ENNReal.ofReal (Krow * (Cb j * (m : ℝ) ^ (3 + j))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hrow a) (mul_nonneg (hCb0 j) hM))
      _ ≤ ENNReal.ofReal ((Krow + 1) * (Cb j + 1) * (m : ℝ) ^ (3 + j)) :=
          ENNReal.ofReal_le_ofReal (by
            nlinarith [mul_nonneg hM (by linarith [hCb0 j, hKrow0] : (0 : ℝ) ≤ Krow + Cb j + 1)])
  · intro X
    have L : ∑ a ∈ tbCentres R₀ m, ∑ b ∈ tbCentres R₀ m,
        (⟪tbNormLp (vlasovMeasure f 0) m a, X (tbNormLp (vlasovMeasure f 0) m b)⟫_ℝ) ^ 2 =
        ∑ a, ∑ b, (⟪tbNormLp (vlasovMeasure f 0) m (tbCen R₀ m a),
          X (tbNormLp (vlasovMeasure f 0) m (tbCen R₀ m b))⟫_ℝ) ^ 2 := by
      rw [sum_tbCen R₀ m]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact sum_tbCen R₀ m _
    rw [L]
    unfold tubeMatrixSqSum matrixSqSum centredTestFamily
    exact hfrob X

end RieszChaos
