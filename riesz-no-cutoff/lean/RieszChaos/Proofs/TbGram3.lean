module

public import RieszChaos.Proofs.TbGram2

/-!
# The orthonormal family of `lemma_tubes` (brief Part B, `tb_family`)

For `m ≥ 1` the centres `c_i` of `tbCentres R₀ m` carry the normalised centred bumps
`ẽ_i = tbNormLp μ m c_i`, with Gram matrix `δ - w w` (`tb_normLp_inner`), `w_i = μ_i/√d_i`,
`∑ w_i² ≤ 1 - c₀`. The explicit family `φ_a = ∑_c Φ_ac (√d_c)⁻¹ [h_c - μ_c]`, with
`Φ = 1 + κ w wᵀ`, is orthonormal (`tb_gram_abstract`), has `C_b^j` norms `≤ C_j m^{3+j}`
(row sums of `|Φ_ac|/√d_c` bounded, `tubeCbNorm_linCombFun_le`), and the Frobenius
comparison `∑ ⟪ẽ_a, X ẽ_b⟫² ≤ ∑ ⟪φ_a, X φ_b⟫²` holds for every bounded `X`.

Main result: `tb_family`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- A `C_b^j` bound in `ENNReal` gives the real pointwise bounds. -/
lemma tb_isCbBound_of_tubeCbNorm {j : ℕ} {φ : Phase → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hsm : ContDiff ℝ (⊤ : ℕ∞) φ) (h : tubeCbNorm j φ ≤ ENNReal.ofReal B) :
    IsCbBound j φ B := by
  refine ⟨hsm, ?_⟩
  intro k hk z
  have h1 : ENNReal.ofReal ‖iteratedFDeriv ℝ k φ z‖ ≤ ENNReal.ofReal B := by
    refine le_trans ?_ h
    unfold tubeCbNorm
    exact le_iSup_of_le (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (j + 1))
      (le_iSup (fun z => ENNReal.ofReal ‖iteratedFDeriv ℝ k φ z‖) z)
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h1

/-- Scalar bounds on the coefficient `κ` when `s ≤ 1 - c₀`. -/
lemma tb_kap_bounds {s c₀ : ℝ} (hc : 0 < c₀) (hs0 : 0 ≤ s) (hs : s ≤ 1 - c₀) :
    0 ≤ tbKap s ∧ tbKap s ≤ 1 / c₀ := by
  have hr2 : tbR s ^ 2 = 1 - s := tbR_sq (by linarith)
  have hr0 : 0 ≤ tbR s := Real.sqrt_nonneg _
  have hrc : c₀ ≤ tbR s * (1 + tbR s) := by nlinarith
  have hpos : 0 < tbR s * (1 + tbR s) := lt_of_lt_of_le hc hrc
  unfold tbKap
  refine ⟨by positivity, ?_⟩
  exact one_div_le_one_div_of_le hc hrc

/-- Row sums of the coefficient matrix: `∑_c |Φ_ac| ≤ 1 + κ β (n β)` when `|w_c| ≤ β`. -/
lemma tb_row_abs_le {n : ℕ} (w : Fin n → ℝ) (a : Fin n) {κ β N : ℝ}
    (hκ0 : 0 ≤ κ) (hκ : κ = tbKap (∑ c, w c ^ 2)) (hβ : 0 ≤ β) (hw : ∀ c, |w c| ≤ β)
    (hN : (n : ℝ) ≤ N) (hN0 : 0 ≤ N) :
    ∑ c, |tbPhi w a c| ≤ 1 + κ * β * (N * β) := by
  have hterm : ∀ c, |tbPhi w a c| ≤ (if a = c then 1 else 0) + κ * (|w a| * |w c|) := by
    intro c
    unfold tbPhi
    rw [← hκ]
    calc |(if a = c then (1:ℝ) else 0) + κ * w a * w c|
        ≤ |(if a = c then (1:ℝ) else 0)| + |κ * w a * w c| := abs_add_le _ _
      _ = (if a = c then 1 else 0) + κ * (|w a| * |w c|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hκ0]
          split_ifs <;> simp [abs_of_nonneg, mul_assoc]
  have hsum1 : ∑ c, (if a = c then (1:ℝ) else 0) = 1 := by simp
  have hsum2 : ∑ c, |w c| ≤ n * β := by
    have := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hw c)
    simpa using this
  have haw : |w a| ≤ β := hw a
  calc ∑ c, |tbPhi w a c| ≤ ∑ c, ((if a = c then (1:ℝ) else 0) + κ * (|w a| * |w c|)) :=
        Finset.sum_le_sum (fun c _ => hterm c)
    _ = 1 + κ * |w a| * ∑ c, |w c| := by
        rw [Finset.sum_add_distrib, hsum1]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun c _ => by ring)
    _ ≤ 1 + κ * β * (N * β) := by
        have h1 : κ * |w a| ≤ κ * β := mul_le_mul_of_nonneg_left haw hκ0
        have h2 : ∑ c, |w c| ≤ N * β := le_trans hsum2 (mul_le_mul_of_nonneg_right hN hβ)
        have h3 : 0 ≤ ∑ c, |w c| := Finset.sum_nonneg (fun c _ => abs_nonneg _)
        have h4 : κ * |w a| * ∑ c, |w c| ≤ κ * β * (N * β) := by
          apply mul_le_mul h1 h2 h3 (mul_nonneg hκ0 hβ)
        linarith

/-- A phase point of prescribed norm `t ≥ 0`. -/
lemma tb_far_point {t : ℝ} (ht : 0 ≤ t) : ∃ p : Phase, ‖p‖ = t :=
  ⟨(EuclideanSpace.single 0 t, 0), by
    simp [Prod.norm_def, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg ht, max_eq_left ht]⟩

/-- Sum of the squared rank-one data: `∑ w_i² ≤ 1 - c₀` with `c₀ = ν(far ball) > 0`. -/
lemma tb_sum_w_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {m : ℕ} (hm : 1 ≤ m) {lo : ℝ} (hlo : 0 < lo)
    (hdens : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 7), lo ≤ f 0 q)
    (hpos : ∀ i : Fin (Fintype.card {x // x ∈ tbCentres R₀ m}),
      0 < tbDen (vlasovMeasure f 0) m (tbCen R₀ m i)) :
    ∑ i, tbW' (vlasovMeasure f 0) m (tbCen R₀ m i) ^ 2 ≤
      1 - lo * ((1 / 2 : ℝ) ^ 3 * tbW) ^ 2 := by
  have hm0 : 0 < m := hm
  obtain ⟨p, hp⟩ := tb_far_point (t := 2 * R₀ + 13 / 2) (by linarith)
  set B := closedBall p (1 / 2 : ℝ) with hB
  set ρ : ℝ := 1 / (2 * (m : ℝ)) with hρ
  set U : Set Phase := ⋃ i ∈ (Finset.univ : Finset (Fin (Fintype.card {x // x ∈ tbCentres R₀ m}))),
    ball (tbCen R₀ m i) ρ with hU
  have hBsub : B ⊆ closedBall (0 : Phase) (2 * R₀ + 7) := by
    intro q hq
    rw [hB, mem_closedBall] at hq
    rw [mem_closedBall_zero_iff]
    have := norm_le_insert' q p
    linarith [dist_eq_norm q p]
  have hUsub : U ⊆ closedBall (0 : Phase) (2 * R₀ + 5) := by
    intro q hq
    rw [hU, mem_iUnion₂] at hq
    obtain ⟨i, _, hi⟩ := hq
    exact tb_ball_subset_box hR₀ hm (tbCen_mem R₀ m i) hi
  have hdisj : Disjoint U B := by
    rw [Set.disjoint_left]
    intro q hqU hqB
    have h1 := hUsub hqU
    rw [mem_closedBall_zero_iff] at h1
    rw [hB, mem_closedBall, dist_eq_norm] at hqB
    have h2 := norm_sub_norm_le p q
    rw [norm_sub_rev] at h2
    linarith
  have hpd : (↑(Finset.univ : Finset (Fin (Fintype.card {x // x ∈ tbCentres R₀ m}))) :
      Set (Fin (Fintype.card {x // x ∈ tbCentres R₀ m}))).PairwiseDisjoint
      (fun i => ball (tbCen R₀ m i) ρ) := by
    intro i _ j _ hij
    show Disjoint (ball (tbCen R₀ m i) ρ) (ball (tbCen R₀ m j) ρ)
    apply ball_disjoint_ball
    have hsep := tb_centres_sep hm0 (tbCen_mem R₀ m i) (tbCen_mem R₀ m j)
      (fun e => hij (tbCen_injective R₀ m e))
    have e2 : ρ + ρ = 1 / (m : ℝ) := by
      rw [hρ]; have : (m : ℝ) ≠ 0 := by positivity
      field_simp; ring
    linarith
  have hsumU : (vlasovMeasure f 0).real U =
      ∑ i, (vlasovMeasure f 0).real (ball (tbCen R₀ m i) ρ) := by
    rw [hU, measureReal_biUnion_finset hpd (fun i _ => measurableSet_ball)]
  have hsplit : (vlasovMeasure f 0).real (U ∪ B) =
      (vlasovMeasure f 0).real U + (vlasovMeasure f 0).real B :=
    measureReal_union hdisj measurableSet_closedBall (measure_ne_top _ _) (measure_ne_top _ _)
  have htot : (vlasovMeasure f 0).real (U ∪ B) ≤ 1 := by
    have := measureReal_mono (μ := vlasovMeasure f 0) (Set.subset_univ (U ∪ B))
    simpa using this
  have hBlow : lo * ((1 / 2 : ℝ) ^ 3 * tbW) ^ 2 ≤ (vlasovMeasure f 0).real B :=
    tb_real_cube_ge hlo.le hdens (by norm_num) hBsub
  have hterm : ∀ i, tbW' (vlasovMeasure f 0) m (tbCen R₀ m i) ^ 2 ≤
      (vlasovMeasure f 0).real (ball (tbCen R₀ m i) ρ) :=
    fun i => tb_w_sq_le (vlasovMeasure f 0) hm0 (tbCen R₀ m i) (hpos i)
  calc ∑ i, tbW' (vlasovMeasure f 0) m (tbCen R₀ m i) ^ 2
      ≤ ∑ i, (vlasovMeasure f 0).real (ball (tbCen R₀ m i) ρ) :=
        Finset.sum_le_sum (fun i _ => hterm i)
    _ = (vlasovMeasure f 0).real U := hsumU.symm
    _ ≤ 1 - lo * ((1 / 2 : ℝ) ^ 3 * tbW) ^ 2 := by linarith

end RieszChaos
