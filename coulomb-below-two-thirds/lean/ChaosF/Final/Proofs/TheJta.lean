module

public import ChaosF.Final.Proofs.TheSco7

/-! # Time cutoff of the joint time derivative of `E` (job U4d, lemma L1)

`tjt_cut`: a globally `C^4` field `G : ℝ × Pos → Pos` with bounded derivatives of order `≤ 4`, equal to `∂_s E(s, x)`
for `s ∈ [-1/2, 3/2]`.  `G(s,x) = χ(s) • ∂_s E(s,x)` with a bump `χ` (`1` on `[-1/2, 3/2]`, support in `[-3/4, 7/4]`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- The bump `χ` on `ℝ`: `1` on `[-1/2, 3/2]`, support `[-3/4, 7/4]`. -/
noncomputable def tjt_chi : ContDiffBump (1 / 2 : ℝ) :=
  { rIn := 1, rOut := 5 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

/-- The time cutoff `G(s,x) = χ(s) • D_s E(s, x)` (`D_s E` the partial derivative in the joint variable). -/
noncomputable def tjt_G (f : ℝ → Phase → ℝ) : ℝ × Pos → Pos :=
  fun p => tjt_chi p.1 • fderiv ℝ (fun q : ℝ × Pos => E f q.1 q.2) p (1, 0)

theorem tjt_chi_one {s : ℝ} (hs : s ∈ Icc (-1 / 2 : ℝ) (3 / 2)) : tjt_chi s = 1 := by
  apply tjt_chi.one_of_mem_closedBall
  show s ∈ Metric.closedBall (1 / 2 : ℝ) 1
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith [hs.1, hs.2]

theorem tjt_chi_zero {s : ℝ} (hs : s ∉ Icc (-3 / 4 : ℝ) (7 / 4)) : tjt_chi s = 0 := by
  apply tjt_chi.zero_of_le_dist
  show (5 / 4 : ℝ) ≤ dist s (1 / 2)
  rw [Real.dist_eq]
  rcases lt_or_ge s (-3 / 4) with h | h
  · rw [abs_of_neg (by linarith)]
    linarith
  · have h' : 7 / 4 < s := by
      by_contra h'
      exact hs ⟨h, not_lt.1 h'⟩
    rw [abs_of_pos (by linarith)]
    linarith

theorem tjt_G_zero_nhds (f : ℝ → Phase → ℝ) {p : ℝ × Pos} (hp : p.1 ∉ Icc (-3 / 4 : ℝ) (7 / 4)) :
    tjt_G f =ᶠ[𝓝 p] fun _ => (0 : Pos) := by
  have hev : ∀ᶠ q in 𝓝 p, q.1 ∉ Icc (-3 / 4 : ℝ) (7 / 4) :=
    (continuous_fst.tendsto p).eventually (isClosed_Icc.isOpen_compl.mem_nhds hp)
  filter_upwards [hev] with q hq
  simp [tjt_G, tjt_chi_zero hq]

theorem tjt_G_contDiffAt (f : ℝ → Phase → ℝ)
    (hEC : ContDiffOn ℝ 5 (fun q : ℝ × Pos => E f q.1 q.2) (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)))
    (p : ℝ × Pos) : ContDiffAt ℝ 4 (tjt_G f) p := by
  by_cases hp : p.1 ∈ Icc (-3 / 4 : ℝ) (7 / 4)
  · have hUo : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) := isOpen_Ioo.prod isOpen_univ
    have hmem : Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos) ∈ 𝓝 p :=
      hUo.mem_nhds ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, mem_univ _⟩
    have h4 : ContDiffOn ℝ 4 (fun q : ℝ × Pos => fderiv ℝ (fun q : ℝ × Pos => E f q.1 q.2) q)
        (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) :=
      hEC.fderiv_of_isOpen hUo (by norm_num)
    have hD : ContDiffAt ℝ 4 (fun q : ℝ × Pos => fderiv ℝ (fun q : ℝ × Pos => E f q.1 q.2) q (1, 0)) p :=
      (h4.contDiffAt hmem).clm_apply contDiffAt_const
    exact ((tjt_chi.contDiff.comp contDiff_fst).contDiffAt).smul hD
  · exact contDiffAt_const.congr_of_eventuallyEq (tjt_G_zero_nhds f hp)

/-- Uniform bounds of the derivatives of the bump composed with the first projection, orders `≤ 4`. -/
theorem tjt_chi_deriv (i : ℕ) (hi : i ≤ 4) :
    ∃ K : ℝ, ∀ p : ℝ × Pos, ‖iteratedFDeriv ℝ i (fun q : ℝ × Pos => tjt_chi q.1) p‖ ≤ K := by
  have hc : Continuous (iteratedFDeriv ℝ i tjt_chi) :=
    tjt_chi.contDiff.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)
  obtain ⟨K0, hK0⟩ := hc.bounded_above_of_compact_support (tjt_chi.hasCompactSupport.iteratedFDeriv i)
  refine ⟨K0, fun p => ?_⟩
  have h := ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.fst ℝ ℝ Pos)
    (f := tjt_chi) (tjt_chi.contDiff (n := 4)) p (i := i) (by exact_mod_cast hi)
  have h2 : iteratedFDeriv ℝ i (fun q : ℝ × Pos => tjt_chi q.1) p =
      iteratedFDeriv ℝ i (tjt_chi ∘ ContinuousLinearMap.fst ℝ ℝ Pos) p := rfl
  rw [h2, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _ : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ Pos‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ Pos)
  have hK := hK0 (ContinuousLinearMap.fst ℝ ℝ Pos p)
  calc ‖iteratedFDeriv ℝ i tjt_chi (ContinuousLinearMap.fst ℝ ℝ Pos p)‖ *
        ∏ _ : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ Pos‖
      ≤ K0 * 1 := mul_le_mul hK hprod (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
        ((norm_nonneg _).trans hK)
    _ = K0 := mul_one K0

/-- Bounds of the derivatives of `q ↦ ∂_s E(q)`, at points of the time window `[-3/4, 7/4]`. -/
theorem tjt_D_norm (f : ℝ → Phase → ℝ)
    (hEC : ContDiffOn ℝ 5 (fun q : ℝ × Pos => E f q.1 q.2) (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)))
    {p : ℝ × Pos} (hp : p ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) {k : ℕ} (hk : k ≤ 4) {CE : ℝ}
    (hCE : ∀ j ≤ 5, ‖iteratedFDeriv ℝ j (fun q : ℝ × Pos => E f q.1 q.2) p‖ ≤ CE) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × Pos => fderiv ℝ (fun q : ℝ × Pos => E f q.1 q.2) q (1, 0)) p‖ ≤ CE := by
  have hUo : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) := isOpen_Ioo.prod isOpen_univ
  have h4 : ContDiffAt ℝ 4 (fun q : ℝ × Pos => fderiv ℝ (fun q : ℝ × Pos => E f q.1 q.2) q) p :=
    (hEC.fderiv_of_isOpen hUo (by norm_num)).contDiffAt (hUo.mem_nhds hp)
  have h := norm_iteratedFDeriv_clm_apply_const (c := ((1 : ℝ), (0 : Pos))) h4 (n := k)
    (by exact_mod_cast hk)
  rw [norm_iteratedFDeriv_fderiv] at h
  have hn1 : ‖((1 : ℝ), (0 : Pos))‖ ≤ 1 := by simp
  calc _ ≤ ‖((1 : ℝ), (0 : Pos))‖ * ‖iteratedFDeriv ℝ (k + 1) (fun q : ℝ × Pos => E f q.1 q.2) p‖ := h
    _ ≤ 1 * CE := mul_le_mul hn1 (hCE (k + 1) (by omega)) (norm_nonneg _) zero_le_one
    _ = CE := one_mul CE

/-- The derivatives of the time cutoff `G` are bounded, of orders `≤ 4`, uniformly on `ℝ × Pos`. -/
theorem tjt_G_bound (f : ℝ → Phase → ℝ) (hJB : JointB 5 (fun t x => E f t x)) :
    ∃ B : ℝ, ∀ j ≤ 4, ∀ p : ℝ × Pos, ‖iteratedFDeriv ℝ j (tjt_G f) p‖ ≤ B := by
  obtain ⟨CE0, hCE0⟩ := hJB.2 (-3 / 4) (7 / 4) (by norm_num) (by norm_num)
  have hEC := hJB.1
  have hχ : ∀ i : ℕ, i ≤ 4 → ∃ K : ℝ, ∀ p : ℝ × Pos, ‖iteratedFDeriv ℝ i (fun q : ℝ × Pos => tjt_chi q.1) p‖ ≤ K :=
    fun i hi => tjt_chi_deriv i hi
  choose! Kχ hKχ using hχ
  set S : ℝ := ∑ i ∈ Finset.range 5, |Kχ i| with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hSi : ∀ i : ℕ, i ≤ 4 → |Kχ i| ≤ S := fun i hi =>
    Finset.single_le_sum (f := fun i => |Kχ i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega : i < 5))
  have hUo : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) := isOpen_Ioo.prod isOpen_univ
  refine ⟨16 * S * |CE0|, fun j hj p => ?_⟩
  have hB0 : 0 ≤ 16 * S * |CE0| := mul_nonneg (mul_nonneg (by norm_num) hS0) (abs_nonneg _)
  by_cases hp : p.1 ∈ Icc (-3 / 4 : ℝ) (7 / 4)
  · have hpU : p ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos) :=
      ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, mem_univ _⟩
    have hf : ContDiffOn ℝ 4 (fun q : ℝ × Pos => tjt_chi q.1)
        (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) :=
      (tjt_chi.contDiff.comp contDiff_fst).contDiffOn
    have h4 : ContDiffOn ℝ 4 (fun q : ℝ × Pos => fderiv ℝ (fun q : ℝ × Pos => E f q.1 q.2) q)
        (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) :=
      hEC.fderiv_of_isOpen hUo (by norm_num)
    have hg : ContDiffOn ℝ 4 (fun q : ℝ × Pos => fderiv ℝ (fun q : ℝ × Pos => E f q.1 q.2) q (1, 0))
        (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) :=
      h4.clm_apply contDiffOn_const
    have hCE : ∀ i ≤ 5, ‖iteratedFDeriv ℝ i (fun q : ℝ × Pos => E f q.1 q.2) p‖ ≤ |CE0| := fun i hi =>
      (hCE0 i hi p.1 hp (p.2)).trans (le_abs_self _)
    have hGp : iteratedFDeriv ℝ j (tjt_G f) p =
        iteratedFDerivWithin ℝ j (tjt_G f) (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) p :=
      (iteratedFDerivWithin_of_isOpen j hUo hpU).symm
    rw [hGp]
    refine (norm_iteratedFDerivWithin_smul_le hf hg hUo.uniqueDiffOn hpU (n := j)
      (by exact_mod_cast hj)).trans ?_
    have hterm : ∀ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun q : ℝ × Pos => tjt_chi q.1)
            (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) p‖ *
          ‖iteratedFDerivWithin ℝ (j - i) (fun q : ℝ × Pos => fderiv ℝ (fun q : ℝ × Pos => E f q.1 q.2) q (1, 0))
            (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) p‖ ≤ (j.choose i : ℝ) * S * |CE0| := by
      intro i hi
      have hi4 : i ≤ 4 := by
        rw [Finset.mem_range] at hi
        omega
      rw [iteratedFDerivWithin_of_isOpen i hUo hpU, iteratedFDerivWithin_of_isOpen (j - i) hUo hpU]
      have ha : ‖iteratedFDeriv ℝ i (fun q : ℝ × Pos => tjt_chi q.1) p‖ ≤ S :=
        (hKχ i hi4 p).trans ((le_abs_self _).trans (hSi i hi4))
      have hb := tjt_D_norm f hEC hpU (k := j - i) (by omega) (CE := |CE0|)
        (fun l hl => hCE l hl)
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) hb (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hS0)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    rw [hsum]
    have h16 : (2 : ℝ) ^ j ≤ 16 := by
      interval_cases j <;> norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16 hS0) (abs_nonneg _)
  · have hz := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) (tjt_G_zero_nhds f hp) j).eq_of_nhds
    rw [hz]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simpa using hB0
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simpa using hB0

/-- L1: time cutoff of `∂_s E`. -/
theorem tjt_cut {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ) :
    ∃ G : ℝ × Pos → Pos, ContDiff ℝ 4 G ∧ (∃ B : ℝ, ∀ j ≤ 4, ∀ p : ℝ × Pos, ‖iteratedFDeriv ℝ j G p‖ ≤ B) ∧
      ∀ s ∈ Icc (-1 / 2 : ℝ) (3 / 2), ∀ x : Pos, G (s, x) = deriv (fun r => E f r x) s := by
  obtain ⟨c, hc, hJ⟩ := the_joint hS 5 (by norm_num)
  have hJB := ex_joint_field hc hJ
  refine ⟨tjt_G f, contDiff_iff_contDiffAt.2 (tjt_G_contDiffAt f hJB.1), tjt_G_bound f hJB, ?_⟩
  intro s hs x
  have hr : s ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simp only [tjt_G]
  rw [tjt_chi_one hs, one_smul, tsc_dE hS hr x]

end ChaosF.Proofs
