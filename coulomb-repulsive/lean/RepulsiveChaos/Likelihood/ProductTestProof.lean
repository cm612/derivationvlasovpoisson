module

public import RepulsiveChaos.Likelihood.ShellProof
public import RepulsiveChaos.Setting.Basic
public import RepulsiveChaos.Infra.Product
public import CoulombCutoff.Infra.Potential.Schur

/-!
# Product test: dyadic shell decomposition (T1)

A kernel `g x • core x`, with `g` radial, `|g| ≤ 1`, supported in `‖x‖ < 2τ`, and
`core` odd with `‖core x‖ ≤ ‖x‖⁻²` and `‖core x‖ ≤ ε⁻²`, is a finite sum of pieces.
Piece `j` has radius `r_j = 2^j ε / 4`, is odd and continuous, is bounded by `1/r_j²`,
and vanishes for `8 r_j < ‖x‖`.
-/

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set Finset

/-- Mirror of `RadialCutoff` (defined in `Average.lean`, which imports this file). -/
structure PCRadial (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  range : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1
  inner : ∀ r ≤ 1, χ r = 1
  outer : ∀ r ≥ 2, χ r = 0

/-- Dyadic cutoff at scale `2^j ε`. -/
noncomputable def pcCut (χ : ℝ → ℝ) (ε : ℝ) (j : ℕ) (x : Pos) : ℝ :=
  χ (‖x‖ / (2 ^ j * ε))

/-- Consecutive difference of the dyadic cutoffs (`j = 0` gives the ball cutoff). -/
noncomputable def pcW (χ : ℝ → ℝ) (ε : ℝ) (j : ℕ) (x : Pos) : ℝ :=
  pcCut χ ε j x - (if j = 0 then 0 else pcCut χ ε (j - 1) x)

/-- The `j`-th piece of `g · core`. -/
noncomputable def pcPiece (χ : ℝ → ℝ) (ε : ℝ) (g : Pos → ℝ) (core : Pos → Pos) (j : ℕ)
    (x : Pos) : Pos :=
  (pcW χ ε j x * g x) • core x

/-- Radius of piece `j`. -/
noncomputable def pcRad (ε : ℝ) (j : ℕ) : ℝ := 2 ^ j * ε / 4

theorem pcCut_continuous {χ : ℝ → ℝ} (hχ : PCRadial χ) (ε : ℝ) (j : ℕ) :
    Continuous (pcCut χ ε j) :=
  hχ.smooth.continuous.comp (continuous_norm.div_const _)

theorem pcCut_range {χ : ℝ → ℝ} (hχ : PCRadial χ) (ε : ℝ) (j : ℕ) (x : Pos) :
    0 ≤ pcCut χ ε j x ∧ pcCut χ ε j x ≤ 1 :=
  hχ.range _

theorem pcCut_eq_one {χ : ℝ → ℝ} (hχ : PCRadial χ) {ε : ℝ} (hε : 0 < ε) (j : ℕ)
    {x : Pos} (hx : ‖x‖ ≤ 2 ^ j * ε) : pcCut χ ε j x = 1 := by
  unfold pcCut
  apply hχ.inner
  rw [div_le_one (by positivity)]
  exact hx

theorem pcCut_eq_zero {χ : ℝ → ℝ} (hχ : PCRadial χ) {ε : ℝ} (hε : 0 < ε) (j : ℕ)
    {x : Pos} (hx : 2 ^ (j + 1) * ε ≤ ‖x‖) : pcCut χ ε j x = 0 := by
  unfold pcCut
  apply hχ.outer
  rw [ge_iff_le, le_div_iff₀ (by positivity)]
  have e : (2:ℝ) ^ (j + 1) * ε = 2 * (2 ^ j * ε) := by ring
  rw [e] at hx
  linarith

/-- The consecutive differences telescope to the last cutoff. -/
theorem pcW_telescope (χ : ℝ → ℝ) (ε : ℝ) (x : Pos) (n : ℕ) :
    ∑ j ∈ range (n + 1), pcW χ ε j x = pcCut χ ε n x := by
  induction n with
  | zero => simp [pcW]
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp [pcW]

theorem pcW_abs_le {χ : ℝ → ℝ} (hχ : PCRadial χ) (ε : ℝ) (j : ℕ) (x : Pos) :
    |pcW χ ε j x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := pcCut_range hχ ε j x
  unfold pcW
  split_ifs with hj
  · rw [sub_zero, abs_le]
    constructor <;> linarith
  · obtain ⟨h3, h4⟩ := pcCut_range hχ ε (j - 1) x
    rw [abs_le]
    constructor <;> linarith

/-- The consecutive difference vanishes below radius `2^(k)ε` for `j = k + 1`. -/
theorem pcW_zero_small {χ : ℝ → ℝ} (hχ : PCRadial χ) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    {x : Pos} (hx : ‖x‖ ≤ 2 ^ k * ε) : pcW χ ε (k + 1) x = 0 := by
  unfold pcW
  rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
  have h1 : pcCut χ ε (k + 1) x = 1 := pcCut_eq_one hχ hε (k + 1) (by
    have : (0:ℝ) ≤ 2 ^ k * ε := by positivity
    rw [pow_succ]; nlinarith)
  have h2 : pcCut χ ε k x = 1 := pcCut_eq_one hχ hε k hx
  rw [h1, h2, sub_self]

/-- The consecutive difference vanishes beyond `2^(j+1) ε`. -/
theorem pcW_zero_large {χ : ℝ → ℝ} (hχ : PCRadial χ) {ε : ℝ} (hε : 0 < ε) (j : ℕ)
    {x : Pos} (hx : 2 ^ (j + 1) * ε ≤ ‖x‖) : pcW χ ε j x = 0 := by
  unfold pcW
  rcases j with _ | k
  · simp only [if_true, sub_zero]
    exact pcCut_eq_zero hχ hε 0 (by simpa using hx)
  · rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    have e1 : (2:ℝ) ^ (k + 1 + 1) * ε = 2 * (2 ^ (k + 1) * ε) := by ring
    have hpos : (0:ℝ) ≤ 2 ^ (k + 1) * ε := by positivity
    have hk : (2:ℝ) ^ (k + 1) * ε ≤ ‖x‖ := by rw [e1] at hx; linarith
    rw [pcCut_eq_zero hχ hε (k + 1) hx, pcCut_eq_zero hχ hε k hk, sub_self]

/-- The pieces sum back to `g · core`. -/
theorem pc_decomp {χ : ℝ → ℝ} (hχ : PCRadial χ) {ε τ : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : 2 * τ ≤ 2 ^ M * ε) (g : Pos → ℝ) (hgs : ∀ x, 2 * τ ≤ ‖x‖ → g x = 0)
    (core : Pos → Pos) (x : Pos) :
    g x • core x = ∑ j ∈ range (M + 1), pcPiece χ ε g core j x := by
  have hsum : ∑ j ∈ range (M + 1), pcW χ ε j x * g x = g x := by
    rw [← sum_mul, pcW_telescope]
    by_cases hx : ‖x‖ < 2 * τ
    · rw [pcCut_eq_one hχ hε M (by linarith), one_mul]
    · rw [hgs x (not_lt.1 hx), mul_zero]
  unfold pcPiece
  rw [← sum_smul, hsum]

theorem pcPiece_continuous {χ : ℝ → ℝ} (hχ : PCRadial χ) {ε : ℝ} (g : Pos → ℝ)
    (hg : Continuous g) {core : Pos → Pos} (hcore : Continuous core) (j : ℕ) :
    Continuous (pcPiece χ ε g core j) := by
  have hW : Continuous (fun x => pcW χ ε j x) := by
    by_cases hj : j = 0
    · subst hj
      simp only [pcW, if_true, sub_zero]
      exact pcCut_continuous hχ ε 0
    · simp only [pcW, if_neg hj]
      exact (pcCut_continuous hχ ε j).sub (pcCut_continuous hχ ε (j - 1))
  unfold pcPiece
  exact (hW.mul hg).smul hcore

theorem pcPiece_odd {χ : ℝ → ℝ} (ε : ℝ) (g : Pos → ℝ) (hgr : ∀ x, g (-x) = g x)
    {core : Pos → Pos} (hco : ∀ x, core (-x) = -core x) (j : ℕ) (x : Pos) :
    pcPiece χ ε g core j (-x) = -pcPiece χ ε g core j x := by
  have hW : pcW χ ε j (-x) = pcW χ ε j x := by
    unfold pcW pcCut
    simp [norm_neg]
  unfold pcPiece
  rw [hW, hgr, hco, smul_neg]

theorem pcPiece_zero_large {χ : ℝ → ℝ} (hχ : PCRadial χ) {ε : ℝ} (hε : 0 < ε) (g : Pos → ℝ)
    (core : Pos → Pos) (j : ℕ) {x : Pos} (hx : 8 * pcRad ε j < ‖x‖) :
    pcPiece χ ε g core j x = 0 := by
  have e : 8 * pcRad ε j = 2 ^ (j + 1) * ε := by unfold pcRad; ring
  rw [e] at hx
  unfold pcPiece
  rw [pcW_zero_large hχ hε j hx.le, zero_mul, zero_smul]

theorem pcRad_pos {ε : ℝ} (hε : 0 < ε) (j : ℕ) : 0 < pcRad ε j := by
  unfold pcRad; positivity

/-- `‖core x‖ ≤ ‖x‖⁻²` for the regularised Coulomb force `coreForce`. -/
theorem pc_coreForce_inv_sq {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (x : Pos)
    (hx : x ≠ 0) : ‖coreForce ε σ x‖ ≤ 1 / ‖x‖ ^ 2 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  unfold coreForce
  rw [if_neg hx]
  split_ifs with h1
  · have e : ‖CoulombCutoff.coulombKernel 1 x‖ = 1 / ‖x‖ ^ 2 := by
      unfold CoulombCutoff.coulombKernel
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      field_simp
    rw [e]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hlt : ‖x‖ < ε := lt_of_not_ge h1
    have hs0 : 0 < ‖x‖ / ε := div_pos hn hε
    have hs1 : ‖x‖ / ε ≤ 1 := (div_le_one hε).2 hlt.le
    have hexp : (‖x‖ / ε) ^ (-σ) ≤ (‖x‖ / ε) ^ (-3:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
    have hkey : ε ^ (-3:ℝ) * (‖x‖ / ε) ^ (-3:ℝ) * ‖x‖ = 1 / ‖x‖ ^ 2 := by
      rw [show (-3:ℝ) = ((-3:ℤ):ℝ) by norm_num]
      simp only [Real.rpow_intCast]
      field_simp
    calc ε ^ (-3:ℝ) * (‖x‖ / ε) ^ (-σ) * ‖x‖
        ≤ ε ^ (-3:ℝ) * (‖x‖ / ε) ^ (-3:ℝ) * ‖x‖ := by
          apply mul_le_mul_of_nonneg_right _ hn.le
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1 / ‖x‖ ^ 2 := hkey

theorem pcPiece_bound {χ : ℝ → ℝ} (hχ : PCRadial χ) {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hσ' : σ < 1) (g : Pos → ℝ) (hgb : ∀ x, |g x| ≤ 1) (core : Pos → Pos)
    (hce : ∀ x, ‖core x‖ ≤ 1 / ε ^ 2) (hci : ∀ x, x ≠ 0 → ‖core x‖ ≤ 1 / ‖x‖ ^ 2) (j : ℕ)
    (x : Pos) : ‖pcPiece χ ε g core j x‖ ≤ 1 / (pcRad ε j) ^ 2 := by
  unfold pcPiece
  rw [norm_smul, Real.norm_eq_abs]
  have hA : |pcW χ ε j x * g x| ≤ 1 := by
    rw [abs_mul]
    have h1 := pcW_abs_le hχ ε j x
    have h2 := hgb x
    nlinarith [abs_nonneg (pcW χ ε j x), abs_nonneg (g x)]
  have hc := norm_nonneg (core x)
  by_cases ha : pcW χ ε j x * g x = 0
  · rw [ha, abs_zero, zero_mul]
    positivity
  have hcb : ‖core x‖ ≤ 1 / (pcRad ε j) ^ 2 := by
    rcases j with _ | k
    · have h0 : (pcRad ε 0) ^ 2 ≤ ε ^ 2 := by
        unfold pcRad
        norm_num
        nlinarith [sq_nonneg ε]
      exact (hce x).trans (one_div_le_one_div_of_le (pow_pos (pcRad_pos hε 0) 2) h0)
    · have hW : pcW χ ε (k + 1) x ≠ 0 := fun h => ha (by rw [h, zero_mul])
      have hlt : 2 ^ k * ε < ‖x‖ := by
        by_contra hle
        push_neg at hle
        exact hW (pcW_zero_small hχ hε k hle)
      have hpos : 0 < 2 ^ k * ε := by positivity
      have hxne : x ≠ 0 := by
        intro h
        rw [h, norm_zero] at hlt
        linarith
      have h1 : ‖core x‖ ≤ 1 / ‖x‖ ^ 2 := hci x hxne
      have h2 : 1 / ‖x‖ ^ 2 ≤ 1 / (2 ^ k * ε) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hpos.le hlt.le 2)
      have h3 : 1 / (2 ^ k * ε) ^ 2 ≤ 1 / (pcRad ε (k + 1)) ^ 2 := by
        have e : pcRad ε (k + 1) = 2 ^ k * ε / 2 := by unfold pcRad; ring
        rw [e]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      exact h1.trans (h2.trans h3)
  calc |pcW χ ε j x * g x| * ‖core x‖ ≤ 1 * ‖core x‖ := mul_le_mul_of_nonneg_right hA hc
    _ = ‖core x‖ := one_mul _
    _ ≤ 1 / (pcRad ε j) ^ 2 := hcb

/-- T1: the dyadic decomposition of `g · core` into `M+1` pieces with the bounds needed by
`primitive_shell_bounds` (with `Cball = 8`, `CK = 1`). -/
theorem pc_split {χ : ℝ → ℝ} (hχ : PCRadial χ) {ε σ τ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hσ' : σ < 1) {M : ℕ} (hM : 2 * τ ≤ 2 ^ M * ε) (hM' : 2 ^ M * ε < 4 * τ)
    (g : Pos → ℝ) (hgc : Continuous g) (hgr : ∀ x, g (-x) = g x) (hgb : ∀ x, |g x| ≤ 1)
    (hgs : ∀ x, 2 * τ ≤ ‖x‖ → g x = 0) (core : Pos → Pos) (hcc : Continuous core)
    (hco : ∀ x, core (-x) = -core x) (hce : ∀ x, ‖core x‖ ≤ 1 / ε ^ 2)
    (hci : ∀ x, x ≠ 0 → ‖core x‖ ≤ 1 / ‖x‖ ^ 2) :
    ∃ P : ℕ → Pos → Pos, (∀ x, g x • core x = ∑ j ∈ range (M + 1), P j x) ∧
      ∀ j ∈ range (M + 1), Continuous (P j) ∧ (∀ x, P j (-x) = -P j x) ∧
        (∀ x, ‖P j x‖ ≤ 1 / (pcRad ε j) ^ 2) ∧ (∀ x, 8 * pcRad ε j < ‖x‖ → P j x = 0) ∧
        0 < pcRad ε j ∧ pcRad ε j < τ := by
  refine ⟨pcPiece χ ε g core, fun x => pc_decomp hχ hε hM g hgs core x, ?_⟩
  intro j hj
  have hjM : j ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hj)
  refine ⟨pcPiece_continuous hχ g hgc hcc j, fun x => pcPiece_odd ε g hgr hco j x,
    fun x => pcPiece_bound hχ hε hσ hσ' g hgb core hce hci j x,
    fun x hx => pcPiece_zero_large hχ hε g core j hx, pcRad_pos hε j, ?_⟩
  have h2j : (2:ℝ) ^ j ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hjM
  unfold pcRad
  nlinarith

/-! ### T2: linearity in the kernel -/

section Linearity

open MeasureTheory Set Finset

variable {μ : Measure Phase}

theorem pc_integrable_section_fst [IsProbabilityMeasure μ] {V : Phase → Phase → ℝ}
    (hV : Continuous (fun p : Phase × Phase => V p.1 p.2)) {M : ℝ} (hM : ∀ a b, |V a b| ≤ M)
    (b : Phase) : Integrable (fun a => V a b) μ :=
  Integrable.mono' (integrable_const M)
    ((hV.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hM a b)

theorem pc_integrable_section_snd [IsProbabilityMeasure μ] {V : Phase → Phase → ℝ}
    (hV : Continuous (fun p : Phase × Phase => V p.1 p.2)) {M : ℝ} (hM : ∀ a b, |V a b| ≤ M)
    (a : Phase) : Integrable (fun b => V a b) μ :=
  Integrable.mono' (integrable_const M)
    ((hV.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun b => by rw [Real.norm_eq_abs]; exact hM a b)

theorem pc_integral_bounded [IsProbabilityMeasure μ] {V : Phase → Phase → ℝ}
    (hV : Continuous (fun p : Phase × Phase => V p.1 p.2)) {M : ℝ} (hM : ∀ a b, |V a b| ≤ M)
    (a : Phase) : ∫ b, V a b ∂μ ≤ M ∧ -M ≤ ∫ b, V a b ∂μ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun b => V a b) (C := M)
    (ae_of_all _ fun b => by rw [Real.norm_eq_abs]; exact hM a b)
  simp only [probReal_univ, mul_one] at h
  have h' := abs_le.1 (by simpa [Real.norm_eq_abs] using h)
  exact ⟨h'.2, h'.1⟩

theorem pc_centreKernel_sum [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι)
    (U : ι → Phase → Phase → ℝ) (hU : ∀ j ∈ s, Continuous (fun p : Phase × Phase => U j p.1 p.2))
    (hUb : ∀ j ∈ s, ∃ M : ℝ, ∀ a b, |U j a b| ≤ M) (z z' : Phase) :
    centreKernel μ (fun a b => ∑ j ∈ s, U j a b) z z' =
      ∑ j ∈ s, centreKernel μ (U j) z z' := by
  classical
  choose! M hM using hUb
  have hfst : ∀ j ∈ s, Integrable (fun a => U j a z') μ := fun j hj =>
    pc_integrable_section_fst (hU j hj) (hM j hj) z'
  have hout : ∀ j ∈ s, Integrable (fun a => ∫ b, U j a b ∂μ) μ := by
    intro j hj
    have hmeas : AEStronglyMeasurable (fun a => ∫ b, U j a b ∂μ) μ :=
      ((hU j hj).stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
    refine Integrable.mono' (integrable_const (M j)) hmeas (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨(pc_integral_bounded (hU j hj) (hM j hj) a).2,
      (pc_integral_bounded (hU j hj) (hM j hj) a).1⟩
  have hinner : ∀ a, ∫ b, (∑ j ∈ s, U j a b) ∂μ = ∑ j ∈ s, ∫ b, U j a b ∂μ := fun a =>
    integral_finsetSum _ fun j hj => pc_integrable_section_snd (hU j hj) (hM j hj) a
  unfold centreKernel
  simp only [hinner]
  rw [integral_finsetSum _ fun j hj => hfst j hj, integral_finsetSum _ hout]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_apply]

end Linearity

/-- The centred score is additive in the kernel, for kernels that are finite sums of bounded
continuous pieces. -/
theorem pc_centredScore_sum {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) {S : Finset ℕ} {K : Pos → Pos} {P : ℕ → Pos → Pos}
    (hK : ∀ x, K x = ∑ j ∈ S, P j x) (hP : ∀ j ∈ S, Continuous (P j))
    (hPb : ∀ j ∈ S, ∃ M : ℝ, ∀ x, ‖P j x‖ ≤ M) (z z' : Phase) :
    centredScore f K s z z' = ∑ j ∈ S, centredScore f (P j) s z z' := by
  haveI : IsProbabilityMeasure (markLaw f s) := (markLaw_facts hf s hs).1
  have hC : 0 ≤ C := hf.C_pos.le
  have hpair : pairScore f K s = fun a b => ∑ j ∈ S, pairScore f (P j) s a b := by
    funext a b
    unfold pairScore
    rw [hK]
    simp only [inner_sum]
  unfold centredScore
  rw [hpair]
  apply pc_centreKernel_sum S (fun j a b => pairScore f (P j) s a b)
  · intro j hj
    exact tp_pairScore_continuous_phase (hP j hj) hf hs
  · intro j hj
    obtain ⟨Mj, hMj⟩ := hPb j hj
    refine ⟨2 * C * Mj, fun a b => ?_⟩
    unfold pairScore
    have ha := shell_score_norm_le hf hs a
    have hb := shell_score_norm_le hf hs b
    have hx : ‖score f s a - score f s b‖ ≤ 2 * C := by
      have := norm_sub_le (score f s a) (score f s b)
      linarith
    have hy : ‖P j (a.1 - b.1)‖ ≤ Mj := hMj _
    calc |inner ℝ (score f s a - score f s b) (P j (a.1 - b.1))|
        ≤ ‖score f s a - score f s b‖ * ‖P j (a.1 - b.1)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (2 * C) * Mj :=
          mul_le_mul hx hy (norm_nonneg _) (by linarith)
      _ = 2 * C * Mj := rfl

/-- The time integral of a weighted centred score is additive in the kernel. -/
theorem pc_time_integral_sum {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t τ : ℝ}
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    {S : Finset ℕ} {K : Pos → Pos} {P : ℕ → Pos → Pos}
    (hK : ∀ x, K x = ∑ j ∈ S, P j x) (hP : ∀ j ∈ S, Continuous (P j))
    (hPodd : ∀ j ∈ S, ∀ x, P j (-x) = -P j x)
    (hPb : ∀ j ∈ S, ∃ M : ℝ, ∀ x, ‖P j x‖ ≤ M) {w : ℝ → ℝ} (hw : Continuous w) (z z' : Phase) :
    ∫ u in Icc (0:ℝ) τ, w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z') =
      ∑ j ∈ S, ∫ u in Icc (0:ℝ) τ,
        w u * centredScore f (P j) (t + u) (φ (t + u) t z) (φ (t + u) t z') := by
  have hsW : ∀ u ∈ Icc (0:ℝ) τ, t + u ∈ paddedWindow T pad := fun u hu =>
    hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hpt : ∀ u ∈ Icc (0:ℝ) τ, w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z') =
      ∑ j ∈ S, w u * centredScore f (P j) (t + u) (φ (t + u) t z) (φ (t + u) t z') := by
    intro u hu
    rw [pc_centredScore_sum hf (hsW u hu) hK hP hPb, Finset.mul_sum]
  rw [setIntegral_congr_fun measurableSet_Icc hpt]
  have hc1 : ContinuousOn (fun u : ℝ => (t + u, φ (t + u) t z, φ (t + u) t z')) (Icc 0 τ) :=
    ContinuousOn.prodMk ((continuousOn_const.add continuousOn_id))
      (ContinuousOn.prodMk (shell_flow_cont hflow ht hcov z) (shell_flow_cont hflow ht hcov z'))
  have hmaps : MapsTo (fun u : ℝ => (t + u, φ (t + u) t z, φ (t + u) t z'))
      (Icc 0 τ) (paddedWindow T pad ×ˢ (univ ×ˢ univ)) :=
    fun u hu => ⟨hsW u hu, Set.mem_univ _, Set.mem_univ _⟩
  have hint : ∀ j ∈ S, IntegrableOn (fun u : ℝ => w u *
      centredScore f (P j) (t + u) (φ (t + u) t z) (φ (t + u) t z')) (Icc 0 τ) := by
    intro j hj
    obtain ⟨M, hM⟩ := hPb j hj
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hJ := tp_centredScore_jointCont hf (hP j hj) (hPodd j hj) (M := M) hM hM0
    have hcont : ContinuousOn (fun u : ℝ => centredScore f (P j) (t + u)
        (φ (t + u) t z) (φ (t + u) t z')) (Icc 0 τ) :=
      ContinuousOn.comp (g := fun q : ℝ × Phase × Phase => centredScore f (P j) q.1 q.2.1 q.2.2)
        (f := fun u : ℝ => (t + u, φ (t + u) t z, φ (t + u) t z')) hJ hc1 hmaps
    exact (hw.continuousOn.mul hcont).integrableOn_Icc
  rw [integral_finsetSum S hint]

/-! ### T3 (part 1): mean-zero of the weighted time integral against the product law -/

section Centring

open MeasureTheory Set Finset

theorem pc_shellFc_bound {T pad C c Cball CK r τ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKodd : ∀ x, K (-x) = -K x) (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2)
    (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} {t : ℝ} (hcl : ∀ u : ℝ, t + tpClamp τ u ∈ paddedWindow T pad)
    (z : Phase) (q : Phase × ℝ) :
    ‖shellFc f K φ t τ z q‖ ≤
      2 * C * (1 + Cball) * (CK / r ^ 2) * 1 + 3 * shellD C c Cball CK r := by
  have h := shell_centred_pt hf hb hr hCK hKodd hKb hKs (hcl q.2)
    (φ (t + tpClamp τ q.2) t z) (φ (t + tpClamp τ q.2) t q.1)
  have hK0 : 0 ≤ 2 * C * (1 + Cball) * (CK / r ^ 2) := by
    have hC : 0 ≤ C := hf.C_pos.le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (by linarith))
      (div_nonneg hCK (sq_nonneg r))
  have hite : (if ‖(φ (t + tpClamp τ q.2) t z).1 - (φ (t + tpClamp τ q.2) t q.1).1‖ ≤ Cball * r
      then min 1 (r + ‖(φ (t + tpClamp τ q.2) t z).2 - (φ (t + tpClamp τ q.2) t q.1).2‖)
      else 0) ≤ 1 := by
    split_ifs
    · exact min_le_left _ _
    · exact zero_le_one
  unfold shellFc
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_left hite hK0
  linarith

/-- The clamped, weighted kernel is jointly continuous and bounded. -/
theorem pc_wshellFc_props {T pad C c Cball CK r τ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t : ℝ} (hτ : 0 < τ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    {w : ℝ → ℝ} (hw : Continuous w) (z : Phase) :
    Continuous (fun q : Phase × ℝ => w (tpClamp τ q.2) * shellFc f K φ t τ z q) ∧
    ∃ Bd : ℝ, ∀ q : Phase × ℝ, |w (tpClamp τ q.2) * shellFc f K φ t τ z q| ≤ Bd := by
  have hcl : ∀ u : ℝ, t + tpClamp τ u ∈ paddedWindow T pad := fun u =>
    hcov ⟨by linarith [(tpClamp_mem hτ.le u).1], by linarith [(tpClamp_mem hτ.le u).2]⟩
  have hM0 : 0 ≤ CK / r ^ 2 := div_nonneg hCK (sq_nonneg r)
  have hcont : Continuous (fun q : Phase × ℝ => w (tpClamp τ q.2)) :=
    hw.comp ((tpClamp_continuous τ).comp continuous_snd)
  refine ⟨hcont.mul (shellFc_continuous hf hKc hKodd hKb hM0 hflow hτ ht hcov z), ?_⟩
  obtain ⟨Bw, hBw⟩ := (isCompact_Icc (a := (0:ℝ)) (b := τ)).exists_bound_of_continuousOn
    hw.continuousOn
  refine ⟨|Bw| * (2 * C * (1 + Cball) * (CK / r ^ 2) * 1 + 3 * shellD C c Cball CK r),
    fun q => ?_⟩
  have hclamp : tpClamp τ q.2 ∈ Icc (0:ℝ) τ := tpClamp_mem hτ.le q.2
  have hw1 : |w (tpClamp τ q.2)| ≤ |Bw| := by
    have h := hBw _ hclamp
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_abs_self Bw)
  have hs1 := pc_shellFc_bound (φ := φ) hf hb hr hCK hKodd hKb hKs hcl z q
  rw [Real.norm_eq_abs] at hs1
  rw [abs_mul]
  exact mul_le_mul hw1 hs1 (abs_nonneg _) (abs_nonneg _)

/-- Mean-zero of the weighted time integral: `∫ z' H z z' dμ_t = 0` for each `z`. -/
theorem pc_centred_zero {T pad C c Cball CK r τ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t : ℝ} (hτ : 0 < τ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hmap : ∀ s ∈ paddedWindow T pad, (markLaw f t).map (φ s t) = markLaw f s)
    {w : ℝ → ℝ} (hw : Continuous w) (z : Phase) :
    ∫ z', (∫ u in Icc (0:ℝ) τ, w u * centredScore f K (t + u) (φ (t + u) t z)
      (φ (t + u) t z')) ∂(markLaw f t) = 0 := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  haveI : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) τ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  obtain ⟨hcont, Bd, hBd⟩ := pc_wshellFc_props hf hb hr hCK hKc hKodd hKb hKs hflow hτ ht hcov hw z
  have hint : Integrable (fun q : Phase × ℝ => w (tpClamp τ q.2) * shellFc f K φ t τ z q)
      ((markLaw f t).prod (volume.restrict (Icc (0:ℝ) τ))) :=
    Integrable.mono' (integrable_const Bd) hcont.aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hBd q)
  have hfc : ∀ (z' : Phase) (u : ℝ), u ∈ Icc (0:ℝ) τ →
      w (tpClamp τ u) * shellFc f K φ t τ z (z', u) =
        w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z') := by
    intro z' u hu
    dsimp only [shellFc]
    rw [tpClamp_of_mem hu]
  have hinner : ∀ u ∈ Icc (0:ℝ) τ,
      ∫ z', (w (tpClamp τ u) * shellFc f K φ t τ z (z', u)) ∂(markLaw f t) = 0 := by
    intro u hu
    have hsW : t + u ∈ paddedWindow T pad := hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hfun : (fun z' : Phase => w (tpClamp τ u) * shellFc f K φ t τ z (z', u)) =
        fun z' : Phase => w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z') :=
      funext fun z' => hfc z' u hu
    rw [hfun, integral_const_mul,
      tp_centred_transport_zero hf hKc hKodd (B := CK / r ^ 2) (div_nonneg hCK (sq_nonneg r))
        hKb hflow ht hsW (hmap (t + u) hsW) (φ (t + u) t z), mul_zero]
  have hsw : ∀ z' : Phase, ∫ u in Icc (0:ℝ) τ, w u * centredScore f K (t + u) (φ (t + u) t z)
      (φ (t + u) t z') = ∫ u in Icc (0:ℝ) τ, w (tpClamp τ u) * shellFc f K φ t τ z (z', u) := by
    intro z'
    exact setIntegral_congr_fun measurableSet_Icc (fun u hu => (hfc z' u hu).symm)
  calc ∫ z', (∫ u in Icc (0:ℝ) τ, w u * centredScore f K (t + u) (φ (t + u) t z)
        (φ (t + u) t z')) ∂(markLaw f t)
      = ∫ z', (∫ u in Icc (0:ℝ) τ, w (tpClamp τ u) * shellFc f K φ t τ z (z', u))
          ∂(markLaw f t) := integral_congr_ae (ae_of_all _ hsw)
    _ = ∫ u, (∫ z', (w (tpClamp τ u) * shellFc f K φ t τ z (z', u)) ∂(markLaw f t))
          ∂(volume.restrict (Icc (0:ℝ) τ)) := integral_integral_swap hint
    _ = ∫ u, (0:ℝ) ∂(volume.restrict (Icc (0:ℝ) τ)) := integral_congr_ae
          (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => hinner u hu)
    _ = 0 := by simp

end Centring

/-! ### T3 (part 2): generic norm bounds for a bounded symmetric kernel -/

section Norms

open MeasureTheory Set Finset

/-- An `L²` bound from a pointwise bound and an `L¹` bound: `‖f‖₂ ≤ √(M A)`. -/
theorem pc_eLpNorm_two_le {β : Type*} [MeasurableSpace β] {ν : Measure β} {f : β → ℝ}
    (hf : AEStronglyMeasurable f ν) {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hbd : ∀ x, |f x| ≤ M) (hint : ∫⁻ x, ‖f x‖ₑ ∂ν ≤ ENNReal.ofReal A) :
    eLpNorm f 2 ν ≤ ENNReal.ofReal (Real.sqrt (M * A)) := by
  have h2 : (2:ENNReal).toReal = 2 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf, h2]
  have hpt : ∀ x, ‖f x‖ₑ ^ (2:ℝ) ≤ ENNReal.ofReal M * ‖f x‖ₑ := by
    intro x
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      ← ENNReal.ofReal_mul hM]
    apply ENNReal.ofReal_le_ofReal
    have h1 := hbd x
    rw [show (2:ℝ) = ((2:ℕ):ℝ) from by norm_num, Real.rpow_natCast]
    nlinarith [abs_nonneg (f x)]
  have hint2 : ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂ν ≤ ENNReal.ofReal (M * A) := by
    calc ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂ν ≤ ∫⁻ x, ENNReal.ofReal M * ‖f x‖ₑ ∂ν := lintegral_mono hpt
      _ = ENNReal.ofReal M * ∫⁻ x, ‖f x‖ₑ ∂ν := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal A := by gcongr
      _ = ENNReal.ofReal (M * A) := (ENNReal.ofReal_mul hM).symm
  calc (∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂ν) ^ (1 / (2:ℝ))
      ≤ (ENNReal.ofReal (M * A)) ^ (1 / (2:ℝ)) := ENNReal.rpow_le_rpow hint2 (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (M * A)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM hA) (by norm_num), Real.sqrt_eq_rpow]

/-- Norm bounds for a bounded measurable kernel on a probability space with row and column
`L¹` bounds. Gives `HNorm2`, `rowNorm`, `opNormL2` (Schur) and `supNorm`. -/
theorem pc_kernel_norms {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {H : α → α → ℝ} (hH : Measurable (Function.uncurry H))
    {M A B : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbd : ∀ z z', |H z z'| ≤ M) (hrow : ∀ z, ∫ z', |H z z'| ∂μ ≤ A)
    (hcol : ∀ z', ∫ z, |H z z'| ∂μ ≤ B) :
    CoulombCutoff.HNorm2 μ H ≤ ENNReal.ofReal (Real.sqrt (M * A)) ∧
    CoulombCutoff.rowNorm μ H ≤ ENNReal.ofReal (Real.sqrt (M * A)) ∧
    CoulombCutoff.opNormL2 μ H ≤ ENNReal.ofReal (Real.sqrt (A * B)) ∧
    CoulombCutoff.supNorm H ≤ ENNReal.ofReal M := by
  have hsec1 : ∀ z, Measurable (H z) := fun z =>
    hH.comp (measurable_const.prodMk measurable_id)
  have hsec2 : ∀ z', Measurable (fun z => H z z') := fun z' =>
    hH.comp (measurable_id.prodMk measurable_const)
  have hbint1 : ∀ z, Integrable (H z) μ := fun z =>
    Integrable.mono' (integrable_const M) (hsec1 z).aestronglyMeasurable
      (ae_of_all _ fun z' => by rw [Real.norm_eq_abs]; exact hbd z z')
  have hbint2 : ∀ z', Integrable (fun z => H z z') μ := fun z' =>
    Integrable.mono' (integrable_const M) (hsec2 z').aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hbd z z')
  have hl : ∀ z, ∫⁻ z', ‖H z z'‖ₑ ∂μ ≤ ENNReal.ofReal A := fun z => by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hbint1 z)]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hrow z)
  have hmeasP : Measurable (fun p : α × α => ‖H p.1 p.2‖ₑ) := hH.enorm
  have hint : ∫⁻ p, ‖H p.1 p.2‖ₑ ∂(μ.prod μ) ≤ ENNReal.ofReal A := by
    rw [lintegral_prod _ hmeasP.aemeasurable]
    calc ∫⁻ z, ∫⁻ z', ‖H z z'‖ₑ ∂μ ∂μ ≤ ∫⁻ _z, ENNReal.ofReal A ∂μ := lintegral_mono hl
      _ = ENNReal.ofReal A := by simp
  have hHN : CoulombCutoff.HNorm2 μ H ≤ ENNReal.ofReal (Real.sqrt (M * A)) :=
    pc_eLpNorm_two_le (hH.aestronglyMeasurable) hM hA
      (fun p => hbd p.1 p.2) hint
  have hRow : CoulombCutoff.rowNorm μ H ≤ ENNReal.ofReal (Real.sqrt (M * A)) :=
    iSup_le fun z => pc_eLpNorm_two_le (hsec1 z).aestronglyMeasurable hM hA
      (fun z' => hbd z z') (hl z)
  have hOp : CoulombCutoff.opNormL2 μ H ≤ ENNReal.ofReal (Real.sqrt (A * B)) := by
    refine iSup_le fun g => iSup_le fun hg => iSup_le fun hg1 => ?_
    calc eLpNorm (fun z => ∫ z', H z z' * g z' ∂μ) 2 μ
        ≤ ENNReal.ofReal (Real.sqrt (A * B)) * eLpNorm g 2 μ :=
          CoulombCutoff.eLpNorm_integral_operator_le_of_schur hH hbint1 hbint2
            (fun z => by simpa [Real.norm_eq_abs] using hrow z)
            (fun z' => hcol z') hg
      _ ≤ ENNReal.ofReal (Real.sqrt (A * B)) * 1 := by gcongr
      _ = ENNReal.ofReal (Real.sqrt (A * B)) := mul_one _
  have hSup : CoulombCutoff.supNorm H ≤ ENNReal.ofReal M :=
    iSup_le fun z => iSup_le fun z' => by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hbd z z')
  exact ⟨hHN, hRow, hOp, hSup⟩

end Norms

/-! ### T3 (part 3): the piece kernel and its bounds -/

section PieceKernel

open MeasureTheory Set Finset

/-- The weighted time integral of the centred score of one piece (no charge factor). -/
noncomputable def pcI (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (P : Pos → Pos)
    (t τ : ℝ) (w : ℝ → ℝ) (z z' : Phase) : ℝ :=
  ∫ u in Icc (0:ℝ) τ, w u * centredScore f P (t + u) (φ (t + u) t z) (φ (t + u) t z')

/-- The constant of the shell estimate for the pieces (`Cball = 8`, `CK = 1`). -/
noncomputable def pcB (C c Cvis : ℝ) : ℝ :=
  2 * |C| * (1 + 8) * 1 * Cvis + 7 * shellK2 C c 8 1 + 1

theorem pc_piece_bounds {T pad C c Cvis τ r t : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {P : Pos → Pos} (hPc : Continuous P)
    (hPodd : ∀ x, P (-x) = -P x) (hPb : ∀ x, ‖P x‖ ≤ 1 / r ^ 2)
    (hPs : ∀ x, 8 * r < ‖x‖ → P x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ)
    (hmap : ∀ s ∈ paddedWindow T pad, (markLaw f t).map (φ s t) = markLaw f s)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r) (hrτ : r ≤ τ) (hCvis : 0 < Cvis)
    (hV : ∀ z z' : Phase, (∫ u in Icc 0 τ, (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ 8 * r
        then min 1 (r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)) ≤ Cvis * r)
    (N : ℕ) (hN : 1 ≤ N) {w : ℝ → ℝ} (hw : Continuous w) (hw1 : ∀ u ∈ Icc (0:ℝ) τ, |w u| ≤ 1) :
    Measurable (Function.uncurry (pcI f φ P t τ w)) ∧
    (∀ z z', pcI f φ P t τ w z z' = pcI f φ P t τ w z' z) ∧
    (∀ z, ∫ z', pcI f φ P t τ w z z' ∂(markLaw f t) = 0) ∧
    (∀ z z', |pcI f φ P t τ w z z'| ≤ pcB C c Cvis / r) ∧
    (∀ z, ∫ z', |pcI f φ P t τ w z z'| ∂(markLaw f t) ≤ pcB C c Cvis * τ * r) ∧
    (∀ z', ∫ z, |pcI f φ P t τ w z z'| ∂(markLaw f t) ≤ pcB C c Cvis * τ * r) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hKb1 : ∀ x, ‖P x‖ ≤ (1:ℝ) / r ^ 2 := hPb
  have hN' : (0:ℝ) < N := by
    have h0 : 0 < N := hN
    exact_mod_cast h0
  have hch : 0 < charge N := by
    unfold charge
    exact inv_pos.mpr hN'
  have hsf := shell_final hf (by norm_num : (0:ℝ) < 8) (by norm_num : (0:ℝ) < 1) hCvis hflow hmap
    ht hcov hτ hτ1 hr hrτ hPc hPodd hPs hPb hV N w hw hw1
  have hpt : ∀ z z', |pcI f φ P t τ w z z'| ≤ pcB C c Cvis / r := by
    intro z z'
    have h : |charge N * pcI f φ P t τ w z z'| ≤
        (2 * |C| * (1 + 8) * 1 * Cvis + 7 * shellK2 C c 8 1 + 1) * charge N / r :=
      (hsf.1 z z')
    rw [abs_mul, abs_of_pos hch] at h
    have e : (2 * |C| * (1 + 8) * 1 * Cvis + 7 * shellK2 C c 8 1 + 1) * charge N / r
        = charge N * ((2 * |C| * (1 + 8) * 1 * Cvis + 7 * shellK2 C c 8 1 + 1) / r) := by ring
    rw [e] at h
    exact le_of_mul_le_mul_left h hch
  have hint : ∀ z, ∫ z', |pcI f φ P t τ w z z'| ∂(markLaw f t) ≤ pcB C c Cvis * τ * r := by
    intro z
    have h : ∫ z', |charge N * pcI f φ P t τ w z z'| ∂(markLaw f t) ≤
        (2 * |C| * (1 + 8) * 1 * Cvis + 7 * shellK2 C c 8 1 + 1) * charge N * τ * r :=
      (hsf.2 z).2
    simp only [abs_mul, abs_of_pos hch] at h
    rw [integral_const_mul] at h
    have e : (2 * |C| * (1 + 8) * 1 * Cvis + 7 * shellK2 C c 8 1 + 1) * charge N * τ * r
        = charge N * ((2 * |C| * (1 + 8) * 1 * Cvis + 7 * shellK2 C c 8 1 + 1) * τ * r) := by
      ring
    rw [e] at h
    exact le_of_mul_le_mul_left h hch
  have hsym : ∀ z z', pcI f φ P t τ w z z' = pcI f φ P t τ w z' z := by
    intro z z'
    unfold pcI
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    have hs : t + u ∈ paddedWindow T pad := hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [tp_centredScore_symm hf hPodd hs]
  refine ⟨?_, hsym, ?_, hpt, hint, ?_⟩
  · exact tp_prim_measurable hf hPc hPodd (M := 1 / r ^ 2) hKb1 (by positivity) hflow hτ ht hcov hw
  · intro z
    exact pc_centred_zero hf (by norm_num) hr (by norm_num) hPc hPodd hKb1 hPs hflow hτ ht hcov
      hmap hw z
  · intro z'
    have hcongr : ∫ z, |pcI f φ P t τ w z z'| ∂(markLaw f t) =
        ∫ z, |pcI f φ P t τ w z' z| ∂(markLaw f t) :=
      integral_congr_ae (ae_of_all _ fun z => by simp only [hsym z z'])
    rw [hcongr]
    exact hint z'

end PieceKernel

/-! ### T5 (part 1): the moment inequality for one piece -/

section PieceGLZ

open MeasureTheory Set Finset

/-- The universal constant of `pair_glz` (at universe level `0`, as `Phase : Type`). -/
noncomputable def pcCg : ℝ := Classical.choose pair_glz.{0}

theorem pcCg_pos : 0 < pcCg := (Classical.choose_spec pair_glz.{0}).1

theorem pcCg_glz : ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (N : ℕ), 1 ≤ N → ∀ (p : ℝ), 2 ≤ p → ∀ H : α → α → ℝ,
    Measurable (Function.uncurry H) → (∀ z z', H z z' = H z' z) →
    (∀ z, Integrable (H z) μ ∧ ∫ z', H z z' ∂μ = 0) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ z z', |H z z'| ≤ M) →
    eLpNorm (fun Z : Fin N → α => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, H (Z i) (Z j))
      (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
    ENNReal.ofReal pcCg *
      (ENNReal.ofReal (Real.sqrt p) * CoulombCutoff.HNorm2 μ H +
        ENNReal.ofReal p * CoulombCutoff.opNormL2 μ H +
        ENNReal.ofReal (p ^ (3/2 : ℝ) / Real.sqrt N) * CoulombCutoff.rowNorm μ H +
        ENNReal.ofReal (p ^ 2 / N) * CoulombCutoff.supNorm H) :=
  (Classical.choose_spec pair_glz.{0}).2

theorem pc_sqrt_piece {B r τ : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hr : 0 < r) :
    Real.sqrt (B / r * (B * τ * r)) = B * Real.sqrt τ := by
  have e : B / r * (B * τ * r) = (B * Real.sqrt τ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hτ]
    field_simp
  rw [e]
  exact Real.sqrt_sq (mul_nonneg hB (Real.sqrt_nonneg _))

theorem pc_sqrt_op {B r τ : ℝ} (hA : 0 ≤ B * τ * r) :
    Real.sqrt (B * τ * r * (B * τ * r)) = B * τ * r :=
  Real.sqrt_mul_self hA

theorem pc_piece_glz {T pad C c Cvis τ r t : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {P : Pos → Pos} (hPc : Continuous P)
    (hPodd : ∀ x, P (-x) = -P x) (hPb : ∀ x, ‖P x‖ ≤ 1 / r ^ 2)
    (hPs : ∀ x, 8 * r < ‖x‖ → P x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ)
    (hmap : ∀ s ∈ paddedWindow T pad, (markLaw f t).map (φ s t) = markLaw f s)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r) (hrτ : r ≤ τ) (hCvis : 0 < Cvis)
    (hV : ∀ z z' : Phase, (∫ u in Icc 0 τ, (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ 8 * r
        then min 1 (r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)) ≤ Cvis * r)
    (N : ℕ) (hN : 1 ≤ N) {w : ℝ → ℝ} (hw : Continuous w) (hw1 : ∀ u ∈ Icc (0:ℝ) τ, |w u| ≤ 1)
    (q : ℝ) (hq : 2 ≤ q) :
    eLpNorm (fun Z : Fin N → Phase =>
        (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, pcI f φ P t τ w (Z i) (Z j))
      (ENNReal.ofReal q) (Measure.pi fun _ : Fin N => markLaw f t) ≤
    ENNReal.ofReal pcCg *
      (ENNReal.ofReal (Real.sqrt q) * ENNReal.ofReal (pcB C c Cvis * Real.sqrt τ) +
        ENNReal.ofReal q * ENNReal.ofReal (pcB C c Cvis * τ * r) +
        ENNReal.ofReal (q ^ (3/2 : ℝ) / Real.sqrt N) * ENNReal.ofReal (pcB C c Cvis * Real.sqrt τ) +
        ENNReal.ofReal (q ^ 2 / N) * ENNReal.ofReal (pcB C c Cvis / r)) := by
  obtain ⟨hm, hsym, hcen, hbd, hrow, hcol⟩ := pc_piece_bounds hf hPc hPodd hPb hPs hflow hmap
    ht hcov hτ hτ1 hr hrτ hCvis hV N hN hw hw1
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hB0 : 0 ≤ pcB C c Cvis := by
    unfold pcB
    have hK2 : 0 ≤ shellK2 C c 8 1 := shellK2_nonneg (by norm_num) (by norm_num)
    have h1 : 0 ≤ 2 * |C| * (1 + 8) * 1 * Cvis :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg C))
        (by norm_num)) (by norm_num)) hCvis.le
    linarith
  have hint : ∀ z, Integrable (pcI f φ P t τ w z) (markLaw f t) := fun z =>
    Integrable.mono' (integrable_const (pcB C c Cvis / r))
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun z' => by rw [Real.norm_eq_abs]; exact hbd z z')
  have hglz := pcCg_glz Phase (markLaw f t) N hN q hq (pcI f φ P t τ w) hm hsym
    (fun z => ⟨hint z, hcen z⟩) ⟨pcB C c Cvis / r, div_nonneg hB0 hr.le, hbd⟩
  obtain ⟨hHN, hRow, hOp, hSup⟩ := pc_kernel_norms (μ := markLaw f t) hm (div_nonneg hB0 hr.le)
    (mul_nonneg (mul_nonneg hB0 hτ.le) hr.le) (mul_nonneg (mul_nonneg hB0 hτ.le) hr.le)
    hbd hrow hcol
  rw [pc_sqrt_piece hB0 hτ.le hr] at hHN hRow
  rw [pc_sqrt_op (mul_nonneg (mul_nonneg hB0 hτ.le) hr.le)] at hOp
  calc _ ≤ _ := hglz
    _ ≤ _ := by gcongr

end PieceGLZ

/-! ### T4 (part 1): the pair sum splits over the pieces -/

section PairSumSplit

open MeasureTheory Set Finset

theorem pc_pairSum_pieces {T pad C c τ t : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hτ : 0 < τ) {N : ℕ} {K : Pos → Pos} {S : Finset ℕ} {P : ℕ → Pos → Pos}
    (hK : ∀ x, K x = ∑ j ∈ S, P j x) (hP : ∀ j ∈ S, Continuous (P j))
    (hPodd : ∀ j ∈ S, ∀ x, P j (-x) = -P j x)
    (hPb : ∀ j ∈ S, ∃ M : ℝ, ∀ x, ‖P j x‖ ≤ M) {w : ℝ → ℝ} (hw : Continuous w) (Z : Fin N → Phase) :
    pairSum Finset.univ
        (fun z z' => charge N * ∫ u in Icc (0:ℝ) τ,
          w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) Z =
      ∑ j ∈ S, (N : ℝ)⁻¹ * ∑ i, ∑ j' ∈ Finset.Ioi i, pcI f φ (P j) t τ w (Z i) (Z j') := by
  have h1 : ∀ z z' : Phase, charge N * (∫ u in Icc (0:ℝ) τ,
      w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) =
      ∑ j ∈ S, charge N * pcI f φ (P j) t τ w z z' := by
    intro z z'
    rw [pc_time_integral_sum hf hflow ht hcov hK hP hPodd hPb hw z z', Finset.mul_sum]
    rfl
  unfold pairSum
  simp only [Finset.filter_lt_eq_Ioi, h1]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold charge
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

end PairSumSplit

/-! ### T4 (part 2): the moment bound summed over pieces -/

section MomentSum

open MeasureTheory Set Finset

theorem pcB_nonneg {C c Cvis : ℝ} (hCvis : 0 < Cvis) : 0 ≤ pcB C c Cvis := by
  unfold pcB
  have hK2 : 0 ≤ shellK2 C c 8 1 := shellK2_nonneg (by norm_num) (by norm_num)
  have h1 : 0 ≤ 2 * |C| * (1 + 8) * 1 * Cvis :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg C))
      (by norm_num)) (by norm_num)) hCvis.le
  linarith

/-- The real bound for one piece: the four terms of `pc_piece_glz` before the constant. -/
noncomputable def pcBound (B q τ r N : ℝ) : ℝ :=
  Real.sqrt q * (B * Real.sqrt τ) + q * (B * τ * r) +
    q ^ (3/2 : ℝ) / Real.sqrt N * (B * Real.sqrt τ) + q ^ 2 / N * (B / r)

theorem pcBound_nonneg {B q τ r N : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hr : 0 < r) (hq : 2 ≤ q)
    (hN : 0 ≤ N) : 0 ≤ pcBound B q τ r N := by
  unfold pcBound
  have hq0 : 0 ≤ q := by linarith
  have h1 : 0 ≤ Real.sqrt q * (B * Real.sqrt τ) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _))
  have h2 : 0 ≤ q * (B * τ * r) := mul_nonneg hq0 (mul_nonneg (mul_nonneg hB hτ) hr.le)
  have h3 : 0 ≤ q ^ (3/2 : ℝ) / Real.sqrt N * (B * Real.sqrt τ) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hq0 _) (Real.sqrt_nonneg _))
      (mul_nonneg hB (Real.sqrt_nonneg _))
  have h4 : 0 ≤ q ^ 2 / N * (B / r) :=
    mul_nonneg (div_nonneg (by positivity) hN) (div_nonneg hB hr.le)
  linarith

theorem pc_enn_conv {Cg a1 b1 a2 b2 a3 b3 a4 b4 : ℝ} (hCg : 0 ≤ Cg)
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2)
    (ha3 : 0 ≤ a3) (hb3 : 0 ≤ b3) (ha4 : 0 ≤ a4) (hb4 : 0 ≤ b4) :
    ENNReal.ofReal Cg * (ENNReal.ofReal a1 * ENNReal.ofReal b1 +
        ENNReal.ofReal a2 * ENNReal.ofReal b2 + ENNReal.ofReal a3 * ENNReal.ofReal b3 +
        ENNReal.ofReal a4 * ENNReal.ofReal b4) =
      ENNReal.ofReal (Cg * (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4)) := by
  have p1 := mul_nonneg ha1 hb1
  have p2 := mul_nonneg ha2 hb2
  have p3 := mul_nonneg ha3 hb3
  have p4 := mul_nonneg ha4 hb4
  rw [ENNReal.ofReal_mul hCg, ENNReal.ofReal_add (add_nonneg (add_nonneg p1 p2) p3) p4,
    ENNReal.ofReal_add (add_nonneg p1 p2) p3, ENNReal.ofReal_add p1 p2,
    ENNReal.ofReal_mul ha1, ENNReal.ofReal_mul ha2, ENNReal.ofReal_mul ha3,
    ENNReal.ofReal_mul ha4]

theorem pc_moment_sum {T pad C c Cvis τ t : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ)
    (hmap : ∀ s ∈ paddedWindow T pad, (markLaw f t).map (φ s t) = markLaw f s)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hCvis : 0 < Cvis)
    (hV : ∀ r : ℝ, 0 < r → r ≤ τ → ∀ z z' : Phase,
        (∫ u in Icc 0 τ, (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ 8 * r
          then min 1 (r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)) ≤ Cvis * r)
    {N : ℕ} (hN : 1 ≤ N) {K : Pos → Pos} {S : Finset ℕ} {P : ℕ → Pos → Pos} {r : ℕ → ℝ}
    (hK : ∀ x, K x = ∑ j ∈ S, P j x) (hPc : ∀ j ∈ S, Continuous (P j))
    (hPodd : ∀ j ∈ S, ∀ x, P j (-x) = -P j x)
    (hPb : ∀ j ∈ S, ∀ x, ‖P j x‖ ≤ 1 / r j ^ 2) (hPs : ∀ j ∈ S, ∀ x, 8 * r j < ‖x‖ → P j x = 0)
    (hr : ∀ j ∈ S, 0 < r j) (hrτ : ∀ j ∈ S, r j ≤ τ)
    {w : ℝ → ℝ} (hw : Continuous w) (hw1 : ∀ u ∈ Icc (0:ℝ) τ, |w u| ≤ 1) (q : ℝ) (hq : 2 ≤ q) :
    eLpNorm (fun Z : Fin N → Phase => pairSum Finset.univ
        (fun z z' => charge N * ∫ u in Icc (0:ℝ) τ,
          w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) Z)
      (ENNReal.ofReal q) (Measure.pi fun _ : Fin N => markLaw f t) ≤
    ENNReal.ofReal (∑ j ∈ S, pcCg * pcBound (pcB C c Cvis) q τ (r j) N) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hB0 : 0 ≤ pcB C c Cvis := pcB_nonneg hCvis
  have hCg : 0 ≤ pcCg := pcCg_pos.le
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hfun : (fun Z : Fin N → Phase => pairSum Finset.univ
        (fun z z' => charge N * ∫ u in Icc (0:ℝ) τ,
          w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) Z) =
      fun Z => ∑ j ∈ S, (N : ℝ)⁻¹ * ∑ i, ∑ j' ∈ Finset.Ioi i,
        pcI f φ (P j) t τ w (Z i) (Z j') :=
    funext fun Z => pc_pairSum_pieces hf hflow ht hcov hτ hK hPc hPodd
      (fun j hj => ⟨1 / r j ^ 2, hPb j hj⟩) hw Z
  rw [hfun]
  have hpiece : ∀ j ∈ S, eLpNorm (fun Z : Fin N → Phase => (N : ℝ)⁻¹ *
        ∑ i, ∑ j' ∈ Finset.Ioi i, pcI f φ (P j) t τ w (Z i) (Z j'))
      (ENNReal.ofReal q) (Measure.pi fun _ : Fin N => markLaw f t) ≤
      ENNReal.ofReal (pcCg * pcBound (pcB C c Cvis) q τ (r j) N) := by
    intro j hj
    have h := pc_piece_glz hf (hPc j hj) (hPodd j hj) (hPb j hj) (hPs j hj) hflow hmap ht hcov
      hτ hτ1 (hr j hj) (hrτ j hj) hCvis (hV (r j) (hr j hj) (hrτ j hj)) N hN hw hw1 q hq
    have hconv : ENNReal.ofReal pcCg * (ENNReal.ofReal (Real.sqrt q) *
          ENNReal.ofReal (pcB C c Cvis * Real.sqrt τ) +
        ENNReal.ofReal q * ENNReal.ofReal (pcB C c Cvis * τ * r j) +
        ENNReal.ofReal (q ^ (3/2 : ℝ) / Real.sqrt N) * ENNReal.ofReal (pcB C c Cvis * Real.sqrt τ) +
        ENNReal.ofReal (q ^ 2 / N) * ENNReal.ofReal (pcB C c Cvis / r j)) =
        ENNReal.ofReal (pcCg * pcBound (pcB C c Cvis) q τ (r j) N) := by
      unfold pcBound
      exact pc_enn_conv hCg (Real.sqrt_nonneg q) (mul_nonneg hB0 (Real.sqrt_nonneg τ))
        (show (0:ℝ) ≤ q by linarith) (mul_nonneg (mul_nonneg hB0 hτ.le) (hr j hj).le)
        (div_nonneg (Real.rpow_nonneg (show (0:ℝ) ≤ q by linarith) _) (Real.sqrt_nonneg _))
        (mul_nonneg hB0 (Real.sqrt_nonneg τ))
        (div_nonneg (sq_nonneg q) hN0) (div_nonneg hB0 (hr j hj).le)
    exact h.trans (le_of_eq hconv)
  have hsum : ∀ j ∈ S, 0 ≤ pcCg * pcBound (pcB C c Cvis) q τ (r j) N := fun j hj =>
    mul_nonneg hCg (pcBound_nonneg hB0 hτ.le (hr j hj) hq hN0)
  have hone : (1 : ENNReal) ≤ ENNReal.ofReal q := by
    rw [ENNReal.one_le_ofReal]; linarith
  calc eLpNorm (fun Z : Fin N → Phase => ∑ j ∈ S, (N : ℝ)⁻¹ * ∑ i, ∑ j' ∈ Finset.Ioi i,
          pcI f φ (P j) t τ w (Z i) (Z j')) (ENNReal.ofReal q) (Measure.pi fun _ : Fin N => markLaw f t)
      = eLpNorm (∑ j ∈ S, fun Z : Fin N → Phase => (N : ℝ)⁻¹ * ∑ i, ∑ j' ∈ Finset.Ioi i,
          pcI f φ (P j) t τ w (Z i) (Z j')) (ENNReal.ofReal q) (Measure.pi fun _ : Fin N => markLaw f t) := by
        congr 1
        funext Z
        simp [Finset.sum_apply]
    _ ≤ ∑ j ∈ S, eLpNorm (fun Z : Fin N → Phase => (N : ℝ)⁻¹ * ∑ i, ∑ j' ∈ Finset.Ioi i,
          pcI f φ (P j) t τ w (Z i) (Z j')) (ENNReal.ofReal q) (Measure.pi fun _ : Fin N => markLaw f t) :=
        eLpNorm_sum_le hone
    _ ≤ ∑ j ∈ S, ENNReal.ofReal (pcCg * pcBound (pcB C c Cvis) q τ (r j) N) :=
        Finset.sum_le_sum hpiece
    _ = ENNReal.ofReal (∑ j ∈ S, pcCg * pcBound (pcB C c Cvis) q τ (r j) N) :=
        (ENNReal.ofReal_sum_of_nonneg hsum).symm

end MomentSum

/-! ### T6 (part 1): exponent bookkeeping for the four terms -/

section Exponents

open Set Finset

theorem rp_sqrt_eq (x a : ℝ) (hx : 0 < x) : Real.sqrt (x ^ a) = x ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
  congr 1
  ring

theorem rp_term1 {A B x a b : ℝ} (hx : 0 < x) (hA : 0 ≤ A) :
    Real.sqrt (A * x ^ a) * (B * Real.sqrt (x ^ b)) = B * Real.sqrt A * x ^ ((a + b) / 2) := by
  rw [Real.sqrt_mul hA, rp_sqrt_eq x a hx, rp_sqrt_eq x b hx,
    show (a + b) / 2 = a / 2 + b / 2 by ring, Real.rpow_add hx]
  ring

theorem rp_term3 {A B x a b : ℝ} (hx : 0 < x) (hA : 0 ≤ A) :
    (A * x ^ a) ^ (3/2 : ℝ) / Real.sqrt x * (B * Real.sqrt (x ^ b)) =
      A ^ (3/2 : ℝ) * B * x ^ (3 * a / 2 - 1/2 + b / 2) := by
  rw [Real.mul_rpow hA (Real.rpow_nonneg hx.le a), ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow,
    rp_sqrt_eq x b hx, show 3 * a / 2 - 1/2 + b / 2 = (a * (3/2) - 1/2) + b / 2 by ring,
    Real.rpow_add hx, mul_div_assoc, ← Real.rpow_sub hx]
  ring

theorem rp_term4 {A B x a c : ℝ} (hx : 0 < x) (hA : 0 ≤ A) :
    (A * x ^ a) ^ 2 / x * (B / (x ^ c / 4)) = 4 * A ^ 2 * B * x ^ (2 * a - 1 - c) := by
  have hxc : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  have hxa : x ^ (2 * a) = (x ^ a) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
    ring_nf
  rw [show 2 * a - 1 - c = (2 * a) - (1 + c) by ring, Real.rpow_sub hx, Real.rpow_add hx,
    Real.rpow_one, mul_pow, ← hxa]
  field_simp

theorem pc_pcBound_crude {A B x a b c d r : ℝ} (hx : 1 ≤ x) (hA : 0 < A) (hB : 0 ≤ B)
    (hab : (a + b) / 2 ≤ d) (h2 : a + 2 * b ≤ d) (h3 : 3 * a / 2 - 1/2 + b / 2 ≤ d)
    (h4 : 2 * a - 1 - c ≤ d)
    (hr1 : x ^ c / 4 ≤ r) (hr2 : r ≤ x ^ b) (hr0 : 0 < r) :
    pcBound B (A * x ^ a) (x ^ b) r x ≤
      (B * Real.sqrt A + A * B + A ^ (3/2 : ℝ) * B + 4 * A ^ 2 * B) * x ^ d := by
  have hx0 : 0 < x := by linarith
  have hxa : 0 ≤ x ^ a := Real.rpow_nonneg hx0.le a
  have hxb : 0 ≤ x ^ b := Real.rpow_nonneg hx0.le b
  have hxc : 0 < x ^ c := Real.rpow_pos_of_pos hx0 c
  have hmono : ∀ e, e ≤ d → x ^ e ≤ x ^ d := fun e he =>
    Real.rpow_le_rpow_of_exponent_le hx he
  have hsq : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
  have hA' : 0 ≤ A := hA.le
  unfold pcBound
  have t1 : Real.sqrt (A * x ^ a) * (B * Real.sqrt (x ^ b)) ≤ B * Real.sqrt A * x ^ d := by
    rw [rp_term1 hx0 hA']
    exact mul_le_mul_of_nonneg_left (hmono _ hab) (mul_nonneg hB hsq)
  have t2 : A * x ^ a * (B * x ^ b * r) ≤ A * B * x ^ d := by
    have hle : A * x ^ a * (B * x ^ b * r) ≤ A * x ^ a * (B * x ^ b * x ^ b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr2 (mul_nonneg hB hxb))
        (mul_nonneg hA' hxa)
    have e2 : A * x ^ a * (B * x ^ b * x ^ b) = A * B * x ^ (a + 2 * b) := by
      rw [show a + 2 * b = a + b + b by ring, Real.rpow_add hx0, Real.rpow_add hx0]
      ring
    have hm : A * B * x ^ (a + 2 * b) ≤ A * B * x ^ d :=
      mul_le_mul_of_nonneg_left (hmono _ h2) (mul_nonneg hA' hB)
    linarith
  have t3 : (A * x ^ a) ^ (3/2 : ℝ) / Real.sqrt x * (B * Real.sqrt (x ^ b)) ≤
      A ^ (3/2 : ℝ) * B * x ^ d := by
    rw [rp_term3 hx0 hA']
    exact mul_le_mul_of_nonneg_left (hmono _ h3)
      (mul_nonneg (Real.rpow_nonneg hA' _) hB)
  have t4 : (A * x ^ a) ^ 2 / x * (B / r) ≤ 4 * A ^ 2 * B * x ^ d := by
    have hB' : B / r ≤ B / (x ^ c / 4) :=
      div_le_div_of_nonneg_left hB (by positivity) hr1
    have hq : 0 ≤ (A * x ^ a) ^ 2 / x := div_nonneg (sq_nonneg _) hx0.le
    have hle := mul_le_mul_of_nonneg_left hB' hq
    rw [rp_term4 hx0 hA'] at hle
    have hm : 4 * A ^ 2 * B * x ^ (2 * a - 1 - c) ≤ 4 * A ^ 2 * B * x ^ d :=
      mul_le_mul_of_nonneg_left (hmono _ h4) (by positivity)
    linarith
  have hsum : (B * Real.sqrt A + A * B + A ^ (3/2 : ℝ) * B + 4 * A ^ 2 * B) * x ^ d =
      B * Real.sqrt A * x ^ d + A * B * x ^ d + A ^ (3/2 : ℝ) * B * x ^ d +
        4 * A ^ 2 * B * x ^ d := by ring
  rw [hsum]
  linarith

end Exponents

/-! ### T6 (part 2): the number of pieces and the final real inequality -/

section MainReal

open Set Finset

noncomputable def pcCQ (δ : ℝ) : ℝ := (4:ℝ) ^ (δ / 200) / ((2:ℝ) ^ (δ / 200) - 1)

noncomputable def pcK0 (A B : ℝ) : ℝ :=
  B * Real.sqrt A + A * B + A ^ (3/2 : ℝ) * B + 4 * A ^ 2 * B

theorem pc_Q_bound {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hx : 1 ≤ x) (M : ℕ)
    (hM : (2:ℝ) ^ M * x ^ (-2/3 + δ) < 4 * x ^ (-1/6 + δ/6)) :
    (M : ℝ) + 1 ≤ pcCQ δ * x ^ (δ / 400) := by
  have hx0 : 0 < x := by linarith
  set θ := δ / 200 with hθdef
  have hθ0 : 0 < θ := by rw [hθdef]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθdef]; linarith
  have h2θ : 1 < (2:ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hθ0
  have h2θ' : (2:ℝ) ^ θ ≤ 2 := by
    calc (2:ℝ) ^ θ ≤ (2:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
      _ = 2 := Real.rpow_one 2
  set s := (2:ℝ) ^ θ - 1 with hsdef
  have hs0 : 0 < s := by rw [hsdef]; linarith
  have hs1 : s ≤ 1 := by rw [hsdef]; linarith
  have bern : 1 + (M:ℝ) * s ≤ (1 + s) ^ M := one_add_mul_le_pow (by linarith) M
  have h1s : (1 + s) = (2:ℝ) ^ θ := by rw [hsdef]; ring
  -- (2^θ)^M = (2^M)^θ
  have hpow : ((2:ℝ) ^ θ) ^ M = ((2:ℝ) ^ M) ^ θ := by
    rw [← Real.rpow_natCast ((2:ℝ) ^ θ) M, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  -- 2^M < 4 x^(b-c)
  have hxc : 0 < x ^ (-2/3 + δ) := Real.rpow_pos_of_pos hx0 _
  have hsplit : x ^ (-1/6 + δ/6) = x ^ ((-1/6 + δ/6) - (-2/3 + δ)) * x ^ (-2/3 + δ) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hlt : (2:ℝ) ^ M < 4 * x ^ ((-1/6 + δ/6) - (-2/3 + δ)) := by
    rw [hsplit] at hM
    exact lt_of_mul_lt_mul_right (by linarith [hM]) hxc.le
  have hbc : (-1/6 + δ/6) - (-2/3 + δ) ≤ 1/2 := by linarith
  have hkey : ((2:ℝ) ^ M) ^ θ < (4:ℝ) ^ θ * x ^ (δ / 400) := by
    have h1 : ((2:ℝ) ^ M) ^ θ < (4 * x ^ ((-1/6 + δ/6) - (-2/3 + δ))) ^ θ :=
      Real.rpow_lt_rpow (by positivity) hlt hθ0
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le] at h1
    have h2 : x ^ (((-1/6 + δ/6) - (-2/3 + δ)) * θ) ≤ x ^ (θ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx (by
        have := mul_le_mul_of_nonneg_right hbc hθ0.le
        linarith)
    have h3 : x ^ (θ / 2) = x ^ (δ / 400) := by
      congr 1
      rw [hθdef]
      ring
    have h4 : (4:ℝ) ^ θ * x ^ (((-1/6 + δ/6) - (-2/3 + δ)) * θ) ≤ (4:ℝ) ^ θ * x ^ (δ / 400) := by
      rw [← h3]
      exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num) _)
    linarith
  have hmain : ((M:ℝ) + 1) * s ≤ (4:ℝ) ^ θ * x ^ (δ / 400) := by
    have hMs : (M:ℝ) * s ≥ 0 := mul_nonneg (Nat.cast_nonneg M) hs0.le
    have hfin1 : ((M:ℝ) + 1) * s ≤ 1 + (M:ℝ) * s := by nlinarith
    have hfin2 : (1 + s) ^ M = ((2:ℝ) ^ M) ^ θ := by rw [h1s, hpow]
    linarith [hfin2, bern, hkey]
  unfold pcCQ
  rw [← hθdef, div_mul_eq_mul_div, le_div_iff₀ hs0]
  linarith [hmain]

end MainReal

/-! ### T6 (part 3): the threshold inequality for the summed moment -/

section Threshold

open Set Finset

noncomputable def pcKp (δ Cg A B : ℝ) : ℝ := Cg * pcCQ δ * pcK0 A B * Real.exp 1

theorem pcK0_nonneg {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) : 0 ≤ pcK0 A B := by
  unfold pcK0
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hB (Real.sqrt_nonneg A))
    (mul_nonneg hA.le hB)) (mul_nonneg (Real.rpow_nonneg hA.le _) hB))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg A)) hB)

theorem pcCQ_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ pcCQ δ := by
  unfold pcCQ
  have h2θ : 1 < (2:ℝ) ^ (δ / 200) := Real.one_lt_rpow (by norm_num) (by linarith)
  exact div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)

theorem pc_main_real {δ A B Cg : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hA : 0 < A) (hB : 0 ≤ B)
    (hCg : 0 ≤ Cg) :
    ∃ N₀ : ℝ, ∀ x : ℝ, N₀ ≤ x → 1 ≤ x → ∀ M : ℕ,
      (2:ℝ) ^ M * x ^ (-2/3 + δ) < 4 * x ^ (-1/6 + δ/6) →
      ∀ r : ℕ → ℝ, (∀ j ∈ range (M+1), x ^ (-2/3 + δ) / 4 ≤ r j ∧ r j ≤ x ^ (-1/6 + δ/6) ∧
        0 < r j) →
      Cg * ∑ j ∈ range (M+1), pcBound B (A * x ^ (1/6 - δ/8)) (x ^ (-1/6 + δ/6)) (r j) x ≤
        x ^ (1/6 - δ/8) * x ^ (-1/6 + δ/6) * x ^ (-(δ/200)) / Real.exp 1 := by
  have hK0 : 0 ≤ pcK0 A B := pcK0_nonneg hA hB
  have hCQ : 0 ≤ pcCQ δ := pcCQ_nonneg hδ
  have hKp0 : 0 ≤ pcKp δ Cg A B :=
    mul_nonneg (mul_nonneg (mul_nonneg hCg hCQ) hK0) (Real.exp_pos 1).le
  refine ⟨max 1 ((pcKp δ Cg A B) ^ (75/δ)), ?_⟩
  intro x hx hx1 M hM r hr
  have hx0 : 0 < x := by linarith
  have hδne : δ ≠ 0 := hδ.ne'
  have hKx : pcKp δ Cg A B ≤ x ^ (δ/75) := by
    have h1 : (pcKp δ Cg A B) ^ (75/δ) ≤ x := le_trans (le_max_right _ _) hx
    have h2 : ((pcKp δ Cg A B) ^ (75/δ)) ^ (δ/75) ≤ x ^ (δ/75) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hKp0 _) h1 (div_nonneg hδ.le (by norm_num))
    rw [← Real.rpow_mul hKp0, show 75/δ * (δ/75) = 1 by field_simp, Real.rpow_one] at h2
    exact h2
  have hterm : ∀ j ∈ range (M+1), pcBound B (A * x ^ (1/6 - δ/8)) (x ^ (-1/6 + δ/6)) (r j) x ≤
      pcK0 A B * x ^ (δ/48) := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hr j hj
    exact pc_pcBound_crude hx1 hA hB (by linarith) (by linarith) (by linarith) (by linarith)
      h1 h2 h3
  have hsum : ∑ j ∈ range (M+1), pcBound B (A * x ^ (1/6 - δ/8)) (x ^ (-1/6 + δ/6)) (r j) x ≤
      ((M:ℝ) + 1) * (pcK0 A B * x ^ (δ/48)) := by
    calc _ ≤ ∑ j ∈ range (M+1), pcK0 A B * x ^ (δ/48) := Finset.sum_le_sum hterm
      _ = ((M:ℝ) + 1) * (pcK0 A B * x ^ (δ/48)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
  have hQ := pc_Q_bound hδ hδ' hx1 M hM
  have hpos : 0 ≤ x ^ (7*δ/300) := Real.rpow_nonneg hx0.le _
  have hmain := mul_le_mul_of_nonneg_left hsum hCg
  have hstep : Cg * (((M:ℝ) + 1) * (pcK0 A B * x ^ (δ/48))) ≤
      Cg * ((pcCQ δ * x ^ (δ/400)) * (pcK0 A B * x ^ (δ/48))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hQ (mul_nonneg hK0 (Real.rpow_nonneg hx0.le _))) hCg
  have hL : Cg * ((pcCQ δ * x ^ (δ/400)) * (pcK0 A B * x ^ (δ/48))) =
      (Cg * pcCQ δ * pcK0 A B) * x ^ (7*δ/300) := by
    rw [show (7*δ/300 : ℝ) = δ/400 + δ/48 by ring, Real.rpow_add hx0]
    ring
  have hR1 : x ^ (1/6 - δ/8) * x ^ (-1/6 + δ/6) * x ^ (-(δ/200)) =
      x ^ (7*δ/300) * x ^ (δ/75) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1
    ring
  have hfin : (Cg * pcCQ δ * pcK0 A B) * x ^ (7*δ/300) * Real.exp 1 ≤
      x ^ (7*δ/300) * x ^ (δ/75) := by
    calc (Cg * pcCQ δ * pcK0 A B) * x ^ (7*δ/300) * Real.exp 1
        = (pcKp δ Cg A B) * x ^ (7*δ/300) := by
          unfold pcKp
          ring
      _ ≤ x ^ (δ/75) * x ^ (7*δ/300) := mul_le_mul_of_nonneg_right hKx hpos
      _ = x ^ (7*δ/300) * x ^ (δ/75) := by ring
  have hA_le : Cg * ∑ j ∈ range (M+1), pcBound B (A * x ^ (1/6 - δ/8)) (x ^ (-1/6 + δ/6)) (r j) x ≤
      (Cg * pcCQ δ * pcK0 A B) * x ^ (7*δ/300) := by
    rw [← hL]
    linarith [hmain, hstep]
  rw [hR1, le_div_iff₀ (Real.exp_pos 1)]
  calc (Cg * ∑ j ∈ range (M+1), pcBound B (A * x ^ (1/6 - δ/8)) (x ^ (-1/6 + δ/6)) (r j) x)
        * Real.exp 1
      ≤ (Cg * pcCQ δ * pcK0 A B) * x ^ (7*δ/300) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right hA_le (Real.exp_pos 1).le
    _ ≤ x ^ (7*δ/300) * x ^ (δ/75) := hfin

end Threshold

/-! ### T7: Markov bound and the four-event union -/

section Markov

open MeasureTheory Set Finset

theorem pc_markov_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {q T0 : ℝ} (hq : 0 < q)
    (hT : 0 < T0)
    (hbd : eLpNorm X (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (T0 / Real.exp 1)) :
    μ {ω | T0 ≤ |X ω|} ≤ ENNReal.ofReal (Real.exp (-q)) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hq1 : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcheb := mul_meas_ge_le_pow_eLpNorm' μ hq0 hq1 (f := X) (ENNReal.ofReal T0)
  rw [ENNReal.toReal_ofReal hq.le] at hcheb
  have hset : {ω | T0 ≤ |X ω|} = {ω | ENNReal.ofReal T0 ≤ ‖X ω‖ₑ} := by
    ext ω
    simp only [mem_setOf_eq]
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  rw [hset]
  have hpow : eLpNorm X (ENNReal.ofReal q) μ ^ q ≤
      (ENNReal.ofReal (T0 / Real.exp 1)) ^ q := ENNReal.rpow_le_rpow hbd hq.le
  rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hT.le (Real.exp_pos 1).le) hq.le] at hpow
  rw [ENNReal.ofReal_rpow_of_nonneg hT.le hq.le] at hcheb
  have hkey : ENNReal.ofReal (T0 ^ q) * μ {ω | ENNReal.ofReal T0 ≤ ‖X ω‖ₑ} ≤
      ENNReal.ofReal (T0 ^ q) * ENNReal.ofReal (Real.exp (-q)) := by
    refine hcheb.trans (hpow.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
    congr 1
    rw [Real.div_rpow hT.le (Real.exp_pos 1).le, Real.exp_one_rpow, Real.exp_neg,
      div_eq_mul_inv]
  have hne0 : ENNReal.ofReal (T0 ^ q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hT q)).ne'
  have hneT : ENNReal.ofReal (T0 ^ q) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hkey' : μ {ω | ENNReal.ofReal T0 ≤ ‖X ω‖ₑ} * ENNReal.ofReal (T0 ^ q) ≤
      ENNReal.ofReal (Real.exp (-q)) * ENNReal.ofReal (T0 ^ q) := by
    rw [mul_comm (μ {ω | ENNReal.ofReal T0 ≤ ‖X ω‖ₑ}), mul_comm (ENNReal.ofReal (Real.exp (-q)))]
    exact hkey
  exact (ENNReal.mul_le_mul_iff_left hne0 hneT).1 hkey'

/-- The exponential comparison of the four events. -/
theorem pc_four_exp {conf p : ℝ} (hp : 1 ≤ p) :
    4 * Real.exp (-((conf + 2) * p)) ≤ Real.exp (-(conf * p)) := by
  have he2 : (4:ℝ) ≤ Real.exp 2 := by
    have h1 : (2.7182818283:ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2]
    nlinarith
  have hsplit : Real.exp (-((conf + 2) * p)) = Real.exp (-(conf * p)) * Real.exp (-(2 * p)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp (-(2 * p)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
  have hprod : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexpPos : 0 < Real.exp (-(conf * p)) := Real.exp_pos _
  rw [hsplit]
  have h4 : 4 * Real.exp (-(2 * p)) ≤ 1 := by
    have : Real.exp (-2) * 4 ≤ Real.exp (-2) * Real.exp 2 :=
      mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le
    rw [hprod] at this
    nlinarith [Real.exp_pos (-2:ℝ)]
  calc 4 * (Real.exp (-(conf * p)) * Real.exp (-(2 * p)))
      = Real.exp (-(conf * p)) * (4 * Real.exp (-(2 * p))) := by ring
    _ ≤ Real.exp (-(conf * p)) * 1 := mul_le_mul_of_nonneg_left h4 hexpPos.le
    _ = Real.exp (-(conf * p)) := mul_one _

end Markov

/-! ### T7 (part 2): the two pair sums of one kernel -/

section KernelEvents

open MeasureTheory Set Finset

noncomputable def pcT0 (δ : ℝ) (N : ℕ) : ℝ :=
  likelihoodScale δ N * avgTau δ N * (N : ℝ) ^ (-(δ / 200))

theorem pc_weight_props {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun u : ℝ => 1 - u / τ) ∧ ∀ u ∈ Icc (0:ℝ) τ, |1 - u / τ| ≤ 1 := by
  refine ⟨by fun_prop, fun u hu => ?_⟩
  have h0 : 0 ≤ u / τ := div_nonneg hu.1 hτ.le
  have h1 : u / τ ≤ 1 := (div_le_one hτ).2 hu.2
  rw [abs_le]
  constructor <;> linarith

theorem pc_pairSum_meas {N : ℕ} {U : Phase → Phase → ℝ} (hU : Measurable (Function.uncurry U)) :
    Measurable (fun Z : Fin N → Phase => pairSum Finset.univ U Z) := by
  unfold pairSum
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Finset.measurable_sum _ fun j _ => ?_
  have hm : Measurable (fun Z : Fin N → Phase => (Z i, Z j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact hU.comp hm

theorem pc_kernel_events {T pad C c Cvis δ t : ℝ} {N : ℕ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hflow : ReferenceFlow T pad f φ)
    (hmap : ∀ s ∈ paddedWindow T pad, (markLaw f t).map (φ s t) = markLaw f s)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + avgTau δ N) ⊆ paddedWindow T pad)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) {confidence : ℝ} (hconf : 0 < confidence)
    (hτ1 : avgTau δ N ≤ 1) (hCvis : 0 < Cvis)
    (hV : ∀ r : ℝ, 0 < r → r ≤ avgTau δ N → ∀ z z' : Phase,
        (∫ u in Icc 0 (avgTau δ N), (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ 8 * r
          then min 1 (r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)) ≤ Cvis * r)
    (hN : 1 ≤ N) {K : Pos → Pos} {M : ℕ} {P : ℕ → Pos → Pos}
    (hK : ∀ x, K x = ∑ j ∈ range (M + 1), P j x)
    (hPc : ∀ j ∈ range (M + 1), Continuous (P j))
    (hPodd : ∀ j ∈ range (M + 1), ∀ x, P j (-x) = -P j x)
    (hPb : ∀ j ∈ range (M + 1), ∀ x, ‖P j x‖ ≤ 1 / (pcRad (coreRadius δ N) j) ^ 2)
    (hPs : ∀ j ∈ range (M + 1), ∀ x, 8 * pcRad (coreRadius δ N) j < ‖x‖ → P j x = 0)
    (hr : ∀ j ∈ range (M + 1), 0 < pcRad (coreRadius δ N) j)
    (hrτ : ∀ j ∈ range (M + 1), pcRad (coreRadius δ N) j ≤ avgTau δ N)
    (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {Mk : ℝ} (hKb : ∀ x, ‖K x‖ ≤ Mk)
    (hM0 : 0 ≤ Mk)
    (hthr : pcCg * ∑ j ∈ range (M + 1), pcBound (pcB C c Cvis)
        ((confidence + 2) * likelihoodScale δ N) (avgTau δ N) (pcRad (coreRadius δ N) j) N ≤
        pcT0 δ N / Real.exp 1) :
    Measurable (fun Z : Fin N → Phase => pairSum Finset.univ
        (fun z z' => charge N * ∫ u in Icc (0:ℝ) (avgTau δ N),
          (1 - u / avgTau δ N) * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) Z) ∧
    eLpNorm (fun Z : Fin N → Phase => pairSum Finset.univ
        (fun z z' => charge N * ∫ u in Icc (0:ℝ) (avgTau δ N),
          (1 - u / avgTau δ N) * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) Z)
      (ENNReal.ofReal ((confidence + 2) * likelihoodScale δ N))
      (Measure.pi fun _ : Fin N => markLaw f t) ≤ ENNReal.ofReal (pcT0 δ N / Real.exp 1) ∧
    Measurable (fun Z : Fin N → Phase => pairSum Finset.univ
        (fun z z' => charge N * ∫ u in Icc (0:ℝ) (avgTau δ N),
          (1:ℝ) * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) Z) ∧
    eLpNorm (fun Z : Fin N → Phase => pairSum Finset.univ
        (fun z z' => charge N * ∫ u in Icc (0:ℝ) (avgTau δ N),
          (1:ℝ) * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) Z)
      (ENNReal.ofReal ((confidence + 2) * likelihoodScale δ N))
      (Measure.pi fun _ : Fin N => markLaw f t) ≤ ENNReal.ofReal (pcT0 δ N / Real.exp 1) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hτ : 0 < avgTau δ N := by
    unfold avgTau
    exact Real.rpow_pos_of_pos (by linarith) _
  have hp1 : 1 ≤ likelihoodScale δ N := by
    unfold likelihoodScale
    exact Real.one_le_rpow hNr (by linarith)
  have hq : 2 ≤ (confidence + 2) * likelihoodScale δ N := by nlinarith
  obtain ⟨hwc, hw1⟩ := pc_weight_props hτ
  have hwc1 : Continuous (fun _ : ℝ => (1:ℝ)) := continuous_const
  have hw1' : ∀ u ∈ Icc (0:ℝ) (avgTau δ N), |(1:ℝ)| ≤ 1 := fun _ _ => by norm_num
  have hUP := tp_prim_measurable hf hKc hKodd (M := Mk) hKb hM0 hflow hτ ht hcov hwc
  have hUQ := tp_prim_measurable hf hKc hKodd (M := Mk) hKb hM0 hflow hτ ht hcov hwc1
  have hMP : Measurable (Function.uncurry (fun z z' => charge N * ∫ u in Icc (0:ℝ) (avgTau δ N),
      (1 - u / avgTau δ N) * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))) :=
    measurable_const.mul hUP
  have hMQ : Measurable (Function.uncurry (fun z z' => charge N * ∫ u in Icc (0:ℝ) (avgTau δ N),
      (1:ℝ) * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))) :=
    measurable_const.mul hUQ
  have hsum_eq : ∑ j ∈ range (M + 1), pcCg * pcBound (pcB C c Cvis)
      ((confidence + 2) * likelihoodScale δ N) (avgTau δ N) (pcRad (coreRadius δ N) j) N =
      pcCg * ∑ j ∈ range (M + 1), pcBound (pcB C c Cvis)
      ((confidence + 2) * likelihoodScale δ N) (avgTau δ N) (pcRad (coreRadius δ N) j) N :=
    (Finset.mul_sum _ _ _).symm
  have hPP := pc_moment_sum hf hflow hmap ht hcov hτ hτ1 hCvis hV hN hK hPc hPodd hPb hPs hr hrτ
    (r := fun j => pcRad (coreRadius δ N) j) (w := fun u => 1 - u / avgTau δ N) hwc hw1
    ((confidence + 2) * likelihoodScale δ N) hq
  have hPQ := pc_moment_sum hf hflow hmap ht hcov hτ hτ1 hCvis hV hN hK hPc hPodd hPb hPs hr hrτ
    (r := fun j => pcRad (coreRadius δ N) j) (w := fun _ => (1:ℝ)) hwc1 hw1'
    ((confidence + 2) * likelihoodScale δ N) hq
  have hbound : ENNReal.ofReal (∑ j ∈ range (M + 1), pcCg * pcBound (pcB C c Cvis)
      ((confidence + 2) * likelihoodScale δ N) (avgTau δ N) (pcRad (coreRadius δ N) j) N) ≤
      ENNReal.ofReal (pcT0 δ N / Real.exp 1) := by
    rw [hsum_eq]
    exact ENNReal.ofReal_le_ofReal hthr
  exact ⟨pc_pairSum_meas hMP, hPP.trans hbound, pc_pairSum_meas hMQ, hPQ.trans hbound⟩

end KernelEvents

/-! ### T7 (part 3): four events, the weight identity, thresholds -/

section Events

open MeasureTheory Set Finset

theorem pc_four_sets {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X1 X2 X3 X4 : Ω → ℝ} (h1 : Measurable X1) (h2 : Measurable X2) (h3 : Measurable X3)
    (h4 : Measurable X4) {q T0 : ℝ} (hq : 0 < q) (hT : 0 < T0)
    (b1 : eLpNorm X1 (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (T0 / Real.exp 1))
    (b2 : eLpNorm X2 (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (T0 / Real.exp 1))
    (b3 : eLpNorm X3 (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (T0 / Real.exp 1))
    (b4 : eLpNorm X4 (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (T0 / Real.exp 1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ μ Gᶜ ≤ ENNReal.ofReal (4 * Real.exp (-q)) ∧
      ∀ ω ∈ G, |X1 ω| < T0 ∧ |X2 ω| < T0 ∧ |X3 ω| < T0 ∧ |X4 ω| < T0 := by
  set B1 := {ω | T0 ≤ |X1 ω|} with hB1
  set B2 := {ω | T0 ≤ |X2 ω|} with hB2
  set B3 := {ω | T0 ≤ |X3 ω|} with hB3
  set B4 := {ω | T0 ≤ |X4 ω|} with hB4
  have m1 : MeasurableSet B1 := measurableSet_le measurable_const (continuous_abs.measurable.comp h1)
  have m2 : MeasurableSet B2 := measurableSet_le measurable_const (continuous_abs.measurable.comp h2)
  have m3 : MeasurableSet B3 := measurableSet_le measurable_const (continuous_abs.measurable.comp h3)
  have m4 : MeasurableSet B4 := measurableSet_le measurable_const (continuous_abs.measurable.comp h4)
  refine ⟨(B1 ∪ B2 ∪ B3 ∪ B4)ᶜ, ((((m1.union m2).union m3).union m4).compl), ?_, ?_⟩
  · rw [compl_compl]
    have e1 := pc_markov_bound μ h1 hq hT b1
    have e2 := pc_markov_bound μ h2 hq hT b2
    have e3 := pc_markov_bound μ h3 hq hT b3
    have e4 := pc_markov_bound μ h4 hq hT b4
    have he := (Real.exp_pos (-q)).le
    calc μ (B1 ∪ B2 ∪ B3 ∪ B4)
        ≤ μ (B1 ∪ B2 ∪ B3) + μ B4 := measure_union_le _ _
      _ ≤ (μ (B1 ∪ B2) + μ B3) + μ B4 := by
          gcongr
          exact measure_union_le _ _
      _ ≤ ((μ B1 + μ B2) + μ B3) + μ B4 := by
          gcongr
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-q)) + ENNReal.ofReal (Real.exp (-q)) +
            ENNReal.ofReal (Real.exp (-q)) + ENNReal.ofReal (Real.exp (-q)) := by
          gcongr
      _ = ENNReal.ofReal (4 * Real.exp (-q)) := by
          rw [← ENNReal.ofReal_add he he, ← ENNReal.ofReal_add (by positivity) he,
            ← ENNReal.ofReal_add (by positivity) he]
          congr 1
          ring
  · intro ω hω
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact not_le.1 fun h => hω (Or.inl (Or.inl (Or.inl h)))
    · exact not_le.1 fun h => hω (Or.inl (Or.inl (Or.inr h)))
    · exact not_le.1 fun h => hω (Or.inl (Or.inr h))
    · exact not_le.1 fun h => hω (Or.inr h)

theorem pc_B_eq {N : ℕ} {f : ℝ → Phase → ℝ} {K : Pos → Pos} {φ : ℝ → ℝ → Phase → Phase}
    {t τ : ℝ} (Z : Fin N → Phase) :
    pairSum Finset.univ (fun z z' => charge N * ∫ u in Icc (0:ℝ) τ,
        τ⁻¹ * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) Z =
      τ⁻¹ * pairSum Finset.univ (fun z z' => charge N * ∫ u in Icc (0:ℝ) τ,
        (1:ℝ) * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) Z := by
  unfold pairSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [one_mul, MeasureTheory.integral_const_mul]
  ring

theorem pc_small_power {b m : ℝ} (hb : b < 0) (hm : 0 < m) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 0 < x → x ^ b ≤ m := by
  refine ⟨(m⁻¹) ^ (1 / (-b)), fun x hx hx0 => ?_⟩
  have hm0 : 0 ≤ m⁻¹ := (inv_pos.2 hm).le
  have h1 : ((m⁻¹) ^ (1 / (-b))) ^ (-b) ≤ x ^ (-b) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hm0 _) hx (by linarith)
  have hb0 : -b ≠ 0 := (by linarith : (0:ℝ) < -b).ne'
  rw [← Real.rpow_mul hm0, show 1 / (-b) * (-b) = 1 by rw [one_div, inv_mul_cancel₀ hb0],
    Real.rpow_one] at h1
  have hxb : x ^ b = (x ^ (-b))⁻¹ := by
    rw [Real.rpow_neg hx0.le, inv_inv]
  rw [hxb]
  calc (x ^ (-b))⁻¹ ≤ (m⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hm) h1
    _ = m := inv_inv m

/-- The piece properties of a kernel at radius `pcRad (coreRadius δ N) j`. -/
def pcPieceProps (δ : ℝ) (N : ℕ) (M : ℕ) (P : ℕ → Pos → Pos) : Prop :=
  ∀ j ∈ range (M + 1), Continuous (P j) ∧ (∀ x, P j (-x) = -P j x) ∧
    (∀ x, ‖P j x‖ ≤ 1 / (pcRad (coreRadius δ N) j) ^ 2) ∧
    (∀ x, 8 * pcRad (coreRadius δ N) j < ‖x‖ → P j x = 0) ∧
    0 < pcRad (coreRadius δ N) j ∧ pcRad (coreRadius δ N) j < avgTau δ N

end Events

/-! ### T7 (part 4): the assembled statement -/

section Assembly

open MeasureTheory Set Finset

theorem pc_core {T pad C c confidence δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hconf : 0 < confidence) (hpad : 0 < pad) (K1 K2 : ℕ → Pos → Pos)
    (hK1 : ∀ N : ℕ, 2 ≤ N → Continuous (K1 N) ∧ (∀ x, K1 N (-x) = -K1 N x) ∧
      ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ x, ‖K1 N x‖ ≤ Mk)
    (hK2 : ∀ N : ℕ, 2 ≤ N → Continuous (K2 N) ∧ (∀ x, K2 N (-x) = -K2 N x) ∧
      ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ x, ‖K2 N x‖ ≤ Mk)
    (hpc : ∀ N : ℕ, 2 ≤ N → ∃ M : ℕ, ∃ P1 P2 : ℕ → Pos → Pos,
      (∀ x, K1 N x = ∑ j ∈ range (M + 1), P1 j x) ∧
      (∀ x, K2 N x = ∑ j ∈ range (M + 1), P2 j x) ∧
      pcPieceProps δ N M P1 ∧ pcPieceProps δ N M P2 ∧
      2 * avgTau δ N ≤ 2 ^ M * coreRadius δ N ∧ 2 ^ M * coreRadius δ N < 4 * avgTau δ N) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      (∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad, (markLaw f t).map (φ s t) = markLaw f s) →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
        (t ∈ Icc 0 T ∧ Icc t (t + avgTau δ N) ⊆ paddedWindow T pad ∧ 0 < avgTau δ N) ∧
        ∃ G : Set (Config N), MeasurableSet G ∧
          (Measure.pi fun _ : Fin N => markLaw f t) Gᶜ ≤
            ENNReal.ofReal (1 * Real.exp (-confidence * likelihoodScale δ N)) ∧
          ∀ Z ∈ G,
            (|pairSum Finset.univ (fun z z' => charge N * ∫ u in Icc (0:ℝ) (avgTau δ N),
                (1 - u / avgTau δ N) * centredScore f (K1 N) (t + u)
                  (φ (t + u) t z) (φ (t + u) t z')) Z| ≤
              likelihoodScale δ N * avgTau δ N * (N : ℝ) ^ (-(δ / 200))) ∧
            (|pairSum Finset.univ (fun z z' => charge N * ∫ u in Icc (0:ℝ) (avgTau δ N),
                (avgTau δ N)⁻¹ * centredScore f (K1 N) (t + u)
                  (φ (t + u) t z) (φ (t + u) t z')) Z| ≤
              likelihoodScale δ N * (N : ℝ) ^ (-(δ / 200))) ∧
            (|pairSum Finset.univ (fun z z' => charge N * ∫ u in Icc (0:ℝ) (avgTau δ N),
                (1 - u / avgTau δ N) * centredScore f (K2 N) (t + u)
                  (φ (t + u) t z) (φ (t + u) t z')) Z| ≤
              likelihoodScale δ N * avgTau δ N * (N : ℝ) ^ (-(δ / 200))) ∧
            (|pairSum Finset.univ (fun z z' => charge N * ∫ u in Icc (0:ℝ) (avgTau δ N),
                (avgTau δ N)⁻¹ * centredScore f (K2 N) (t + u)
                  (φ (t + u) t z) (φ (t + u) t z')) Z| ≤
              likelihoodScale δ N * (N : ℝ) ^ (-(δ / 200))) := by
  refine ⟨δ / 200, div_pos hδ (by norm_num), ?_⟩
  obtain ⟨Cvis, τ₀, hCvis, hτ₀, hVall⟩ := visit_bound_exists T pad C c 8 (by norm_num)
  have hA : 0 < confidence + 2 := by linarith
  obtain ⟨Nr, hNr⟩ := pc_main_real (A := confidence + 2) (B := pcB C c Cvis) (Cg := pcCg)
    hδ hδ' hA (pcB_nonneg hCvis) pcCg_pos.le
  have hmpos : 0 < min 1 (min τ₀ (pad / 2)) := lt_min one_pos (lt_min hτ₀ (by linarith))
  obtain ⟨X2, hX2⟩ := pc_small_power (b := -1/6 + δ/6) (m := min 1 (min τ₀ (pad / 2)))
    (by linarith) hmpos
  refine ⟨⌈max (max Nr X2) 2⌉₊, ?_⟩
  intro f hf φ hflow hmap N hN hN2 t ht
  have hxN : max (max Nr X2) 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.2 hN)
  have hx2 : (2:ℝ) ≤ N := (le_max_right _ _).trans hxN
  have hx1 : (1:ℝ) ≤ N := by linarith
  have hNpos : (0:ℝ) < N := by linarith
  have hXN : X2 ≤ (N : ℝ) := ((le_max_right Nr X2).trans (le_max_left _ 2)).trans hxN
  have hNrN : Nr ≤ (N : ℝ) := ((le_max_left Nr X2).trans (le_max_left _ 2)).trans hxN
  have hτsmall : avgTau δ N ≤ min 1 (min τ₀ (pad / 2)) := hX2 _ hXN hNpos
  have hτ1 : avgTau δ N ≤ 1 := hτsmall.trans (min_le_left _ _)
  have hτ0 : avgTau δ N ≤ τ₀ := hτsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτpad : avgTau δ N ≤ pad / 2 :=
    hτsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτpos : 0 < avgTau δ N := by
    unfold avgTau
    exact Real.rpow_pos_of_pos hNpos _
  have ht' : t ∈ paddedWindow T pad := Set.mem_Ioo.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcov : Icc t (t + avgTau δ N) ⊆ paddedWindow T pad := by
    intro s hs
    exact Set.mem_Ioo.2 ⟨by linarith [ht.1, hs.1], by linarith [hs.2, ht.2, hτpad, hpad]⟩
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht').1
  obtain ⟨hK1c, hK1o, Mk1, hMk1, hK1b⟩ := hK1 N hN2
  obtain ⟨hK2c, hK2o, Mk2, hMk2, hK2b⟩ := hK2 N hN2
  obtain ⟨M, P1, P2, hK1eq, hK2eq, hp1, hp2, hM, hM'⟩ := hpc N hN2
  have hV : ∀ r : ℝ, 0 < r → r ≤ avgTau δ N → ∀ z z' : Phase,
      (∫ u in Icc 0 (avgTau δ N), (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ 8 * r
        then min 1 (r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)) ≤ Cvis * r :=
    fun r hr0 hrle z z' => hVall f hf φ hflow t (avgTau δ N) r ht hcov hτpos hτ0 hr0 hrle z z'
  have hεpos : 0 < coreRadius δ N := by
    unfold coreRadius
    exact Real.rpow_pos_of_pos hNpos _
  have hradii : ∀ j ∈ range (M + 1), coreRadius δ N / 4 ≤ pcRad (coreRadius δ N) j ∧
      pcRad (coreRadius δ N) j ≤ avgTau δ N ∧ 0 < pcRad (coreRadius δ N) j := by
    intro j hj
    obtain ⟨_, _, _, _, hr0, hrτ⟩ := hp1 j hj
    refine ⟨?_, hrτ.le, hr0⟩
    have h2j : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have := mul_le_mul_of_nonneg_right h2j hεpos.le
    unfold pcRad
    linarith
  have hthr : pcCg * ∑ j ∈ range (M + 1), pcBound (pcB C c Cvis)
      ((confidence + 2) * likelihoodScale δ N) (avgTau δ N) (pcRad (coreRadius δ N) j) N ≤
      pcT0 δ N / Real.exp 1 := by
    have hM'' : (2:ℝ) ^ M * (N : ℝ) ^ (-2/3 + δ) < 4 * (N : ℝ) ^ (-1/6 + δ/6) := hM'
    exact hNr (N : ℝ) hNrN hx1 M hM'' (fun j => pcRad (coreRadius δ N) j)
      (fun j hj => hradii j hj)
  have hpl : 0 < likelihoodScale δ N := by
    unfold likelihoodScale
    exact Real.rpow_pos_of_pos hNpos _
  have hpl1 : 1 ≤ likelihoodScale δ N := by
    unfold likelihoodScale
    exact Real.one_le_rpow hx1 (by linarith)
  have hq : 0 < (confidence + 2) * likelihoodScale δ N := mul_pos hA hpl
  have hTpos : 0 < pcT0 δ N := by
    unfold pcT0 avgTau
    exact mul_pos (mul_pos hpl hτpos) (Real.rpow_pos_of_pos hNpos _)
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hmP1, hbP1, hmQ1, hbQ1⟩ := pc_kernel_events (f := f) hf hflow (hmap t ht') ht' hcov hδ hδ'
    hconf hτ1 hCvis hV hN1 (K := K1 N) (M := M) (P := P1) hK1eq
    (fun j hj => (hp1 j hj).1) (fun j hj => (hp1 j hj).2.1) (fun j hj => (hp1 j hj).2.2.1)
    (fun j hj => (hp1 j hj).2.2.2.1) (fun j hj => (hp1 j hj).2.2.2.2.1)
    (fun j hj => ((hp1 j hj).2.2.2.2.2).le) hK1c hK1o hK1b hMk1 hthr
  obtain ⟨hmP2, hbP2, hmQ2, hbQ2⟩ := pc_kernel_events (f := f) hf hflow (hmap t ht') ht' hcov hδ hδ'
    hconf hτ1 hCvis hV hN1 (K := K2 N) (M := M) (P := P2) hK2eq
    (fun j hj => (hp2 j hj).1) (fun j hj => (hp2 j hj).2.1) (fun j hj => (hp2 j hj).2.2.1)
    (fun j hj => (hp2 j hj).2.2.2.1) (fun j hj => (hp2 j hj).2.2.2.2.1)
    (fun j hj => ((hp2 j hj).2.2.2.2.2).le) hK2c hK2o hK2b hMk2 hthr
  obtain ⟨G, hGm, hGμ, hGb⟩ := pc_four_sets (Measure.pi fun _ : Fin N => markLaw f t)
    hmP1 hmQ1 hmP2 hmQ2 hq hTpos hbP1 hbQ1 hbP2 hbQ2
  refine ⟨⟨ht, hcov, hτpos⟩, G, hGm, ?_, ?_⟩
  · refine hGμ.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [one_mul, neg_mul]
    exact pc_four_exp hpl1
  · intro Z hZ
    obtain ⟨h1, h2, h3, h4⟩ := hGb Z hZ
    refine ⟨h1.le, ?_, h3.le, ?_⟩
    · rw [pc_B_eq Z, abs_mul, abs_of_pos (inv_pos.2 hτpos)]
      have hfac : (avgTau δ N)⁻¹ * pcT0 δ N = likelihoodScale δ N * (N : ℝ) ^ (-(δ / 200)) := by
        unfold pcT0
        field_simp
      calc (avgTau δ N)⁻¹ * |_| ≤ (avgTau δ N)⁻¹ * pcT0 δ N :=
            mul_le_mul_of_nonneg_left h2.le (inv_nonneg.2 hτpos.le)
        _ = likelihoodScale δ N * (N : ℝ) ^ (-(δ / 200)) := hfac
    · rw [pc_B_eq Z, abs_mul, abs_of_pos (inv_pos.2 hτpos)]
      have hfac : (avgTau δ N)⁻¹ * pcT0 δ N = likelihoodScale δ N * (N : ℝ) ^ (-(δ / 200)) := by
        unfold pcT0
        field_simp
      calc (avgTau δ N)⁻¹ * |_| ≤ (avgTau δ N)⁻¹ * pcT0 δ N :=
            mul_le_mul_of_nonneg_left h4.le (inv_nonneg.2 hτpos.le)
        _ = likelihoodScale δ N * (N : ℝ) ^ (-(δ / 200)) := hfac

end Assembly

/-! ### T8: generic decomposition data for the near and middle kernels -/

section Wire

open MeasureTheory Set Finset

theorem pc_pos_radius {δ : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    0 < coreRadius δ N ∧ 0 < avgTau δ N ∧ 0 < radiusR δ N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold coreRadius avgTau radiusR
  exact ⟨Real.rpow_pos_of_pos hN0 _, Real.rpow_pos_of_pos hN0 _, Real.rpow_pos_of_pos hN0 _⟩

theorem pc_eps_le_tau {δ : ℝ} (hδ' : δ ≤ 1/100) {N : ℕ} (hN : 1 ≤ N) :
    coreRadius δ N ≤ avgTau δ N := by
  unfold coreRadius avgTau
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)

theorem pc_radiusR_le_tau {δ : ℝ} (hδ : 0 ≤ δ) {N : ℕ} (hN : 1 ≤ N) :
    radiusR δ N ≤ avgTau δ N := by
  unfold radiusR avgTau
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)

theorem pc_M_exists {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (h : ε < 2 * τ) :
    ∃ M : ℕ, 2 * τ ≤ 2 ^ M * ε ∧ 2 ^ M * ε < 4 * τ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * τ / ε) (by norm_num : (1:ℝ) < 2)
  have hex : ∃ M : ℕ, 2 * τ ≤ 2 ^ M * ε := ⟨n, ((div_lt_iff₀ hε).1 hn).le⟩
  obtain ⟨M, hM, hMmin⟩ : ∃ M : ℕ, 2 * τ ≤ 2 ^ M * ε ∧ ∀ m < M, ¬ (2 * τ ≤ 2 ^ m * ε) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hM0 : M ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hM
    linarith
  obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM0
  have hlt : ¬ (2 * τ ≤ 2 ^ M' * ε) := hMmin M' (Nat.lt_succ_self M')
  push_neg at hlt
  refine ⟨M' + 1, hM, ?_⟩
  have e : (2:ℝ) ^ (M' + 1) * ε = 2 * (2 ^ M' * ε) := by ring
  rw [e]
  linarith

theorem pc_outer_zero {χ : ℝ → ℝ} (hχ : PCRadial χ) {a s : ℝ} (ha : 0 < a) (h : 2 * a ≤ s) :
    χ (s / a) = 0 := by
  apply hχ.outer
  rw [ge_iff_le, le_div_iff₀ ha]
  linarith

theorem pc_coreForce_data {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) :
    Continuous (coreForce ε σ) ∧ ∀ x, ‖coreForce ε σ x‖ ≤ 1 / ε ^ 2 := by
  obtain ⟨hc, hb⟩ := coreForce_bound hε hσ hσ'
  refine ⟨hc, fun x => (hb x).trans (le_of_eq ?_)⟩
  rw [Real.rpow_neg hε.le, Real.rpow_two, one_div]

theorem pc_kernel_props {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) {g : Pos → ℝ}
    (hgc : Continuous g) (hgr : ∀ x, g (-x) = g x) (hgb : ∀ x, |g x| ≤ 1) :
    Continuous (fun x => g x • coreForce ε σ x) ∧
    (∀ x, g (-x) • coreForce ε σ (-x) = -(g x • coreForce ε σ x)) ∧
    ∀ x, ‖g x • coreForce ε σ x‖ ≤ 1 / ε ^ 2 := by
  obtain ⟨hcc, hce⟩ := pc_coreForce_data hε hσ hσ'
  refine ⟨hgc.smul hcc, fun x => ?_, fun x => ?_⟩
  · rw [hgr x, coreForce_odd, smul_neg]
  · rw [norm_smul, Real.norm_eq_abs]
    calc |g x| * ‖coreForce ε σ x‖ ≤ 1 * (1 / ε ^ 2) :=
          mul_le_mul (hgb x) (hce x) (norm_nonneg _) zero_le_one
      _ = 1 / ε ^ 2 := one_mul _

theorem pc_family {χ : ℝ → ℝ} {δ σ : ℝ} {N : ℕ} (hχ : PCRadial χ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ / 2) (hN : 1 ≤ N) {g : Pos → ℝ} (hgc : Continuous g)
    (hgr : ∀ x, g (-x) = g x) (hgb : ∀ x, |g x| ≤ 1)
    (hgs : ∀ x, 2 * avgTau δ N ≤ ‖x‖ → g x = 0) (M : ℕ)
    (hM : 2 * avgTau δ N ≤ 2 ^ M * coreRadius δ N)
    (hM' : 2 ^ M * coreRadius δ N < 4 * avgTau δ N) :
    ∃ P : ℕ → Pos → Pos, (∀ x, g x • coreForce (coreRadius δ N) σ x =
        ∑ j ∈ range (M + 1), P j x) ∧ pcPieceProps δ N M P := by
  obtain ⟨hε, -, -⟩ := pc_pos_radius (δ := δ) hN
  obtain ⟨hcc, hce⟩ := pc_coreForce_data hε hσ (by linarith)
  obtain ⟨P, hP, hPp⟩ := pc_split hχ hε hσ (by linarith) hM hM' g hgc hgr hgb hgs
    (coreForce (coreRadius δ N) σ) hcc (fun x => coreForce_odd _ _ x) hce
    (fun x hx => pc_coreForce_inv_sq hε hσ (by linarith) x hx)
  exact ⟨P, hP, hPp⟩

theorem pc_g_near {χ : ℝ → ℝ} (hχ : PCRadial χ) {δ : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hN : 1 ≤ N) :
    Continuous (fun x : Pos => χ (‖x‖ / radiusR δ N)) ∧
    (∀ x : Pos, χ (‖-x‖ / radiusR δ N) = χ (‖x‖ / radiusR δ N)) ∧
    (∀ x : Pos, |χ (‖x‖ / radiusR δ N)| ≤ 1) ∧
    (∀ x : Pos, 2 * avgTau δ N ≤ ‖x‖ → χ (‖x‖ / radiusR δ N) = 0) := by
  have hR := (pc_pos_radius (δ := δ) hN).2.2
  have hRt := pc_radiusR_le_tau hδ hN
  refine ⟨hχ.smooth.continuous.comp (continuous_norm.div_const _),
    fun x => by rw [norm_neg], fun x => ?_, fun x hx => pc_outer_zero hχ hR (by linarith)⟩
  rw [abs_le]
  constructor <;> linarith [(hχ.range (‖x‖ / radiusR δ N)).1, (hχ.range (‖x‖ / radiusR δ N)).2]

theorem pc_g_middle {χ : ℝ → ℝ} (hχ : PCRadial χ) {δ : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hN : 1 ≤ N) :
    Continuous (fun x : Pos => χ (‖x‖ / avgTau δ N) - χ (‖x‖ / radiusR δ N)) ∧
    (∀ x : Pos, χ (‖-x‖ / avgTau δ N) - χ (‖-x‖ / radiusR δ N) =
      χ (‖x‖ / avgTau δ N) - χ (‖x‖ / radiusR δ N)) ∧
    (∀ x : Pos, |χ (‖x‖ / avgTau δ N) - χ (‖x‖ / radiusR δ N)| ≤ 1) ∧
    (∀ x : Pos, 2 * avgTau δ N ≤ ‖x‖ →
      χ (‖x‖ / avgTau δ N) - χ (‖x‖ / radiusR δ N) = 0) := by
  have hR := (pc_pos_radius (δ := δ) hN).2.2
  have hτ := (pc_pos_radius (δ := δ) hN).2.1
  have hRt := pc_radiusR_le_tau hδ hN
  refine ⟨(hχ.smooth.continuous.comp (continuous_norm.div_const _)).sub
      (hχ.smooth.continuous.comp (continuous_norm.div_const _)),
    fun x => by rw [norm_neg], fun x => ?_, fun x hx => ?_⟩
  · rw [abs_le]
    constructor <;> linarith [(hχ.range (‖x‖ / avgTau δ N)).1, (hχ.range (‖x‖ / avgTau δ N)).2,
      (hχ.range (‖x‖ / radiusR δ N)).1, (hχ.range (‖x‖ / radiusR δ N)).2]
  · rw [pc_outer_zero hχ hτ hx, pc_outer_zero hχ hR (by linarith)]
    norm_num

end Wire

end RepulsiveChaos
