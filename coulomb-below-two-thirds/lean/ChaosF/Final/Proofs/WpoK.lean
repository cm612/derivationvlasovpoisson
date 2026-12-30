module

public import ChaosF.Final.Proofs.WpoJ
public import ChaosF.Final.Proofs.WeaMain
public import ChaosF.Final.Proofs.ThcCont
public import ChaosF.Final.Proofs.WpoC
public import ChaosF.Section2.Proofs.LikStopTimeFacts

/-! # Job WPO, step K: the centred pair sum of the mollified test is close to that of the test

`wpo_Q_close`: for a datum `f`, a `WeakTest` `φ`, a mollifier `η` of support radius `δ` and `t ∈ [0,T]`,
`|weaQ (φ^δ) t Z - weaQ φ t Z| ≤ C_N δ` for all configurations `Z` (`C_N = 16 N ε^{-2} ‖wpoRestrL‖ K`, `ε = N^{-β}`).

Route: the centred kernel is bounded linearly (`wpo_centred_bound`, `wpo_centred_sub`); the pair kernel difference is
bounded by `‖K_ε‖ · 2 · sup|∇_vφ^δ - ∇_vφ|` (`wpo_pair_diff`); the pair sum has `N²` terms with weight `1/N`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff

section Cen

variable {f : Phase → ℝ}

/-- A bounded kernel integrated against a probability density is bounded. -/
theorem wpo_inner_bound {M : ℝ} (hf0 : ∀ w, 0 ≤ f w) (hfi : Integrable f) (hf1 : ∫ w, f w = 1)
    {g : Phase → Phase → ℝ} (hgb : ∀ a b, |g a b| ≤ M) (a : Phase) :
    ‖∫ w, g a w * f w‖ ≤ M := by
  have hpt : ∀ w, ‖g a w * f w‖ ≤ M * f w := fun w => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf0 w)]
    exact mul_le_mul_of_nonneg_right (hgb a w) (hf0 w)
  have h := norm_integral_le_of_norm_le (hfi.const_mul M) (Eventually.of_forall hpt)
  rwa [integral_const_mul, hf1, mul_one] at h

/-- The outer weight of the double integral is bounded by `M f(w)`. -/
theorem wpo_outer_bound {M : ℝ} (hf0 : ∀ w, 0 ≤ f w) (hfi : Integrable f) (hf1 : ∫ w, f w = 1)
    {g : Phase → Phase → ℝ} (hgb : ∀ a b, |g a b| ≤ M) (w : Phase) :
    ‖∫ w', g w w' * f w * f w'‖ ≤ M * f w := by
  have hpt : ∀ w', ‖g w w' * f w * f w'‖ ≤ (M * f w) * f w' := fun w' => by
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf0 w),
      abs_of_nonneg (hf0 w')]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hgb w w') (hf0 w)) (hf0 w')
  have h := norm_integral_le_of_norm_le (hfi.const_mul (M * f w)) (Eventually.of_forall hpt)
  rwa [integral_const_mul, hf1, mul_one] at h

/-- The doubly centred kernel of a bounded kernel is bounded by `4M`. -/
theorem wpo_centred_bound {M : ℝ} (hf0 : ∀ w, 0 ≤ f w) (hfi : Integrable f) (hf1 : ∫ w, f w = 1)
    {g : Phase → Phase → ℝ} (hgb : ∀ a b, |g a b| ≤ M) (z z' : Phase) :
    ‖weaCentred f g z z'‖ ≤ 4 * M := by
  have h1 : ‖g z z'‖ ≤ M := by rw [Real.norm_eq_abs]; exact hgb z z'
  have h2 : ‖∫ w, g z w * f w‖ ≤ M := wpo_inner_bound hf0 hfi hf1 hgb z
  have h3 : ‖∫ w, g w z' * f w‖ ≤ M := wpo_inner_bound hf0 hfi hf1 (fun a b => hgb b a) z'
  have h4 : ‖∫ w, ∫ w', g w w' * f w * f w'‖ ≤ M := by
    have h := norm_integral_le_of_norm_le (hfi.const_mul M)
      (Eventually.of_forall fun w => wpo_outer_bound hf0 hfi hf1 hgb w)
    rwa [integral_const_mul, hf1, mul_one] at h
  unfold weaCentred
  have e1 := norm_add_le (g z z' - (∫ w, g z w * f w) - (∫ w, g w z' * f w)) (∫ w, ∫ w', g w w' * f w * f w')
  have e2 := norm_sub_le (g z z' - (∫ w, g z w * f w)) (∫ w, g w z' * f w)
  have e3 := norm_sub_le (g z z') (∫ w, g z w * f w)
  refine e1.trans ((add_le_add (e2.trans (add_le_add (e3.trans (add_le_add h1 h2)) h3)) h4).trans ?_)
  exact le_of_eq (by ring)

/-- Integrability of the row `w ↦ g z w f(w)` of a continuous bounded kernel. -/
theorem wpo_row_int {M0 : ℝ} (hf0 : ∀ w, 0 ≤ f w) (hfc : Continuous f) (hfi : Integrable f)
    {g : Phase → Phase → ℝ} (hgc : Continuous fun q : Phase × Phase => g q.1 q.2)
    (hgb : ∀ a b, |g a b| ≤ M0) (z : Phase) :
    Integrable (fun w => g z w * f w) := by
  have hm : Continuous (fun w => g z w * f w) :=
    ((hgc.comp (continuous_const.prodMk continuous_id)).mul hfc)
  refine Integrable.mono' (hfi.const_mul M0) hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 w)]
  exact mul_le_mul_of_nonneg_right (hgb z w) (hf0 w)

/-- Integrability of the column `w ↦ g w z' f(w)` of a continuous bounded kernel. -/
theorem wpo_col_int {M0 : ℝ} (hf0 : ∀ w, 0 ≤ f w) (hfc : Continuous f) (hfi : Integrable f)
    {g : Phase → Phase → ℝ} (hgc : Continuous fun q : Phase × Phase => g q.1 q.2)
    (hgb : ∀ a b, |g a b| ≤ M0) (z' : Phase) :
    Integrable (fun w => g w z' * f w) := by
  have hm : Continuous (fun w => g w z' * f w) :=
    ((hgc.comp (continuous_id.prodMk continuous_const)).mul hfc)
  refine Integrable.mono' (hfi.const_mul M0) hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 w)]
  exact mul_le_mul_of_nonneg_right (hgb w z') (hf0 w)

/-- Integrability of the inner weight `w' ↦ g w w' f(w) f(w')`. -/
theorem wpo_inner_int {M0 : ℝ} (hf0 : ∀ w, 0 ≤ f w) (hfc : Continuous f) (hfi : Integrable f)
    {g : Phase → Phase → ℝ} (hgc : Continuous fun q : Phase × Phase => g q.1 q.2)
    (hgb : ∀ a b, |g a b| ≤ M0) (w : Phase) :
    Integrable (fun w' => g w w' * f w * f w') := by
  have hm : Continuous (fun w' => g w w' * f w * f w') :=
    (((hgc.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul hfc)
  refine Integrable.mono' (hfi.const_mul (M0 * f w)) hm.aestronglyMeasurable (Eventually.of_forall fun w' => ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf0 w),
    abs_of_nonneg (hf0 w')]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hgb w w') (hf0 w)) (hf0 w')

/-- Integrability of the outer weight `w ↦ ∫ g w w' f(w) f(w') dw'`. -/
theorem wpo_outer_int {M0 : ℝ} (hf0 : ∀ w, 0 ≤ f w) (hfc : Continuous f) (hfi : Integrable f) (hf1 : ∫ w, f w = 1)
    {g : Phase → Phase → ℝ} (hgc : Continuous fun q : Phase × Phase => g q.1 q.2)
    (hgb : ∀ a b, |g a b| ≤ M0) :
    Integrable (fun w => ∫ w', g w w' * f w * f w') := by
  have hF : Continuous (fun q : Phase × Phase => g q.1 q.2 * f q.1 * f q.2) :=
    ((hgc.mul (hfc.comp continuous_fst)).mul (hfc.comp continuous_snd))
  refine Integrable.mono' (hfi.const_mul M0) (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
    (Eventually.of_forall fun w => wpo_outer_bound hf0 hfi hf1 hgb w)

/-- The doubly centred kernel is linear in the kernel (for continuous bounded kernels). -/
theorem wpo_centred_sub {M0 : ℝ} (hf0 : ∀ w, 0 ≤ f w) (hfc : Continuous f) (hfi : Integrable f) (hf1 : ∫ w, f w = 1)
    {g1 g2 : Phase → Phase → ℝ} (hg1 : Continuous fun q : Phase × Phase => g1 q.1 q.2)
    (hg2 : Continuous fun q : Phase × Phase => g2 q.1 q.2)
    (hb1 : ∀ a b, |g1 a b| ≤ M0) (hb2 : ∀ a b, |g2 a b| ≤ M0) (z z' : Phase) :
    weaCentred f g1 z z' - weaCentred f g2 z z' = weaCentred f (fun a b => g1 a b - g2 a b) z z' := by
  have hA : (∫ w, g1 z w * f w) - ∫ w, g2 z w * f w = ∫ w, (g1 z w - g2 z w) * f w := by
    rw [← integral_sub (wpo_row_int hf0 hfc hfi hg1 hb1 z) (wpo_row_int hf0 hfc hfi hg2 hb2 z)]
    congr 1
    funext w
    ring
  have hB : (∫ w, g1 w z' * f w) - ∫ w, g2 w z' * f w = ∫ w, (g1 w z' - g2 w z') * f w := by
    rw [← integral_sub (wpo_col_int hf0 hfc hfi hg1 hb1 z') (wpo_col_int hf0 hfc hfi hg2 hb2 z')]
    congr 1
    funext w
    ring
  have hC : (∫ w, ∫ w', g1 w w' * f w * f w') - ∫ w, ∫ w', g2 w w' * f w * f w' =
      ∫ w, ∫ w', (g1 w w' - g2 w w') * f w * f w' := by
    rw [← integral_sub (wpo_outer_int hf0 hfc hfi hf1 hg1 hb1) (wpo_outer_int hf0 hfc hfi hf1 hg2 hb2)]
    congr 1
    funext w
    rw [← integral_sub (wpo_inner_int hf0 hfc hfi hg1 hb1 w) (wpo_inner_int hf0 hfc hfi hg2 hb2 w)]
    congr 1
    funext w'
    ring
  unfold weaCentred
  dsimp only
  linarith [hA, hB, hC]

end Cen

/-- The pair kernel of a bounded field is bounded by `Mk · 2 Bd`. -/
theorem wpo_pair_bound {K : Pos → Pos} {Mk Bd : ℝ} (hMk : 0 ≤ Mk) (hKb : ∀ x, ‖K x‖ ≤ Mk)
    {A : Phase → Pos} (hA : ∀ z, ‖A z‖ ≤ Bd) (a b : Phase) :
    |inner ℝ (K (a.1 - b.1)) (A a - A b)| ≤ Mk * (2 * Bd) := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul (hKb _) ((norm_sub_le _ _).trans (by linarith [hA a, hA b])) (norm_nonneg _) hMk

/-- The difference of the pair kernels of two fields with `‖A₁ - A₂‖ ≤ D` is bounded by `Mk · 2 D`. -/
theorem wpo_pair_diff {K : Pos → Pos} {Mk D : ℝ} (hMk : 0 ≤ Mk) (hKb : ∀ x, ‖K x‖ ≤ Mk)
    {A1 A2 : Phase → Pos} (hd : ∀ z, ‖A1 z - A2 z‖ ≤ D) (a b : Phase) :
    |inner ℝ (K (a.1 - b.1)) (A1 a - A1 b) - inner ℝ (K (a.1 - b.1)) (A2 a - A2 b)| ≤ Mk * (2 * D) := by
  rw [← inner_sub_right]
  have e : A1 a - A1 b - (A2 a - A2 b) = (A1 a - A2 a) - (A1 b - A2 b) := by abel
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul (hKb _) ((norm_sub_le _ _).trans (by linarith [hd a, hd b])) (norm_nonneg _) hMk

/-- A double sum of terms bounded by `c` over `Fin N × Fin N` is bounded by `N²c`. -/
theorem wpo_double_sum_bound {N : ℕ} (t : Fin N → Fin N → ℝ) {c : ℝ} (h : ∀ i j, |t i j| ≤ c) :
    |∑ i, ∑ j, t i j| ≤ N * (N * c) := by
  calc |∑ i, ∑ j, t i j| ≤ ∑ i, |∑ j, t i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |t i j| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, c := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = N * (N * c) := by simp [Finset.sum_const, Finset.card_univ]

/-- `wpo_Q_close`: the centred pair sum of the mollified test is `C_N δ`-close to that of the test. -/
theorem wpo_Q_close (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ K : ℝ} {f φ : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ) {N : ℕ} (hN : 1 ≤ N)
    {η : Phase → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) (hη0 : ∀ y, 0 ≤ η y)
    (hint : ∫ y : Phase, η y = 1) {δ : ℝ} (hδ : 0 ≤ δ) (hsupp : ∀ y : Phase, δ < ‖y‖ → η y = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) (Z : Config N) :
    |weaQ ζ β f (fun s => wpo_mol (φ s) η) t Z - weaQ ζ β f φ t Z| ≤
      16 * (N : ℝ) * (coreRadius β N) ^ (-2 : ℝ) * ‖wpoRestrL‖ * K * δ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := by unfold coreRadius; exact Real.rpow_pos_of_pos hNpos _
  have hmem : t ∈ paddedWindow T pad := ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hKpos : 0 ≤ K := hφ.K_pos.le
  have hC1 : 0 ≤ ‖wpoRestrL‖ := by positivity
  have hψ4 : ContDiff ℝ 4 (φ t) := hφ.smooth_phase t hmem
  have hdiff' : Differentiable ℝ (φ t) := hψ4.differentiable (by norm_num)
  have hbd1 : ∀ w, ‖fderiv ℝ (φ t) w‖ ≤ K := fun w => by
    have h := hφ.bounded t hmem w 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at h
  -- the density at time t
  have hf0 : ∀ w, 0 ≤ f t w := fun w => (hf.positive t hmem w).le
  have hfc : Continuous (f t) := wea_slice_cont hf hmem
  have hfi : Integrable (f t) := (hf.probability t hmem).1
  have hf1 : ∫ w, f t w = 1 := (hf.probability t hmem).2
  -- the mollified velocity gradient and the velocity gradient
  have hdiffm : Differentiable ℝ (wpo_mol (φ t) η) :=
    (wpo_mol_contDiff hη hηc hψ4.continuous).differentiable (by simp)
  have hA1 : Continuous (velocityGrad (fun s => wpo_mol (φ s) η) t) := by
    have h := wpo_velGrad_cont hφ hη hηc
    have hmap : Continuous fun z : Phase => (t, z) := continuous_const.prodMk continuous_id
    exact h.comp_continuous hmap (fun z => ⟨hmem, mem_univ _⟩)
  have hA2 : Continuous (velocityGrad φ t) := by
    have e : velocityGrad φ t = fun z => (InnerProductSpace.toDual ℝ Pos).symm (wpoRestrL (fderiv ℝ (φ t) z)) :=
      funext fun z => wpo_velGrad_eq _ hdiff' z
    rw [e]
    exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp
      (wpoRestrL.continuous.comp (hψ4.continuous_fderiv (by norm_num)))
  have hv2 : ∀ z, ‖velocityGrad φ t z‖ ≤ ‖wpoRestrL‖ * K := by
    intro z
    have e := wpo_velGrad_eq _ hdiff' z
    unfold velocityGrad
    rw [e, LinearIsometryEquiv.norm_map]
    exact (wpoRestrL.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbd1 z) hC1)
  have hv1 : ∀ z, ‖velocityGrad (fun s => wpo_mol (φ s) η) t z‖ ≤ ‖wpoRestrL‖ * K := by
    intro z
    have h := wpo_jets hφ hη hηc hη0 hint hmem z 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h
    have e := wpo_velGrad_eq _ hdiffm z
    show ‖gradient (fun v : Pos => wpo_mol (φ t) η (z.1, v)) z.2‖ ≤ ‖wpoRestrL‖ * K
    rw [e]
    exact h
  have hd : ∀ z, ‖velocityGrad (fun s => wpo_mol (φ s) η) t z - velocityGrad φ t z‖ ≤
      ‖wpoRestrL‖ * (K * δ) := fun z => wpo_grad_close hφ hη hηc hη0 hint hsupp hmem z
  -- kernel bounds
  have hKc : Continuous (coreForce ζ (coreRadius β N)) := thc_coreForce_cont hζ hε
  have hKb : ∀ x, ‖coreForce ζ (coreRadius β N) x‖ ≤ 2 * (coreRadius β N) ^ (-2 : ℝ) :=
    fun x => wpo_coreForce_bound hζ hε x
  have hMk : 0 ≤ 2 * (coreRadius β N) ^ (-2 : ℝ) := by
    have := Real.rpow_nonneg hε.le (-2 : ℝ); linarith
  have hg1c : Continuous fun q : Phase × Phase =>
      weaPairKernel ζ β N (velocityGrad (fun s => wpo_mol (φ s) η) t) q.1 q.2 := by
    unfold weaPairKernel
    exact (hKc.comp (continuous_fst.fst.sub continuous_snd.fst)).inner
      ((hA1.comp continuous_fst).sub (hA1.comp continuous_snd))
  have hg2c : Continuous fun q : Phase × Phase => weaPairKernel ζ β N (velocityGrad φ t) q.1 q.2 := by
    unfold weaPairKernel
    exact (hKc.comp (continuous_fst.fst.sub continuous_snd.fst)).inner
      ((hA2.comp continuous_fst).sub (hA2.comp continuous_snd))
  have hb1 : ∀ a b, |weaPairKernel ζ β N (velocityGrad (fun s => wpo_mol (φ s) η) t) a b| ≤
      (2 * (coreRadius β N) ^ (-2 : ℝ)) * (2 * (‖wpoRestrL‖ * K)) := fun a b => by
    unfold weaPairKernel
    exact wpo_pair_bound hMk hKb hv1 a b
  have hb2 : ∀ a b, |weaPairKernel ζ β N (velocityGrad φ t) a b| ≤
      (2 * (coreRadius β N) ^ (-2 : ℝ)) * (2 * (‖wpoRestrL‖ * K)) := fun a b => by
    unfold weaPairKernel
    exact wpo_pair_bound hMk hKb hv2 a b
  -- the difference bound
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = ‖wpoRestrL‖ * (K * δ) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (2 * (coreRadius β N) ^ (-2 : ℝ)) * (2 * D) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; exact mul_nonneg hC1 (mul_nonneg hKpos hδ)
  have hM0 : 0 ≤ M := by rw [hMdef]; exact mul_nonneg hMk (by linarith)
  have hb12 : ∀ a b, |weaPairKernel ζ β N (velocityGrad (fun s => wpo_mol (φ s) η) t) a b -
      weaPairKernel ζ β N (velocityGrad φ t) a b| ≤ M := fun a b => by
    rw [hMdef]
    unfold weaPairKernel
    exact wpo_pair_diff hMk hKb (fun z => by rw [hDdef]; exact hd z) a b
  have hcen : ∀ z z', |weaCentred (f t) (weaPairKernel ζ β N (velocityGrad (fun s => wpo_mol (φ s) η) t)) z z' -
      weaCentred (f t) (weaPairKernel ζ β N (velocityGrad φ t)) z z'| ≤ 4 * M := by
    intro z z'
    rw [wpo_centred_sub hf0 hfc hfi hf1 hg1c hg2c hb1 hb2 z z', ← Real.norm_eq_abs]
    exact wpo_centred_bound hf0 hfi hf1 hb12 z z'
  have htb : ∀ i j : Fin N,
      |(if i < j then weaCentred (f t) (weaPairKernel ζ β N (velocityGrad (fun s => wpo_mol (φ s) η) t)) (Z i) (Z j)
          else 0) -
        (if i < j then weaCentred (f t) (weaPairKernel ζ β N (velocityGrad φ t)) (Z i) (Z j) else 0)| ≤ 4 * M := by
    intro i j
    split_ifs with h
    · exact hcen (Z i) (Z j)
    · simp only [sub_self, abs_zero]
      linarith
  have hdiffQ : weaQ ζ β f (fun s => wpo_mol (φ s) η) t Z - weaQ ζ β f φ t Z =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        ((if i < j then weaCentred (f t) (weaPairKernel ζ β N (velocityGrad (fun s => wpo_mol (φ s) η) t)) (Z i) (Z j)
          else 0) -
        (if i < j then weaCentred (f t) (weaPairKernel ζ β N (velocityGrad φ t)) (Z i) (Z j) else 0)) := by
    unfold weaQ
    simp only [Finset.sum_sub_distrib, mul_sub]
  have hS := wpo_double_sum_bound _ htb
  rw [hdiffQ, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))]
  calc (N : ℝ)⁻¹ * |∑ i : Fin N, ∑ j : Fin N,
        ((if i < j then weaCentred (f t) (weaPairKernel ζ β N (velocityGrad (fun s => wpo_mol (φ s) η) t)) (Z i) (Z j)
          else 0) -
        (if i < j then weaCentred (f t) (weaPairKernel ζ β N (velocityGrad φ t)) (Z i) (Z j) else 0))|
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((N : ℝ) * (4 * M))) :=
        mul_le_mul_of_nonneg_left hS (inv_nonneg.2 (Nat.cast_nonneg N))
    _ = 16 * (N : ℝ) * (coreRadius β N) ^ (-2 : ℝ) * ‖wpoRestrL‖ * K * δ := by
        rw [hMdef, hDdef]
        field_simp
        ring

end ChaosF.Proofs
