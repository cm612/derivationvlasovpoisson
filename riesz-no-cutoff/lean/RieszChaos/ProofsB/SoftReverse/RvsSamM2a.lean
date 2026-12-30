module

public import RieszChaos.ProofsB.SoftReverse.RvsSamCopy
public import RieszChaos.ProofsB.SoftReverse.RvsSamM1
public import RieszChaos.ProofsB.SoftReverse.RvsSamGBlock
public import RieszChaos.ProofsB.SoftReverse.RvsSamDefs
public import RieszChaos.ProofsB.SoftReverse.RvsTruncScale
public import RieszChaos.ProofsB.SoftReverse.RvsGsiCond

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace RieszChaos.ProofsB

lemma rvsFormCont2 {m M : ℕ} (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin M)) :
    Continuous (fun x : Fin M → RvsV m => rvsForm h S x) := by
  unfold rvsForm
  fun_prop

lemma rvsQuadYCont2 {m M : ℕ} (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin M)) :
    Continuous (fun x : Fin M → RvsV m =>
      rvsQuad h ((Real.sqrt (S.card : ℝ))⁻¹ • ∑ i ∈ S, x i)) := by
  unfold rvsQuad
  fun_prop

lemma trAbs2 {A : ℝ} (hA : 1 ≤ A) (u : ℝ) : |rvsTruncGA A u| ≤ 2 * A := by
  rw [abs_of_nonneg (rvsTruncGA_nonneg hA u)]
  exact rvsTruncGA_le_two hA u

/-- One-form truncated term `g_A(c − rvsForm h S x)`. -/
noncomputable def svA {m M : ℕ} (A c : ℝ) (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin M))
    (x : Fin M → RvsV m) : ℝ :=
  rvsTruncGA A (c - rvsForm h S x)

/-- Normalised-sum truncated term `g_A(c − rvsQuad h (√|S|⁻¹ Σ_{S} x_i))`. -/
noncomputable def swA {m M : ℕ} (A c : ℝ) (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin M))
    (x : Fin M → RvsV m) : ℝ :=
  rvsTruncGA A (c - rvsQuad h ((Real.sqrt (S.card : ℝ))⁻¹ • ∑ i ∈ S, x i))

/-- Quadratic combination on the sample side, `V₁V₂ − 2V₁V₀ + V₀²` on `Fin (k+(l+l))`. -/
noncomputable def thetaP {m k l : ℕ} (A : ℝ) (h hp : RvsV m →L[ℝ] RvsV m)
    (x : Fin (k + (l + l)) → RvsV m) : ℝ :=
  svA A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)) x
      * svA A (-rvsM h) h (Finset.univ.map (rvsEmb2 k l)) x
    - 2 * (svA A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)) x
      * svA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x)
    + svA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x
      * svA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x

/-- Gaussian counterpart of `thetaP`. -/
noncomputable def thetaW {m k l : ℕ} (A : ℝ) (h hp : RvsV m →L[ℝ] RvsV m)
    (x : Fin (k + (l + l)) → RvsV m) : ℝ :=
  swA A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)) x
      * swA A (-rvsM h) h (Finset.univ.map (rvsEmb2 k l)) x
    - 2 * (swA A (-rvsM h) h (Finset.univ.map (rvsEmb1 k l)) x
      * swA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x)
    + swA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x
      * swA A (-rvsM hp) hp (Finset.univ.map (rvsEmb0 k l)) x

/-- Integrand of `rvs_gsi_cond` (with `q = (w, (w₁, w₂))`). -/
noncomputable def rvsPsi {m : ℕ} (h hp : RvsV m →L[ℝ] RvsV m) (A p : ℝ)
    (q : RvsV m × RvsV m × RvsV m) : ℝ :=
  rvsVh h A (rvsU p q.1 q.2.1) * rvsVh h A (rvsU p q.1 q.2.2)
    - 2 * (rvsVh h A (rvsU p q.1 q.2.1) * rvsVh hp A q.1) + rvsVh hp A q.1 ^ 2

lemma tr_meas_form {m M : ℕ} (A c : ℝ) (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin M)) :
    Measurable (svA A c h S) :=
  ((rvsTruncGA_contDiff A).continuous.measurable).comp
    (measurable_const.sub (rvsFormCont2 h S).measurable)

lemma tr_meas_quad {m M : ℕ} (A c : ℝ) (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin M)) :
    Measurable (swA A c h S) :=
  ((rvsTruncGA_contDiff A).continuous.measurable).comp
    (measurable_const.sub (rvsQuadYCont2 h S).measurable)

lemma svA_abs {m M : ℕ} {A : ℝ} (hA : 1 ≤ A) (c : ℝ) (h : RvsV m →L[ℝ] RvsV m)
    (S : Finset (Fin M)) (x : Fin M → RvsV m) : |svA A c h S x| ≤ 2 * A :=
  trAbs2 hA _

lemma swA_abs {m M : ℕ} {A : ℝ} (hA : 1 ≤ A) (c : ℝ) (h : RvsV m →L[ℝ] RvsV m)
    (S : Finset (Fin M)) (x : Fin M → RvsV m) : |swA A c h S x| ≤ 2 * A :=
  trAbs2 hA _

lemma quad_bdd {a b c M : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) :
    |a * b - 2 * (a * c) + c * c| ≤ 4 * (M * M) := by
  have h1 : |a * b| ≤ M * M := by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hM
  have h2 : |a * c| ≤ M * M := by rw [abs_mul]; exact mul_le_mul ha hc (abs_nonneg _) hM
  have h3 : |c * c| ≤ M * M := by rw [abs_mul]; exact mul_le_mul hc hc (abs_nonneg _) hM
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  obtain ⟨h3a, h3b⟩ := abs_le.mp h3
  rw [abs_le]
  constructor <;> linarith

lemma prod_bdd {a b M : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |a * b| ≤ M * M := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hM

/-- Quadratic split of an integral over a probability measure with bounded factors. -/
lemma quad_split {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f1 f2 f0 : α → ℝ} (h1 : Measurable f1) (h2 : Measurable f2) (h0 : Measurable f0)
    {M : ℝ} (hM : 0 ≤ M) (b1 : ∀ x, |f1 x| ≤ M) (b2 : ∀ x, |f2 x| ≤ M) (b0 : ∀ x, |f0 x| ≤ M) :
    ∫ x, (f1 x * f2 x - 2 * (f1 x * f0 x) + f0 x * f0 x) ∂μ
      = ∫ x, f1 x * f2 x ∂μ - 2 * ∫ x, f1 x * f0 x ∂μ + ∫ x, f0 x * f0 x ∂μ := by
  have i12 : Integrable (fun x => f1 x * f2 x) μ :=
    rvs_int_bdd μ (h1.mul h2) (C := M * M) fun x => prod_bdd hM (b1 x) (b2 x)
  have i10 : Integrable (fun x => f1 x * f0 x) μ :=
    rvs_int_bdd μ (h1.mul h0) (C := M * M) fun x => prod_bdd hM (b1 x) (b0 x)
  have i00 : Integrable (fun x => f0 x * f0 x) μ :=
    rvs_int_bdd μ (h0.mul h0) (C := M * M) fun x => prod_bdd hM (b0 x) (b0 x)
  have hf : Integrable (fun x => f1 x * f2 x - 2 * (f1 x * f0 x)) μ := i12.sub (i10.const_mul 2)
  rw [integral_add hf i00, integral_sub i12 (i10.const_mul 2), integral_const_mul]

lemma sum_append_add {m k l : ℕ} (a : Fin k → RvsV m) (b : Fin l → RvsV m) :
    ∑ i : Fin (k + l), Fin.append a b i = ∑ i, a i + ∑ i, b i := by
  rw [Fin.sum_univ_add]
  simp

lemma comp_emb1 {m k l : ℕ} (a : Fin k → RvsV m) (b1 b2 : Fin l → RvsV m) :
    Fin.append a b1 = (Fin.append a (Fin.append b1 b2)) ∘ rvsEmb1 k l := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    simp only [Function.comp_apply, rvsEmb1, Function.Embedding.coeFn_mk]
    show Fin.append a b1 (Fin.castAdd l j) = Fin.append a (Fin.append b1 b2) (Fin.castAdd (l + l) j)
    rw [Fin.append_left, Fin.append_left]
  | right j =>
    simp only [Function.comp_apply, rvsEmb1, Function.Embedding.coeFn_mk]
    show Fin.append a b1 (Fin.natAdd k j) = Fin.append a (Fin.append b1 b2) (Fin.natAdd k (Fin.castAdd l j))
    rw [Fin.append_right, Fin.append_right, Fin.append_left]

lemma comp_emb2 {m k l : ℕ} (a : Fin k → RvsV m) (b1 b2 : Fin l → RvsV m) :
    Fin.append a b2 = (Fin.append a (Fin.append b1 b2)) ∘ rvsEmb2 k l := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    simp only [Function.comp_apply, rvsEmb2, Function.Embedding.coeFn_mk,
      Fin.addCases_left, Fin.append_left]
  | right j =>
    simp only [Function.comp_apply, rvsEmb2, Function.Embedding.coeFn_mk,
      Fin.addCases_right, Fin.append_right]

lemma comp_emb0 {m k l : ℕ} (a : Fin k → RvsV m) (b1 b2 : Fin l → RvsV m) :
    a = (Fin.append a (Fin.append b1 b2)) ∘ rvsEmb0 k l := by
  funext i
  simp only [Function.comp_apply, rvsEmb0, Function.Embedding.coeFn_mk, Fin.append_left]

lemma card_emb1 (k l : ℕ) : ((Finset.univ.map (rvsEmb1 k l)).card : ℝ) = (k : ℝ) + l := by
  simp

lemma card_emb2 (k l : ℕ) : ((Finset.univ.map (rvsEmb2 k l)).card : ℝ) = (k : ℝ) + l := by
  simp

lemma card_emb0 (k l : ℕ) : ((Finset.univ.map (rvsEmb0 k l)).card : ℝ) = (k : ℝ) := by
  simp

lemma Ysum1 {m k l : ℕ} (a : Fin k → RvsV m) (b1 b2 : Fin l → RvsV m) :
    (Real.sqrt ((Finset.univ.map (rvsEmb1 k l)).card : ℝ))⁻¹
        • ∑ i ∈ Finset.univ.map (rvsEmb1 k l), Fin.append a (Fin.append b1 b2) i
      = (Real.sqrt ((k : ℝ) + l))⁻¹ • (∑ i, a i + ∑ i, b1 i) := by
  rw [card_emb1, Finset.sum_map, ← sum_append_add a b1]
  congr 2
  funext i
  exact (congrFun (comp_emb1 a b1 b2) i).symm

lemma Ysum2 {m k l : ℕ} (a : Fin k → RvsV m) (b1 b2 : Fin l → RvsV m) :
    (Real.sqrt ((Finset.univ.map (rvsEmb2 k l)).card : ℝ))⁻¹
        • ∑ i ∈ Finset.univ.map (rvsEmb2 k l), Fin.append a (Fin.append b1 b2) i
      = (Real.sqrt ((k : ℝ) + l))⁻¹ • (∑ i, a i + ∑ i, b2 i) := by
  rw [card_emb2, Finset.sum_map, ← sum_append_add a b2]
  congr 2
  funext i
  exact (congrFun (comp_emb2 a b1 b2) i).symm

lemma Ysum0 {m k l : ℕ} (a : Fin k → RvsV m) (b1 b2 : Fin l → RvsV m) :
    (Real.sqrt ((Finset.univ.map (rvsEmb0 k l)).card : ℝ))⁻¹
        • ∑ i ∈ Finset.univ.map (rvsEmb0 k l), Fin.append a (Fin.append b1 b2) i
      = (Real.sqrt (k : ℝ))⁻¹ • ∑ i, a i := by
  rw [card_emb0, Finset.sum_map]
  congr 2
  funext i
  exact (congrFun (comp_emb0 a b1 b2) i).symm

/-- Sample-side pointwise identity: the copy integrand is `thetaP` at the concatenated marks. -/
lemma thetaP_copy {m k l : ℕ} (A : ℝ) (h hp : RvsV m →L[ℝ] RvsV m)
    (a : Fin k → RvsV m) (b1 b2 : Fin l → RvsV m) :
    rvsTruncGA A (-rvsM h - rvsForm h Finset.univ (Fin.append a b1))
        * rvsTruncGA A (-rvsM h - rvsForm h Finset.univ (Fin.append a b2))
      - 2 * rvsTruncGA A (-rvsM h - rvsForm h Finset.univ (Fin.append a b1))
          * rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ a)
      + rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ a) ^ 2
      = thetaP A h hp (Fin.append a (Fin.append b1 b2)) := by
  unfold thetaP svA
  rw [(rvs_sam_form h a b1 b2).1, (rvs_sam_form h a b1 b2).2.1,
    (rvs_sam_form hp a b1 b2).2.2]
  ring

/-- Gaussian-side pointwise identity: normalised sums recombine into `rvsU`. -/
lemma thetaW_eq {m k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (A : ℝ) (h hp : RvsV m →L[ℝ] RvsV m)
    (a : Fin k → RvsV m) (b1 b2 : Fin l → RvsV m) :
    thetaW A h hp (Fin.append a (Fin.append b1 b2))
      = rvsPsi h hp A ((k : ℝ) / ((k : ℝ) + l))
          ((Real.sqrt (k : ℝ))⁻¹ • ∑ i, a i,
            ((Real.sqrt (l : ℝ))⁻¹ • ∑ i, b1 i, (Real.sqrt (l : ℝ))⁻¹ • ∑ i, b2 i)) := by
  unfold thetaW swA
  rw [Ysum1, Ysum2, Ysum0, rvs_samg_combine hk hl a b1, rvs_samg_combine hk hl a b2]
  unfold rvsPsi rvsVh rvsU
  ring

lemma rvsSamErr_nonneg' (A R L : ℝ) (M n : ℕ) (hR : 0 ≤ R) :
    0 ≤ RvsSamErr A R L M n := by
  unfold RvsSamErr
  have h1 : 0 ≤ (n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2 := by
    have := Real.rpow_nonneg (Nat.cast_nonneg n) (-2 : ℝ)
    have := Real.rpow_nonneg (Nat.cast_nonneg n) (-3 : ℝ)
    positivity
  positivity

lemma thetaP_meas {m k l : ℕ} (A : ℝ) (h hp : RvsV m →L[ℝ] RvsV m) :
    Measurable (@thetaP m k l A h hp) := by
  unfold thetaP
  exact (((tr_meas_form A _ h _).mul (tr_meas_form A _ h _)).sub
    (measurable_const.mul ((tr_meas_form A _ h _).mul (tr_meas_form A _ hp _)))).add
    ((tr_meas_form A _ hp _).mul (tr_meas_form A _ hp _))

lemma thetaW_meas {m k l : ℕ} (A : ℝ) (h hp : RvsV m →L[ℝ] RvsV m) :
    Measurable (@thetaW m k l A h hp) := by
  unfold thetaW
  exact (((tr_meas_quad A _ h _).mul (tr_meas_quad A _ h _)).sub
    (measurable_const.mul ((tr_meas_quad A _ h _).mul (tr_meas_quad A _ hp _)))).add
    ((tr_meas_quad A _ hp _).mul (tr_meas_quad A _ hp _))

lemma thetaP_bdd {m k l : ℕ} {A : ℝ} (hA : 1 ≤ A) (h hp : RvsV m →L[ℝ] RvsV m)
    (x : Fin (k + (l + l)) → RvsV m) : |@thetaP m k l A h hp x| ≤ 4 * ((2 * A) * (2 * A)) := by
  unfold thetaP
  exact quad_bdd (by linarith) (svA_abs hA _ _ _ _) (svA_abs hA _ _ _ _) (svA_abs hA _ _ _ _)

lemma thetaW_bdd {m k l : ℕ} {A : ℝ} (hA : 1 ≤ A) (h hp : RvsV m →L[ℝ] RvsV m)
    (x : Fin (k + (l + l)) → RvsV m) : |@thetaW m k l A h hp x| ≤ 4 * ((2 * A) * (2 * A)) := by
  unfold thetaW
  exact quad_bdd (by linarith) (swA_abs hA _ _ _ _) (swA_abs hA _ _ _ _) (swA_abs hA _ _ _ _)

end RieszChaos.ProofsB
