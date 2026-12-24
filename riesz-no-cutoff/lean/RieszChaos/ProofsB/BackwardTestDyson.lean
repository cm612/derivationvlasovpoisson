module

public import RieszChaos.Loss.PathLossBackwardDefs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Module.Basic
public import RieszChaos.Proofs.Dyson
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Normed.Operator.Bilinear

open MeasureTheory Filter Topology
open scoped Topology BigOperators BoundedContinuousFunction
open RieszChaos RieszChaos.Proofs

@[expose] public section

namespace RieszChaos.ProofsB

noncomputable section




/-- Ambient space of bounded continuous value/derivative pairs. -/
abbrev CbOneAmbient := (Phase →ᵇ ℝ) × (Phase →ᵇ (Phase →L[ℝ] ℝ))

/-- A pair of bounded continuous functions `(f, g)` with `f` differentiable and
`g z = fderiv ℝ f z` for every `z`. -/
def IsCbOnePair (p : CbOneAmbient) : Prop :=
  ContDiff ℝ 1 p.1.toFun ∧ ∀ z : Phase, p.2 z = fderiv ℝ p.1.toFun z

lemma isCbOnePair_zero : IsCbOnePair (0 : CbOneAmbient) := by
  refine ⟨?_, fun z => ?_⟩
  · convert (contDiff_const : ContDiff ℝ 1 (fun _ : Phase => (0 : ℝ))) using 1
    ext w
    simp
  change (0 : Phase →L[ℝ] ℝ) = fderiv ℝ (fun _ : Phase => (0 : ℝ)) z
  simp

lemma isCbOnePair_add {p q : CbOneAmbient}
    (hp : IsCbOnePair p) (hq : IsCbOnePair q) : IsCbOnePair (p + q) := by
  refine ⟨?_, fun z => ?_⟩
  · have e : (p + q).1.toFun = p.1.toFun + q.1.toFun := by
      ext z
      exact BoundedContinuousFunction.add_apply p.1 q.1 z
    rw [e]
    exact hp.1.add hq.1
  · have hdt : DifferentiableAt ℝ p.1.toFun z := hp.1.differentiable_one z
    have hdq : DifferentiableAt ℝ q.1.toFun z := hq.1.differentiable_one z
    have e1 : (p + q).2 z = p.2 z + q.2 z := BoundedContinuousFunction.add_apply p.2 q.2 z
    have e2 : (p + q).1.toFun = p.1.toFun + q.1.toFun := by
      ext w
      exact BoundedContinuousFunction.add_apply p.1 q.1 w
    rw [e1, e2, hp.2 z, hq.2 z, fderiv_add hdt hdq]

lemma isCbOnePair_neg {p : CbOneAmbient}
    (hp : IsCbOnePair p) : IsCbOnePair (-p) := by
  refine ⟨?_, fun z => ?_⟩
  · have e : (-p).1.toFun = -p.1.toFun := by
      ext z
      exact BoundedContinuousFunction.neg_apply p.1 z
    rw [e]
    exact hp.1.neg
  · have hdt : DifferentiableAt ℝ p.1.toFun z := hp.1.differentiable_one z
    have e1 : (-p).2 z = -p.2 z := BoundedContinuousFunction.neg_apply p.2 z
    have e2 : (-p).1.toFun = -p.1.toFun := by
      ext w
      exact BoundedContinuousFunction.neg_apply p.1 w
    rw [e1, e2, hp.2 z, fderiv_neg]

lemma isCbOnePair_smul (c : ℝ) {p : CbOneAmbient}
    (hp : IsCbOnePair p) : IsCbOnePair (c • p) := by
  refine ⟨?_, fun z => ?_⟩
  · have e : (c • p).1.toFun = c • p.1.toFun := by
      ext z
      exact BoundedContinuousFunction.smul_apply p.1 c z
    rw [e]
    exact hp.1.const_smul c
  · have hdt : DifferentiableAt ℝ p.1.toFun z := hp.1.differentiable_one z
    have e1 : (c • p).2 z = c • p.2 z := BoundedContinuousFunction.smul_apply p.2 c z
    have e2 : (c • p).1.toFun = c • p.1.toFun := by
      ext w
      exact BoundedContinuousFunction.smul_apply p.1 c w
    rw [e1, e2, hp.2 z, fderiv_const_smul hdt c]

lemma isCbOnePair_nsmul (n : ℕ) {p : CbOneAmbient} (hp : IsCbOnePair p) :
    IsCbOnePair (n • p) := by
  induction n with
  | zero => simpa using isCbOnePair_zero
  | succ n ih =>
    rw [succ_nsmul]
    exact isCbOnePair_add ih hp

lemma isCbOnePair_zsmul (z : ℤ) {p : CbOneAmbient} (hp : IsCbOnePair p) :
    IsCbOnePair (z • p) := by
  cases z with
  | ofNat n => simpa using isCbOnePair_nsmul n hp
  | negSucc n =>
    rw [negSucc_zsmul]
    exact isCbOnePair_neg (isCbOnePair_nsmul (n + 1) hp)

/-- The type of bounded `C¹` phase tests, as a subtype of the ambient pair. -/
abbrev CbOne := {p : CbOneAmbient // IsCbOnePair p}

instance : Zero CbOne := ⟨⟨0, isCbOnePair_zero⟩⟩
instance : Add CbOne :=
  ⟨fun x y => ⟨(x : CbOneAmbient) + (y : CbOneAmbient),
    isCbOnePair_add x.property y.property⟩⟩
instance : Neg CbOne :=
  ⟨fun x => ⟨-(x : CbOneAmbient), isCbOnePair_neg x.property⟩⟩
instance : Sub CbOne := ⟨fun x y => x + -y⟩
instance : SMul ℕ CbOne :=
  ⟨fun n x => ⟨n • (x : CbOneAmbient), isCbOnePair_nsmul n x.property⟩⟩
instance : SMul ℤ CbOne :=
  ⟨fun z x => ⟨z • (x : CbOneAmbient), isCbOnePair_zsmul z x.property⟩⟩
instance : SMul ℝ CbOne :=
  ⟨fun c x => ⟨c • (x : CbOneAmbient), isCbOnePair_smul c x.property⟩⟩

instance : AddCommGroup CbOne :=
  Function.Injective.addCommGroup (Subtype.val : CbOne → CbOneAmbient)
    Subtype.val_injective rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun x y => by
      change (x : CbOneAmbient) + -(y : CbOneAmbient) =
        (x : CbOneAmbient) - (y : CbOneAmbient)
      exact (sub_eq_add_neg (x : CbOneAmbient) (y : CbOneAmbient)).symm)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma CbOne.coe_smul (c : ℝ) (x : CbOne) :
    ((c • x : CbOne) : CbOneAmbient) = c • (x : CbOneAmbient) := rfl

instance : Module ℝ CbOne where
  smul := (· • ·)
  one_smul x := Subtype.ext (by
    rw [CbOne.coe_smul]
    exact (inferInstance : Module ℝ (CbOneAmbient)).one_smul (x : CbOneAmbient))
  mul_smul a b x := Subtype.ext (by
    rw [CbOne.coe_smul, CbOne.coe_smul, CbOne.coe_smul]
    exact (inferInstance : Module ℝ (CbOneAmbient)).mul_smul a b (x : CbOneAmbient))
  smul_zero a := Subtype.ext (by
    rw [CbOne.coe_smul]
    exact (inferInstance : Module ℝ (CbOneAmbient)).smul_zero a)
  smul_add a x y := Subtype.ext (by
    change a • ((x : CbOneAmbient) + (y : CbOneAmbient)) =
      a • (x : CbOneAmbient) + a • (y : CbOneAmbient)
    exact (inferInstance : Module ℝ (CbOneAmbient)).smul_add a
      (x : CbOneAmbient) (y : CbOneAmbient))
  add_smul a b x := Subtype.ext (by
    change (a + b) • (x : CbOneAmbient) =
      a • (x : CbOneAmbient) + b • (x : CbOneAmbient)
    exact (inferInstance : Module ℝ (CbOneAmbient)).add_smul a b (x : CbOneAmbient))
  zero_smul x := Subtype.ext (by
    rw [CbOne.coe_smul]
    exact (inferInstance : Module ℝ (CbOneAmbient)).zero_smul (x : CbOneAmbient))

/-- The inclusion of `CbOne` into the ambient product as a linear map. -/
def cbOneIncl : CbOne →ₗ[ℝ] CbOneAmbient where
  toFun := Subtype.val
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The norm on `CbOne` is the ambient product norm `max ‖f‖ ‖f'‖`. -/
abbrev cbOneNorm : Norm CbOne := ⟨fun x => ‖(x : CbOneAmbient)‖⟩

attribute [instance 20000] cbOneNorm

/-- `CbOne` inherits the subtype metric/topology of the ambient product and is
normed by the ambient norm. -/
instance (priority := 10000) instNormedAddCommGroupCbOne : NormedAddCommGroup CbOne where
  dist_eq x y := by
    have hleft : dist x y = dist (x : CbOneAmbient) (y : CbOneAmbient) := rfl
    have hcoee : ((-x + y : CbOne) : CbOneAmbient) =
        -(x : CbOneAmbient) + (y : CbOneAmbient) := rfl
    have hnorm : ‖-x + y‖ = ‖(((-x + y : CbOne) : CbOneAmbient))‖ := rfl
    rw [hleft, hnorm, hcoee]
    have hsub : -(x : CbOneAmbient) + (y : CbOneAmbient) =
        (y : CbOneAmbient) - (x : CbOneAmbient) := by abel
    rw [hsub]
    exact (dist_eq_norm (x : CbOneAmbient) (y : CbOneAmbient)).trans
      (norm_sub_rev (x : CbOneAmbient) (y : CbOneAmbient))

instance (priority := 10000) instNormedSpaceCbOne : NormedSpace ℝ CbOne where
  norm_smul_le c x := by
    change ‖c • (x : CbOneAmbient)‖ ≤ ‖c‖ * ‖(x : CbOneAmbient)‖
    exact norm_smul_le c (x : CbOneAmbient)

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instIsTopologicalAddGroupCbOne : IsTopologicalAddGroup CbOne :=
  inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instContinuousSMulCbOne : ContinuousSMul ℝ CbOne :=
  inferInstance


/-! ### Completeness of `CbOne` -/

lemma isCbOnePair_of_tendsto {u : ℕ → (CbOneAmbient)}
    {p : CbOneAmbient}
    (hu : ∀ n, IsCbOnePair (u n)) (hp : Tendsto u atTop (𝓝 p)) : IsCbOnePair p := by
  have h1 : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hp
  have h2 : Tendsto (fun n => (u n).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hp
  have h1u : TendstoUniformly (fun n => (u n).1) p.1 atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h1
  have h2u : TendstoUniformly (fun n => (u n).2) p.2 atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h2
  have hval : ∀ z : Phase, Tendsto (fun n => (u n).1 z) atTop (𝓝 (p.1 z)) :=
    fun z => h1u.tendsto_at z
  have hderiv : ∀ z : Phase, HasFDerivAt p.1.toFun (p.2 z) z := by
    intro z
    refine hasFDerivAt_of_tendstoUniformly (f := fun n => (u n).1.toFun) (g := p.1.toFun)
      (f' := fun n z => (u n).2 z) (g' := fun z => p.2 z) (l := atTop) h2u ?_ ?_ z
    · intro n x
      have hd := ((hu n).1.differentiable_one x).hasFDerivAt
      rwa [← (hu n).2 x] at hd
    · intro x
      exact hval x
  have hcd : ContDiff ℝ 1 p.1.toFun := by
    rw [contDiff_one_iff_hasFDerivAt]
    exact ⟨p.2, p.2.continuous, hderiv⟩
  refine ⟨hcd, fun z => ?_⟩
  exact (hderiv z).fderiv.symm

lemma isClosed_cbOneSet : IsClosed {p : CbOneAmbient | IsCbOnePair p} := by
  rw [← closure_subset_iff_isClosed]
  intro p hp
  have hmem : ∀ n : ℕ, ∃ y ∈ {p : CbOneAmbient | IsCbOnePair p},
      dist p y < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, hy, hdist⟩ := (Metric.mem_closure_iff.mp hp) _ hpos
    exact ⟨y, hy, hdist⟩
  choose u hu_mem hu_dist using hmem
  have hu_tend : Tendsto u atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have hNle : ((N : ℝ) + 1) ≤ ((n : ℝ) + 1) := by
      exact_mod_cast Nat.add_le_add_right hn 1
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hNle
    calc dist (u n) p = dist p (u n) := dist_comm _ _
      _ < 1 / ((n : ℝ) + 1) := hu_dist n
      _ ≤ 1 / ((N : ℝ) + 1) := h1
      _ < ε := hN
  exact isCbOnePair_of_tendsto (fun n => hu_mem n) hu_tend

instance : CompleteSpace CbOne := by
  haveI : IsClosed ({p : CbOneAmbient | IsCbOnePair p}) := isClosed_cbOneSet
  exact IsClosed.completeSpace_coe (s := {p : CbOneAmbient | IsCbOnePair p})


/-! ### API: bounded functions, norms, and conversion from `IsCbOneBound` -/

/-- A continuous function `Phase → β` bounded in norm by `C ≥ 0` as a
bounded continuous function. -/
def bcfOfBound {β : Type*} [NormedAddCommGroup β] (f : Phase → β)
    (hf : Continuous f) {C : ℝ} (hC : ∀ z : Phase, ‖f z‖ ≤ C) : Phase →ᵇ β :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * C) fun x y => by
    calc dist (f x) (f y) = ‖f x - f y‖ := dist_eq_norm _ _
      _ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hC x) (hC y)
      _ = 2 * C := by ring

@[simp] lemma bcfOfBound_apply {β : Type*} [NormedAddCommGroup β] (f : Phase → β)
    (hf : Continuous f) {C : ℝ} (hC : ∀ z : Phase, ‖f z‖ ≤ C) (z : Phase) :
    bcfOfBound f hf hC z = f z := rfl

@[simp] lemma bcfOfBound_coe {β : Type*} [NormedAddCommGroup β] (f : Phase → β)
    (hf : Continuous f) {C : ℝ} (hC : ∀ z : Phase, ‖f z‖ ≤ C) :
    ⇑(bcfOfBound f hf hC) = f := rfl

/-- The value component of `toCbOne`. -/
def cbOneValPart (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) : Phase →ᵇ ℝ :=
  bcfOfBound φ hφ.2.1.continuous (fun z =>
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ φ z))).trans (hφ.2.2 z))

/-- The derivative component of `toCbOne`. -/
def cbOneDerivPart (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) :
    Phase →ᵇ (Phase →L[ℝ] ℝ) :=
  bcfOfBound (fderiv ℝ φ) (hφ.2.1.continuous_fderiv (by simp)) (fun z =>
    (le_add_of_nonneg_left (abs_nonneg (φ z))).trans (hφ.2.2 z))

@[simp] lemma cbOneValPart_apply (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) (z : Phase) :
    cbOneValPart φ hφ z = φ z := rfl

@[simp] lemma cbOneValPart_coe (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) :
    ⇑(cbOneValPart φ hφ) = φ := rfl

@[simp] lemma cbOneDerivPart_apply (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) (z : Phase) :
    cbOneDerivPart φ hφ z = fderiv ℝ φ z := rfl

@[simp] lemma cbOneDerivPart_coe (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) :
    ⇑(cbOneDerivPart φ hφ) = fderiv ℝ φ := rfl

/-- The element of `CbOne` represented by a phase test with a pointwise
`C_b^1` bound. -/
def toCbOne (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) : CbOne :=
  ⟨(cbOneValPart φ hφ, cbOneDerivPart φ hφ), by
    refine ⟨?_, fun z => ?_⟩
    · simpa [cbOneValPart] using hφ.2.1
    · simpa [cbOneValPart, cbOneDerivPart] using (rfl : fderiv ℝ φ z = fderiv ℝ φ z)⟩

@[simp] lemma toCbOne_val_fun (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) :
    (toCbOne φ hφ : CbOneAmbient).1.toFun = φ := by
  rfl

@[simp] lemma toCbOne_val_deriv (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) :
    (toCbOne φ hφ : CbOneAmbient).2.toFun = fderiv ℝ φ := by
  rfl

@[simp] lemma toCbOne_val_apply (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) (z : Phase) :
    (toCbOne φ hφ : CbOneAmbient).1 z = φ z := rfl

@[simp] lemma toCbOne_val_deriv_apply (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) (z : Phase) :
    (toCbOne φ hφ : CbOneAmbient).2 z = fderiv ℝ φ z := rfl

lemma norm_CbOne_eq_ambient (x : CbOne) : ‖x‖ = ‖(x : CbOneAmbient)‖ := rfl

lemma norm_CbOne_eq (x : CbOne) :
    ‖x‖ = max ‖(x : CbOneAmbient).1‖ ‖(x : CbOneAmbient).2‖ := by
  rw [norm_CbOne_eq_ambient, Prod.norm_def]

lemma norm_toCbOne_le (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) :
    ‖toCbOne φ hφ‖ ≤ A := by
  rw [norm_CbOne_eq]
  apply max_le
  · refine (BoundedContinuousFunction.norm_le hφ.1).2 (fun z => ?_)
    simpa [Real.norm_eq_abs] using (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ φ z))).trans (hφ.2.2 z)
  · refine (BoundedContinuousFunction.norm_le hφ.1).2 (fun z => ?_)
    simpa using (le_add_of_nonneg_left (abs_nonneg (φ z))).trans (hφ.2.2 z)

lemma isCbOneBound_of_norm_le (x : CbOne) {B : ℝ} (hB : ‖x‖ ≤ B) :
    IsCbOneBound (x : CbOneAmbient).1.toFun (2 * B) := by
  have hB0 : 0 ≤ B := (norm_nonneg x).trans hB
  have hpair := x.property
  refine ⟨by positivity, ?_, fun z => ?_⟩
  · simpa [hpair.1] using hpair.1
  · have hx := hpair.2 z
    have h1 : |(x : CbOneAmbient).1 z| ≤ ‖x‖ := by
      have hle : ‖(x : CbOneAmbient).1 z‖ ≤ ‖(x : CbOneAmbient).1‖ :=
        BoundedContinuousFunction.norm_coe_le_norm (x : CbOneAmbient).1 z
      have hmax : ‖(x : CbOneAmbient).1‖ ≤ ‖x‖ := by
        rw [norm_CbOne_eq]; exact le_max_left _ _
      have := hle.trans hmax
      simpa [Real.norm_eq_abs] using this
    have h2 : ‖fderiv ℝ (x : CbOneAmbient).1.toFun z‖ ≤ ‖x‖ := by
      rw [← hx]
      have hle : ‖(x : CbOneAmbient).2 z‖ ≤ ‖(x : CbOneAmbient).2‖ :=
        BoundedContinuousFunction.norm_coe_le_norm (x : CbOneAmbient).2 z
      have hmax : ‖(x : CbOneAmbient).2‖ ≤ ‖x‖ := by
        rw [norm_CbOne_eq]; exact le_max_right _ _
      exact hle.trans hmax
    calc |(x : CbOneAmbient).1 z| + ‖fderiv ℝ (x : CbOneAmbient).1.toFun z‖
        ≤ ‖x‖ + ‖x‖ := add_le_add h1 h2
      _ = 2 * ‖x‖ := by ring
      _ ≤ 2 * B := by linarith

lemma norm_le_of_isCbOneBound (φ : Phase → ℝ) {A : ℝ} (hφ : IsCbOneBound φ A) :
    ‖toCbOne φ hφ‖ ≤ A := norm_toCbOne_le φ hφ

set_option synthInstance.maxHeartbeats 200000 in
instance instSequentialSpaceCbOne : SequentialSpace CbOne := inferInstance

/-- The Banach algebra of bounded linear endomorphisms of `CbOne`. -/
abbrev CbOneCLM := CbOne →L[ℝ] CbOne

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instAddCommMonoidCbOneCLM : AddCommMonoid CbOneCLM := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instTopologicalSpaceCbOneCLM : TopologicalSpace CbOneCLM := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instSeminormedAddCommGroupCbOneCLM : SeminormedAddCommGroup CbOneCLM := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instNormedAddCommGroupCbOneCLM : NormedAddCommGroup CbOneCLM := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instNormedSpaceCbOneCLM : NormedSpace ℝ CbOneCLM := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instIsTopologicalAddGroupCbOneCLM : IsTopologicalAddGroup CbOneCLM := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instContinuousSMulCbOneCLM : ContinuousSMul ℝ CbOneCLM := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instUniformSpaceCbOneCLM : UniformSpace CbOneCLM := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instCompleteSpaceCbOneCLM : CompleteSpace CbOneCLM := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instNormedRingCbOneCLM : NormedRing CbOneCLM := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instNormedAlgebraCbOneCLM : NormedAlgebra ℝ CbOneCLM := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instT2SpaceCbOne : T2Space CbOne := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (priority := 10000) instT2SpaceCbOneCLM : T2Space CbOneCLM := inferInstance




/-! ### Evaluation maps on `CbOne` and on its bounded endomorphisms -/

/-- Evaluation of a bounded `C¹` function at a phase point, as a linear map. -/
def evalCbOneLinear (z : Phase) : CbOne →ₗ[ℝ] ℝ where
  toFun b := (b : CbOneAmbient).1 z
  map_add' x y := by
    change ((x : CbOneAmbient).1 + (y : CbOneAmbient).1) z =
      (x : CbOneAmbient).1 z + (y : CbOneAmbient).1 z
    exact BoundedContinuousFunction.add_apply (x : CbOneAmbient).1 (y : CbOneAmbient).1 z
  map_smul' c x := by
    change (c • (x : CbOneAmbient).1) z = c • (x : CbOneAmbient).1 z
    exact BoundedContinuousFunction.smul_apply (x : CbOneAmbient).1 c z

/-- Evaluation of a bounded `C¹` function at a phase point, as a continuous linear map. -/
def evalCbOneCLM (z : Phase) : CbOne →L[ℝ] ℝ :=
  LinearMap.mkContinuous (evalCbOneLinear z) 1 fun b => by
    change ‖(b : CbOneAmbient).1 z‖ ≤ 1 * ‖b‖
    rw [one_mul]
    have hle : ‖(b : CbOneAmbient).1 z‖ ≤ ‖(b : CbOneAmbient).1‖ :=
      BoundedContinuousFunction.norm_coe_le_norm (b : CbOneAmbient).1 z
    have hmax : ‖(b : CbOneAmbient).1‖ ≤ ‖b‖ := by
      rw [norm_CbOne_eq]; exact le_max_left _ _
    exact hle.trans hmax

@[simp] lemma evalCbOneCLM_apply (z : Phase) (b : CbOne) :
    evalCbOneCLM z b = (b : CbOneAmbient).1 z := rfl

/-- Evaluation of a continuous linear endomorphism of `CbOne` at a fixed argument. -/
def applyCbOneLinear (b : CbOne) : CbOneCLM →ₗ[ℝ] CbOne where
  toFun A := A b
  map_add' A B := rfl
  map_smul' c A := rfl

/-- Evaluation of a continuous linear endomorphism of `CbOne` at a fixed argument,
as a continuous linear map. -/
def applyCbOneCLM (b : CbOne) : CbOneCLM →L[ℝ] CbOne :=
  LinearMap.mkContinuous (applyCbOneLinear b) ‖b‖ fun A => by
    change ‖A b‖ ≤ ‖b‖ * ‖A‖
    rw [mul_comm]
    exact A.le_opNorm b

@[simp] lemma applyCbOneCLM_apply (b : CbOne) (A : CbOneCLM) :
    applyCbOneCLM b A = A b := rfl

/-- Evaluation of `A b` at a phase point `z`, for `A : CbOne →L CbOne`. -/
def genEvalCLM (b : CbOne) (z : Phase) : CbOneCLM →L[ℝ] ℝ :=
  (evalCbOneCLM z).comp (applyCbOneCLM b)

@[simp] lemma genEvalCLM_apply (b : CbOne) (z : Phase) (A : CbOneCLM) :
    genEvalCLM b z A = (A b : CbOneAmbient).1 z := by
  rw [genEvalCLM, ContinuousLinearMap.comp_apply, applyCbOneCLM_apply, evalCbOneCLM_apply]





/-- A continuous bounded family of bounded endomorphisms of `CbOne` which
realizes the transposed pulled-back kernel generator. -/
structure IsBackwardGeneratorFamily (T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (G : ℝ → CbOneCLM) : Prop where
  cont : ContinuousOn G (profileTimeInterval T)
  realize : ∀ t ∈ profileTimeInterval T, ∀ b : CbOne, ∀ z : Phase,
    (G t b : CbOneAmbient).1 z =
      ∫ z' : Phase, transposedKernel (pulledBackKernel 2 f Φ t) z z' *
        ((b : CbOneAmbient).1 z') ∂(vlasovMeasure f 0)

/-- Norm bound for the Dyson sum in the Banach algebra `CbOne →L CbOne`. -/
lemma dyson_norm_le {S : ℝ → CbOneCLM} (hSc : Continuous S) {M : ℝ} (hM0 : 0 ≤ M)
    (hSbound : ∀ r, ‖S r‖ ≤ M) (t₀ r : ℝ) :
    ‖∑' n : ℕ, pr_dyson S t₀ n r‖ ≤ Real.exp (M * |r - t₀|) := by
  set x : ℝ := M * |r - t₀| with hx
  have hgeom : Summable fun n : ℕ => x ^ n / (n.factorial : ℝ) :=
    Real.summable_pow_div_factorial x
  have hterm : ∀ n : ℕ, ‖pr_dyson S t₀ n r‖ ≤ ‖(1 : CbOneCLM)‖ * (x ^ n / n.factorial) := by
    intro n
    calc ‖pr_dyson S t₀ n r‖
        ≤ ‖(1 : CbOneCLM)‖ * (M * |r - t₀|) ^ n / n.factorial :=
          pr_dyson_norm_le hSc hSbound t₀ n r
      _ = ‖(1 : CbOneCLM)‖ * (x ^ n / n.factorial) := by
          rw [hx, mul_div_assoc]
  have hsum_norm : Summable fun n : ℕ => ‖pr_dyson S t₀ n r‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm (hgeom.mul_left ‖(1 : CbOneCLM)‖)
  have hexp : Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact congrFun NormedSpace.exp_eq_tsum_div x
  have hnorm1 : ‖(1 : CbOneCLM)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun A => ?_)
    change ‖A‖ ≤ 1 * ‖A‖
    rw [one_mul]
  calc
    ‖∑' n : ℕ, pr_dyson S t₀ n r‖
        ≤ ∑' n : ℕ, ‖pr_dyson S t₀ n r‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, ‖(1 : CbOneCLM)‖ * (x ^ n / n.factorial) :=
        hsum_norm.tsum_le_tsum hterm (hgeom.mul_left ‖(1 : CbOneCLM)‖)
    _ = ‖(1 : CbOneCLM)‖ * ∑' n : ℕ, x ^ n / n.factorial := by
        rw [tsum_mul_left]
    _ = ‖(1 : CbOneCLM)‖ * Real.exp x := by rw [← hexp]
    _ ≤ 1 * Real.exp x := mul_le_mul_of_nonneg_right hnorm1 (Real.exp_pos x).le
    _ = Real.exp x := one_mul _

lemma continuous_eval_cbOne_val :
    Continuous fun p : CbOne × Phase => ((p.1 : CbOneAmbient).1) p.2 := by
  have h1 : Continuous fun p : CbOne × Phase => (p.1 : CbOneAmbient).1 :=
    continuous_fst.comp continuous_subtype_val |>.comp continuous_fst
  have h2 : Continuous fun p : CbOne × Phase => ((p.1 : CbOneAmbient).1, p.2) :=
    h1.prodMk continuous_snd
  exact ContinuousEval.continuous_eval.comp h2

lemma continuous_eval_cbOne_deriv :
    Continuous fun p : CbOne × Phase => ((p.1 : CbOneAmbient).2) p.2 := by
  have h1 : Continuous fun p : CbOne × Phase => (p.1 : CbOneAmbient).2 :=
    continuous_snd.comp continuous_subtype_val |>.comp continuous_fst
  have h2 : Continuous fun p : CbOne × Phase => ((p.1 : CbOneAmbient).2, p.2) :=
    h1.prodMk continuous_snd
  exact ContinuousEval.continuous_eval.comp h2

lemma contDiff_dyson_sum {S : ℝ → CbOneCLM} (hSc : Continuous S) {M : ℝ}
    (hSbound : ∀ r, ‖S r‖ ≤ M) (t₀ : ℝ) :
    ContDiff ℝ 1 (fun r => ∑' n : ℕ, pr_dyson S t₀ n r) ∧
      ∀ r, HasDerivAt (fun s => ∑' n : ℕ, pr_dyson S t₀ n s)
        (-(S r * ∑' n : ℕ, pr_dyson S t₀ n r)) r := by
  have hderiv : ∀ r, HasDerivAt (fun s => ∑' n : ℕ, pr_dyson S t₀ n s)
      (-(S r * ∑' n : ℕ, pr_dyson S t₀ n r)) r :=
    fun r => pr_W_hasDerivAt hSc hSbound t₀ r
  have hWcont : Continuous fun r => ∑' n : ℕ, pr_dyson S t₀ n r :=
    continuous_iff_continuousAt.2 fun r => (hderiv r).continuousAt
  refine ⟨?_, hderiv⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r => (hderiv r).differentiableAt, ?_⟩
  have hdeq : deriv (fun s => ∑' n : ℕ, pr_dyson S t₀ n s) =
      fun r => -(S r * ∑' n : ℕ, pr_dyson S t₀ n r) := by
    funext r
    exact (hderiv r).deriv
  rw [hdeq]
  exact (hSc.mul hWcont).neg


/-- Conditional reduction of `exists_backwardTest_terminal` to the analytic
generator-boundedness input. -/
theorem exists_backwardTest_terminal_of_generator
    {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (G : ℝ → CbOneCLM) (hG : IsBackwardGeneratorFamily T f Φ G) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
        ∀ t₀ ∈ profileTimeInterval T,
          ∃ a : ℝ → Phase → ℝ,
            IsBackwardTest 2 T f Φ a ∧ a t₀ = φ ∧
            ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) (C * A) := by
  have hT : 0 < T := hbase.hT
  have h0le : (0 : ℝ) ≤ T + 1 := by linarith
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hG.cont
  set M : ℝ := max C₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMbound : ∀ t ∈ profileTimeInterval T, ‖G t‖ ≤ M :=
    fun t ht => (hC₀ t ht).trans (le_max_left _ _)
  refine ⟨2 * Real.exp (M * (T + 1)), by positivity, ?_⟩
  intro φ A hφ t₀ ht₀
  set pφ : CbOne := toCbOne φ hφ with hpφ
  -- generated time-dependent generator extended continuously to all of `ℝ`
  set S : ℝ → CbOneCLM := fun r => - G (Set.projIcc (0 : ℝ) (T + 1) h0le r) with hSdef
  have hproj : Continuous fun r : ℝ => (Set.projIcc (0 : ℝ) (T + 1) h0le r : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hScont : Continuous S := by
    have h1 : Continuous fun r : ℝ => G (Set.projIcc (0 : ℝ) (T + 1) h0le r) :=
      hG.cont.comp_continuous hproj (fun r => (Set.projIcc (0 : ℝ) (T + 1) h0le r).2)
    exact h1.neg
  have hSbound : ∀ r : ℝ, ‖S r‖ ≤ M := by
    intro r
    change ‖-G (Set.projIcc (0 : ℝ) (T + 1) h0le r)‖ ≤ M
    rw [norm_neg]
    exact hMbound _ (Set.projIcc (0 : ℝ) (T + 1) h0le r).2
  -- Dyson sum and its two-parameter form
  set W : ℝ → CbOneCLM := fun r => ∑' n : ℕ, pr_dyson S t₀ n r with hWdef
  have hWcd_pair := contDiff_dyson_sum hScont hSbound t₀
  have hWcd : ContDiff ℝ 1 W := hWcd_pair.1
  have hWderiv : ∀ r : ℝ, HasDerivAt W (-(S r * W r)) r := hWcd_pair.2
  have hWcont : Continuous W := hWcd.continuous
  let dW : ℝ → CbOneCLM := fun r => -(S r * W r)
  have hdWcont : Continuous dW := (hScont.mul hWcont).neg
  have hdWp_cont : Continuous fun r : ℝ => dW r pφ :=
    (applyCbOneCLM pφ).continuous.comp hdWcont
  let a : ℝ → Phase → ℝ := fun r z => ((W r pφ : CbOne) : CbOneAmbient).1 z
  let Dt : ℝ → Phase → ℝ := fun r z => ((dW r pφ : CbOne) : CbOneAmbient).1 z
  let Dz : ℝ → Phase → (Phase →L[ℝ] ℝ) := fun r z =>
    ((W r pφ : CbOne) : CbOneAmbient).2 z
  have ha_deriv : ∀ (r : ℝ) (z : Phase), HasDerivAt (fun s : ℝ => a s z) (Dt r z) r := by
    intro r z
    have h1 : HasDerivAt (fun s : ℝ => W s pφ) (dW r pφ) r := by
      have h : HasDerivAt (fun s : ℝ => applyCbOneCLM pφ (W s))
          (applyCbOneCLM pφ (dW r)) r :=
        (applyCbOneCLM pφ).hasFDerivAt.comp_hasDerivAt r (hWderiv r)
      have hfun : (fun s : ℝ => applyCbOneCLM pφ (W s)) = fun s : ℝ => W s pφ := by
        funext s
        exact applyCbOneCLM_apply pφ (W s)
      have hder : applyCbOneCLM pφ (dW r) = dW r pφ := applyCbOneCLM_apply pφ (dW r)
      rw [hfun, hder] at h
      exact h
    have h2 : HasDerivAt (fun s : ℝ => evalCbOneCLM z (W s pφ))
        (evalCbOneCLM z (dW r pφ)) r :=
      (evalCbOneCLM z).hasFDerivAt.comp_hasDerivAt r h1
    simpa [a, Dt, evalCbOneCLM_apply] using h2
  -- Joint `C¹` regularity in `(t,z)`
  let DtP : ℝ × Phase → ℝ := fun p => Dt p.1 p.2
  let DzP : ℝ × Phase → (Phase →L[ℝ] ℝ) := fun p => Dz p.1 p.2
  have hDtP_cont : Continuous DtP := by
    have h1 : Continuous fun p : ℝ × Phase => (dW p.1 pφ : CbOne) :=
      hdWp_cont.comp continuous_fst
    exact continuous_eval_cbOne_val.comp (h1.prodMk continuous_snd)
  have hDzP_cont : Continuous DzP := by
    have h1 : Continuous fun p : ℝ × Phase => (W p.1 pφ : CbOne) :=
      (hWcont.comp continuous_fst).clm_apply continuous_const
    exact continuous_eval_cbOne_deriv.comp (h1.prodMk continuous_snd)
  let f₁ : ℝ → Phase → (ℝ →L[ℝ] ℝ) := fun t z =>
    ContinuousLinearMap.toSpanSingleton ℝ (Dt t z)
  let f₂ : ℝ → Phase → (Phase →L[ℝ] ℝ) := fun t z => Dz t z
  have hf₁_cont : Continuous fun p : ℝ × Phase => f₁ p.1 p.2 := by
    have h := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
    exact h.comp hDtP_cont
  have hf₂_cont : Continuous fun p : ℝ × Phase => f₂ p.1 p.2 := hDzP_cont
  have hstrict : ∀ p : ℝ × Phase,
      HasStrictFDerivAt (fun q : ℝ × Phase => a q.1 q.2)
        ((f₁ p.1 p.2).coprod (f₂ p.1 p.2)) p := by
    intro p
    refine hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ)
      (f := fun t z => a t z) (f₁ := f₁) (f₂ := f₂) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun v => ?_
      have h := hasDerivAt_iff_hasFDerivAt.mp (ha_deriv v.1 v.2)
      change HasFDerivAt (fun t => a t v.2)
        (ContinuousLinearMap.toSpanSingleton ℝ (Dt v.1 v.2)) v.1
      exact h
    · refine Filter.Eventually.of_forall fun v => ?_
      have hd := ((W v.1 pφ).property.1.differentiable_one v.2).hasFDerivAt
      have hpair := (W v.1 pφ).property.2 v.2
      change HasFDerivAt ((W v.1 pφ : CbOneAmbient).1.toFun) (Dz v.1 v.2) v.2
      rw [show Dz v.1 v.2 = fderiv ℝ ((W v.1 pφ : CbOneAmbient).1.toFun) v.2 from hpair]
      exact hd
    · exact hf₁_cont.continuousAt
    · exact hf₂_cont.continuousAt
  have hFcd : ContDiff ℝ 1 (fun p : ℝ × Phase => a p.1 p.2) := by
    rw [contDiff_one_iff_hasFDerivAt]
    let F' : ℝ × Phase → (ℝ × Phase →L[ℝ] ℝ) :=
      fun p => (f₁ p.1 p.2).coprod (f₂ p.1 p.2)
    have hF'cont : Continuous F' := by
      have hc1 : Continuous fun p : ℝ × Phase => f₁ p.1 p.2 := hf₁_cont
      have hc2 : Continuous fun p : ℝ × Phase => f₂ p.1 p.2 := hf₂_cont
      exact (ContinuousLinearMap.coprodEquivL ℝ).continuous.comp (hc1.prodMk hc2)
    exact ⟨F', hF'cont, fun p => (hstrict p).hasFDerivAt⟩
  -- The backward equation at every `t` in the interval
  have ha_equation : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      HasDerivWithinAt (fun r => a r z)
        (∫ z', transposedKernel (pulledBackKernel 2 f Φ t) z z' * a t z'
          ∂(vlasovMeasure f 0)) (profileTimeInterval T) t := by
    intro t ht z
    have hSt : S t = - G t := by
      simp [S, Set.projIcc_of_mem h0le ht]
    have hmul : dW t = G t * W t := by
      simp only [dW, hSt]
      rw [neg_mul, neg_neg]
    have hval : Dt t z = ∫ z', transposedKernel (pulledBackKernel 2 f Φ t) z z' * a t z'
        ∂(vlasovMeasure f 0) := by
      have hreal := hG.realize t ht (W t pφ) z
      have hGW : (G t * W t) pφ = G t (W t pφ) := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      calc
        Dt t z = ((dW t pφ : CbOne) : CbOneAmbient).1 z := rfl
        _ = (((G t * W t) pφ : CbOne) : CbOneAmbient).1 z := by rw [hmul]
        _ = (G t (W t pφ) : CbOneAmbient).1 z := by rw [hGW]
        _ = ∫ z', transposedKernel (pulledBackKernel 2 f Φ t) z z' *
              ((W t pφ : CbOneAmbient).1 z') ∂(vlasovMeasure f 0) := hreal
        _ = ∫ z', transposedKernel (pulledBackKernel 2 f Φ t) z z' * a t z'
              ∂(vlasovMeasure f 0) := rfl
    rw [← hval]
    exact (ha_deriv t z).hasDerivWithinAt
  -- Uniform `C_b^1` bound
  have hbound_fun : ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) (2 * Real.exp (M * (T + 1)) * A) := by
    intro t ht
    have hA0 : 0 ≤ A := hφ.1
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ T + 1 := ht.2
    have ht₀0 : 0 ≤ t₀ := ht₀.1
    have ht₀1 : t₀ ≤ T + 1 := ht₀.2
    have hdist : |t - t₀| ≤ T + 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hWt_norm : ‖W t‖ ≤ Real.exp (M * (T + 1)) := by
      have h1 := dyson_norm_le hScont hM0 hSbound t₀ t
      have h2 : Real.exp (M * |t - t₀|) ≤ Real.exp (M * (T + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hM0)
      exact h1.trans h2
    have hnt_norm : ‖W t pφ‖ ≤ Real.exp (M * (T + 1)) * A := by
      calc
        ‖W t pφ‖ ≤ ‖W t‖ * ‖pφ‖ := (W t).le_opNorm pφ
        _ ≤ Real.exp (M * (T + 1)) * A := by
          refine mul_le_mul hWt_norm (norm_toCbOne_le φ hφ) (norm_nonneg _)
            (Real.exp_pos _).le
    have hb := isCbOneBound_of_norm_le (W t pφ) hnt_norm
    have heq : 2 * (Real.exp (M * (T + 1)) * A) =
        2 * Real.exp (M * (T + 1)) * A := by ring
    rw [← heq]
    exact hb
  refine ⟨a, ?_, ?_, hbound_fun⟩
  · refine ⟨hFcd.contDiffOn, ⟨2 * Real.exp (M * (T + 1)) * A, hbound_fun⟩, ?_⟩
    exact ha_equation
  · funext z
    have hbaseW : W t₀ = 1 := by
      rw [hWdef]
      exact pr_W_at_base S t₀
    change ((W t₀ pφ : CbOne) : CbOneAmbient).1 z = φ z
    rw [hbaseW]
    change ((1 : CbOneCLM) pφ : CbOneAmbient).1 z = φ z
    have hid : (1 : CbOneCLM) pφ = pφ := by
      rw [ContinuousLinearMap.one_def]
      rfl
    rw [hid, toCbOne_val_apply]

/-- The exact remaining analytic input: a continuous family of bounded
endomorphisms of `CbOne` realizing the transposed pulled-back-kernel integral. -/
def BackwardGeneratorExistence (T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ∃ G : ℝ → CbOneCLM, IsBackwardGeneratorFamily T f Φ G

/-- Exact form of the reduction: `exists_backwardTest_terminal` follows from
`BackwardGeneratorExistence` with no change to the frozen conclusion. -/
theorem exists_backwardTest_terminal_of_generatorExistence
    {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (hgen : BackwardGeneratorExistence T f Φ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
        ∀ t₀ ∈ profileTimeInterval T,
          ∃ a : ℝ → Phase → ℝ,
            IsBackwardTest 2 T f Φ a ∧ a t₀ = φ ∧
            ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) (C * A) := by
  obtain ⟨G, hG⟩ := hgen
  exact exists_backwardTest_terminal_of_generator hbase hframe G hG

end

end RieszChaos.ProofsB
