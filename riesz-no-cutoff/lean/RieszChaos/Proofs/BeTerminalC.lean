module

public import RieszChaos.Proofs.KernelP11
public import RieszChaos.Proofs.KernelP12
public import RieszChaos.Proofs.BeKernelAlg
public import RieszChaos.Proofs.BeTerminalRep
public import RieszChaos.Proofs.KernelP10

/-!
# The phase derivative of `kpC` is jointly continuous

For a global kernel family `Kx` with `Tx` continuous, the phase derivative of
`kpC hK Tx t s` is `-∫_s^t ∂K_r + ∫_s^t ∫_s^r kpBd r r'`, and this is jointly
continuous in `(t, s, x)`.  This gives the `BqFam` structure for the clamped
family `(t,s) ↦ kpC (kpProj t) (kpProj s)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- The phase derivative of `kpC` as a sum of two interval integrals. -/
lemma bt_fderiv_kpC (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) (x : Phase × Phase) :
    fderiv ℝ (fun y : Phase × Phase => kpC hK Tx t s y.1 y.2) x =
      -(∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x) +
        ∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x ∂volume := by
  have hFK : Continuous (fun q : (Phase × Phase) × ℝ => Kx q.2 q.1.1 q.1.2) :=
    hK.cont.comp (f := fun q : (Phase × Phase) × ℝ => (q.2, q.1.1, q.1.2)) (by fun_prop)
  have hdiffK : ∀ (r : ℝ) (y : Phase × Phase),
      DifferentiableAt ℝ (fun y : Phase × Phase => Kx r y.1 y.2) y :=
    fun r y => ((hK.diff r).differentiable one_ne_zero) y
  have hDK : Continuous (fun q : (Phase × Phase) × ℝ =>
      fderiv ℝ (fun y : Phase × Phase => Kx q.2 y.1 y.2) q.1) :=
    hK.dcont.comp (f := fun q : (Phase × Phase) × ℝ => (q.2, q.1)) (by fun_prop)
  have h1 := kp8_fderiv_intv (F := fun (y : Phase × Phase) (r : ℝ) => Kx r y.1 y.2)
    hFK hdiffK hDK s t x
  have h2 := kp8_fderiv_intv (F := fun (y : Phase × Phase) (r : ℝ) => kpG hK Tx s r y)
    (kpG_cont hK hTc hM s) (fun r y => (kpG_fderiv hK hTc hM s r y).differentiableAt)
    (kpG_hD hK hTc hM s) s t x
  have h3 : ∀ r, fderiv ℝ (fun y : Phase × Phase => kpG hK Tx s r y) x =
      ∫ r' in s..r, kpBd hK Tx r r' x := fun r => (kpG_fderiv hK hTc hM s r x).fderiv
  simp only [h3] at h2
  have e : (fun y : Phase × Phase => kpC hK Tx t s y.1 y.2) =
      fun y => -(∫ r in s..t, Kx r y.1 y.2) + ∫ r in s..t, kpG hK Tx s r y := rfl
  rw [e]
  exact (h1.neg.add h2).fderiv

/-- Joint continuity of the phase derivative of `kpC` in `(t, s, x)`. -/
lemma bt_fderiv_kpC_cont (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Continuous fun p : ℝ × ℝ × (Phase × Phase) =>
      fderiv ℝ (fun y : Phase × Phase => kpC hK Tx p.1 p.2.1 y.1 y.2) p.2.2 := by
  have hDK : Continuous (fun q : (Phase × Phase) × ℝ =>
      fderiv ℝ (fun y : Phase × Phase => Kx q.2 y.1 y.2) q.1) :=
    hK.dcont.comp (f := fun q : (Phase × Phase) × ℝ => (q.2, q.1)) (by fun_prop)
  -- the first term: `∫_s^t ∂K_r(x) dr`
  have hT1 : Continuous fun p : (ℝ × ℝ × (Phase × Phase)) =>
      ∫ r in p.2.1..p.1, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) p.2.2 := by
    refine kp7_cont_var (Y := ℝ × ℝ × (Phase × Phase)) (E := (Phase × Phase) →L[ℝ] ℝ)
      (F := fun (p : ℝ × ℝ × (Phase × Phase)) (r : ℝ) =>
        fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) p.2.2) ?_ (by fun_prop) (by fun_prop)
    exact hDK.comp (f := fun q : (ℝ × ℝ × (Phase × Phase)) × ℝ => (q.1.2.2, q.2))
      (by fun_prop)
  -- the inner primitive `G(r,s,x) = ∫_s^r kpBd r r' x dr'`
  have hG : Continuous fun q : ℝ × ℝ × (Phase × Phase) =>
      ∫ r' in q.2.1..q.1, kpBd hK Tx q.1 r' q.2.2 := by
    refine kp7_cont_var (Y := ℝ × ℝ × (Phase × Phase)) (E := (Phase × Phase) →L[ℝ] ℝ)
      (F := fun (q : ℝ × ℝ × (Phase × Phase)) (r' : ℝ) => kpBd hK Tx q.1 r' q.2.2) ?_
      (by fun_prop) (by fun_prop)
    exact (kpBd_continuous hK hTc hM).comp (f := fun q : (ℝ × ℝ × (Phase × Phase)) × ℝ =>
      (q.1.1, q.2, q.1.2.2)) (by fun_prop)
  -- the second term: `∫_s^t G(r,s,x) dr`
  have hT2 : Continuous fun p : (ℝ × ℝ × (Phase × Phase)) =>
      ∫ r in p.2.1..p.1, ∫ r' in p.2.1..r, kpBd hK Tx r r' p.2.2 := by
    refine kp7_cont_var (Y := ℝ × ℝ × (Phase × Phase)) (E := (Phase × Phase) →L[ℝ] ℝ)
      (F := fun (p : ℝ × ℝ × (Phase × Phase)) (r : ℝ) =>
        ∫ r' in p.2.1..r, kpBd hK Tx r r' p.2.2) ?_ (by fun_prop) (by fun_prop)
    exact hG.comp (f := fun q : (ℝ × ℝ × (Phase × Phase)) × ℝ => (q.2, q.1.2.1, q.1.2.2))
      (by fun_prop)
  have e : (fun p : ℝ × ℝ × (Phase × Phase) =>
      fderiv ℝ (fun y : Phase × Phase => kpC hK Tx p.1 p.2.1 y.1 y.2) p.2.2) =
      fun p => -(∫ r in p.2.1..p.1, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) p.2.2) +
        ∫ r in p.2.1..p.1, ∫ r' in p.2.1..r, kpBd hK Tx r r' p.2.2 :=
    funext fun p => bt_fderiv_kpC hK hTc hM p.1 p.2.1 p.2.2
  rw [e]
  exact hT1.neg.add hT2


/-- The clamped family `y ↦ kpC (kpProj a b y.1) (kpProj a b y.2)` on `ℝ × ℝ` is a `BqFam`. -/
theorem bt_cfam {a b : ℝ} (hab : a ≤ b) (hK : GlobalKernel μ Kx)
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    BqFam μ (fun y : ℝ × ℝ => fun z z' => kpC hK Tx (kpProj a b y.1) (kpProj a b y.2) z z') := by
  set R : ℝ := |a| + |b| with hRdef
  have hR0 : 0 ≤ R := by positivity
  have hmem : ∀ r, kpProj a b r ∈ Icc (-R) R := fun r => by
    obtain ⟨h1, h2⟩ := kpProj_mem hab r
    constructor
    · linarith [neg_abs_le a, abs_nonneg b]
    · linarith [le_abs_self b, abs_nonneg a]
  obtain ⟨B, hB0, hB⟩ := kp10_kpC_bdd_R hK hTc hM hR0
  obtain ⟨C, hC0, hC⟩ := kpC_fderiv_bound hK hTc hM hR0
  have hkp : Continuous (kpProj a b) := kpProj_continuous a b
  refine ⟨?_, ⟨B, hB0, fun y z z' => hB _ (hmem _) _ (hmem _) z z'⟩, fun y => ?_, ?_,
    ⟨C, hC0, fun y x => hC _ (hmem _) _ (hmem _) x⟩⟩
  · exact (kpC_continuous hK hTc hM).comp (f := fun q : (ℝ × ℝ) × (Phase × Phase) =>
      (kpProj a b q.1.1, kpProj a b q.1.2, q.2.1, q.2.2))
      ((hkp.comp (continuous_fst.comp continuous_fst)).prodMk
        ((hkp.comp (continuous_snd.comp continuous_fst)).prodMk
          ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))))
  · exact kpC_contDiff hK hTc hM _ _
  · exact (bt_fderiv_kpC_cont hK hTc hM).comp (f := fun q : (ℝ × ℝ) × (Phase × Phase) =>
      (kpProj a b q.1.1, kpProj a b q.1.2, q.2))
      ((hkp.comp (continuous_fst.comp continuous_fst)).prodMk
        ((hkp.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))


section Centre

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

lemma bt_int_row {P : Phase → Phase → ℝ} (hP : Continuous fun p : Phase × Phase => P p.1 p.2)
    {C : ℝ} (hPb : ∀ z z', |P z z'| ≤ C) (z' : Phase) :
    Integrable (fun z => P z z') μ :=
  Integrable.mono' (integrable_const C)
    (hP.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hPb z z')

lemma bt_fubini_comp {P Q : Phase → Phase → ℝ}
    (hP : Continuous fun p : Phase × Phase => P p.1 p.2) {CP : ℝ} (hPb : ∀ z z', |P z z'| ≤ CP)
    (hQ : Continuous fun p : Phase × Phase => Q p.1 p.2) {CQ : ℝ} (hQb : ∀ z z', |Q z z'| ≤ CQ)
    (z' : Phase) :
    ∫ z, kernelComposition μ P Q z z' ∂μ = ∫ w, (∫ z, P z w ∂μ) * Q w z' ∂μ := by
  have hc : Continuous fun p : Phase × Phase => P p.1 p.2 * Q p.2 z' :=
    hP.mul (hQ.comp (continuous_snd.prodMk continuous_const))
  have hint : Integrable (Function.uncurry fun (z w : Phase) => P z w * Q w z') (μ.prod μ) := by
    refine Integrable.mono' (integrable_const (CP * CQ)) hc.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    show ‖P p.1 p.2 * Q p.2 z'‖ ≤ CP * CQ
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hPb _ _) (hQb _ _) (abs_nonneg _) ((abs_nonneg _).trans (hPb 0 0))
  simp only [kernelComposition]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [integral_mul_const]

lemma bt_centre_first {P Q : Phase → Phase → ℝ}
    (hP : Continuous fun p : Phase × Phase => P p.1 p.2) {CP : ℝ} (hPb : ∀ z z', |P z z'| ≤ CP)
    (hQ : Continuous fun p : Phase × Phase => Q p.1 p.2) {CQ : ℝ} (hQb : ∀ z z', |Q z z'| ≤ CQ)
    (h : ∀ w, ∫ z, P z w ∂μ = 0) (z' : Phase) :
    ∫ z, kernelComposition μ P Q z z' ∂μ = 0 := by
  rw [bt_fubini_comp hP hPb hQ hQb z']
  simp [h]

end Centre

section Kernel

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- Adjoint of a represented operator with continuous bounded kernel. -/
lemma bt_rep_adj {K : Phase → Phase → ℝ}
    (hKc : Continuous fun p : Phase × Phase => K p.1 p.2) {B : ℝ}
    (hB : ∀ x y, |K x y| ≤ B) {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (transposedKernel K) (ContinuousLinearMap.adjoint T) := by
  intro g
  filter_upwards [kp10_adjoint_rep hKc hB hT g] with y hy
  exact hy

lemma bt_famK {Kx : ℝ → Phase → Phase → ℝ} (hK : GlobalKernel μ Kx) : BqFam μ Kx :=
  ⟨hK.cont, hK.bd, hK.diff, hK.dcont, hK.dbd⟩

lemma bt_slice_cont {Y : Type*} [TopologicalSpace Y] {G : Y → Phase → Phase → ℝ}
    (hG : BqFam μ G) (y : Y) : Continuous fun p : Phase × Phase => G y p.1 p.2 :=
  hG.cont.comp (continuous_const.prodMk continuous_id)

lemma bt_slice_bdd {Y : Type*} [TopologicalSpace Y] {G : Y → Phase → Phase → ℝ}
    (hG : BqFam μ G) (y : Y) : ∃ C : ℝ, ∀ z z', |G y z z'| ≤ C := by
  obtain ⟨C, _, hC⟩ := hG.bdd
  exact ⟨C, fun z z' => hC y z z'⟩

/-- The kernel `(y.2, y.1)`-indexed sum `K + Kᵀ` at the upper time `y.2`. -/
noncomputable def btB (Kx : ℝ → Phase → Phase → ℝ) (y : ℝ × ℝ) (z z' : Phase) : ℝ :=
  Kx y.2 z z' + Kx y.2 z' z

/-- The clamped correction kernel `kpC r s` with `y = (s, r)`. -/
noncomputable def btC {Kx : ℝ → Phase → Phase → ℝ} {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hK : GlobalKernel μ Kx) (a b : ℝ) (y : ℝ × ℝ) (z z' : Phase) : ℝ :=
  kpC hK Tx (kpProj a b y.2) (kpProj a b y.1) z z'

/-- The integrand kernel `B + Cᵀ B + B C + (Cᵀ B) C`. -/
noncomputable def btQ {Y : Type*} (μ : Measure Phase) (B C : Y → Phase → Phase → ℝ)
    (y : Y) (z z' : Phase) : ℝ :=
  B y z z' + bqComp μ (fun y z z' => C y z' z) B y z z' + bqComp μ B C y z z' +
    bqComp μ (bqComp μ (fun y z z' => C y z' z) B) C y z z'

lemma bt_famB {Kx : ℝ → Phase → Phase → ℝ} (hK : GlobalKernel μ Kx) :
    BqFam μ (btB Kx) :=
  bq_add (bq_precomp (bt_famK hK) ((continuous_snd (X := ℝ) (Y := ℝ))))
    (bq_transpose (bq_precomp (bt_famK hK) ((continuous_snd (X := ℝ) (Y := ℝ)))))

lemma bt_famC {Kx : ℝ → Phase → Phase → ℝ} {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hK : GlobalKernel μ Kx) (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M)
    {a b : ℝ} (hab : a ≤ b) : BqFam μ (btC (Tx := Tx) hK a b) :=
  bq_precomp (bt_cfam hab hK hTc hM) (g := Prod.swap) continuous_swap

lemma bt_famQ {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    {B C : Y → Phase → Phase → ℝ} (hB : BqFam μ B) (hC : BqFam μ C) :
    BqFam μ (btQ μ B C) := by
  have hX := bq_comp (bq_transpose hC) hB
  have hZ := bq_comp hB hC
  have hW := bq_comp hX hC
  exact bq_add (bq_add (bq_add hB hX) hZ) hW

/-- Representation of `(1 + Cᵀ) B (1 + C)` by the kernel `btQ`. -/
theorem bt_btQ_rep {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    {B C : Y → Phase → Phase → ℝ} (hB : BqFam μ B) (hC : BqFam μ C) (y : Y)
    {Bop Cop : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hBr : RepresentsIntegralOperator (B y) Bop) (hCr : RepresentsIntegralOperator (C y) Cop) :
    RepresentsIntegralOperator (btQ μ B C y)
      ((1 + ContinuousLinearMap.adjoint Cop) ∘L Bop ∘L (1 + Cop)) := by
  have hBc := bt_slice_cont hB y
  have hCc := bt_slice_cont hC y
  obtain ⟨CB, hCB⟩ := bt_slice_bdd hB y
  obtain ⟨CC, hCC⟩ := bt_slice_bdd hC y
  have hBT := bt_slice_cont (bq_transpose hC) y
  obtain ⟨CT, hTb⟩ := bt_slice_bdd (bq_transpose hC) y
  -- transposed kernel represents the adjoint
  have hCT : RepresentsIntegralOperator (fun z z' => C y z' z) (ContinuousLinearMap.adjoint Cop) :=
    bt_rep_adj (K := C y) hCc (B := CC) hCC hCr
  have hX := bq_comp (bq_transpose hC) hB
  have hXc := bt_slice_cont hX y
  obtain ⟨CX, hCX⟩ := bt_slice_bdd hX y
  have hZ := bq_comp hB hC
  have hZc := bt_slice_cont hZ y
  obtain ⟨CZ, hCZ⟩ := bt_slice_bdd hZ y
  have hW := bq_comp hX hC
  have hWc := bt_slice_cont hW y
  obtain ⟨CW, hCW⟩ := bt_slice_bdd hW y
  have r1 : RepresentsIntegralOperator (bqComp μ (fun y z z' => C y z' z) B y)
      (ContinuousLinearMap.adjoint Cop ∘L Bop) :=
    bq_rep_comp hBT hTb hBc hCB hCT hBr
  have r2 : RepresentsIntegralOperator (bqComp μ B C y) (Bop ∘L Cop) :=
    bq_rep_comp hBc hCB hCc hCC hBr hCr
  have r3 : RepresentsIntegralOperator (bqComp μ (bqComp μ (fun y z z' => C y z' z) B) C y)
      ((ContinuousLinearMap.adjoint Cop ∘L Bop) ∘L Cop) :=
    bq_rep_comp hXc hCX hCc hCC r1 hCr
  have hBX := bq_add hB hX
  have hBXc := bt_slice_cont hBX y
  obtain ⟨CBX, hCBX⟩ := bt_slice_bdd hBX y
  have hBXZ := bq_add hBX hZ
  have hBXZc := bt_slice_cont hBXZ y
  obtain ⟨CBXZ, hCBXZ⟩ := bt_slice_bdd hBXZ y
  have s1 : RepresentsIntegralOperator (fun z z' => B y z z' + bqComp μ (fun y z z' => C y z' z) B y z z')
      (Bop + ContinuousLinearMap.adjoint Cop ∘L Bop) :=
    bq_rep_add hBc hCB hXc hCX hBr r1
  have s2 : RepresentsIntegralOperator
      (fun z z' => B y z z' + bqComp μ (fun y z z' => C y z' z) B y z z' + bqComp μ B C y z z')
      ((Bop + ContinuousLinearMap.adjoint Cop ∘L Bop) + Bop ∘L Cop) :=
    bq_rep_add hBXc hCBX hZc hCZ s1 r2
  have s3 := bq_rep_add hBXZc hCBXZ hWc hCW s2 r3
  have hop : (1 + ContinuousLinearMap.adjoint Cop) ∘L Bop ∘L (1 + Cop) =
      ((Bop + ContinuousLinearMap.adjoint Cop ∘L Bop) + Bop ∘L Cop) +
        (ContinuousLinearMap.adjoint Cop ∘L Bop) ∘L Cop := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [map_add, add_assoc]
  rw [hop]
  exact s3

lemma bt_kpProj_id {a b r : ℝ} (h : r ∈ Icc a b) : kpProj a b r = r := by
  unfold kpProj
  rw [min_eq_right h.2, max_eq_right h.1]

/-- The integrand of the Duhamel formula on `[a, b]` is represented by `btQ` at `(s, r)`. -/
theorem bt_q_rep {Kx : ℝ → Phase → Phase → ℝ} {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hK : GlobalKernel μ Kx) (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    {a b : ℝ} (hab : a ≤ b) {s r : ℝ} (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) :
    RepresentsIntegralOperator (btQ μ (btB Kx) (btC (Tx := Tx) hK a b) (s, r))
      ((pr_U Tx r s)† ∘L ((Tx r)† + Tx r) ∘L pr_U Tx r s) := by
  obtain ⟨CK, _, hCK⟩ := hK.bd
  have hKc : Continuous fun p : Phase × Phase => Kx r p.1 p.2 :=
    bt_slice_cont (bt_famK hK) r
  have hKT : Continuous fun p : Phase × Phase => transposedKernel (Kx r) p.1 p.2 :=
    bt_slice_cont (bq_transpose (bt_famK hK)) r
  have hBr : RepresentsIntegralOperator (btB Kx (s, r)) (Tx r + ContinuousLinearMap.adjoint (Tx r)) :=
    bq_rep_add hKc (CP := CK) (fun z z' => hCK r z z') hKT (CQ := CK) (fun z z' => hCK r z' z)
      (hR r) (bt_rep_adj hKc (B := CK) (fun z z' => hCK r z z') (hR r))
  have hfun : btC (Tx := Tx) hK a b (s, r) = kpC hK Tx r s := by
    funext z z'
    show kpC hK Tx (kpProj a b r) (kpProj a b s) z z' = kpC hK Tx r s z z'
    rw [bt_kpProj_id hr, bt_kpProj_id hs]
  have hCr : RepresentsIntegralOperator (btC (Tx := Tx) hK a b (s, r)) (pr_U Tx r s - 1) := by
    rw [hfun]
    exact kpC_represents hK hTc hM hR r s
  have key := bt_btQ_rep (μ := μ) (bt_famB hK) (bt_famC (μ := μ) hK hTc hM hab) (s, r) hBr hCr
  have hV : (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) + (pr_U Tx r s - 1) = pr_U Tx r s := by abel
  have hA : (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) + ContinuousLinearMap.adjoint (pr_U Tx r s - 1) =
      ContinuousLinearMap.adjoint (pr_U Tx r s) := by
    rw [map_sub, ContinuousLinearMap.adjoint_one]
    abel
  have hop : ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) + ContinuousLinearMap.adjoint (pr_U Tx r s - 1)) ∘L
      (Tx r + ContinuousLinearMap.adjoint (Tx r)) ∘L ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) + (pr_U Tx r s - 1))
      = (pr_U Tx r s)† ∘L ((Tx r)† + Tx r) ∘L pr_U Tx r s := by
    rw [hA, hV, add_comm (Tx r) (ContinuousLinearMap.adjoint (Tx r))]
  rw [← hop]
  exact key

/-- The integrand kernel is centred in its first variable when its pieces are. -/
theorem bt_btQ_centre {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    {B C : Y → Phase → Phase → ℝ} (hB : BqFam μ B) (hC : BqFam μ C) (y : Y)
    (hB1 : ∀ w, ∫ z, B y z w ∂μ = 0) (hC1 : ∀ w, ∫ z, C y w z ∂μ = 0) (z' : Phase) :
    ∫ z, btQ μ B C y z z' ∂μ = 0 := by
  have hX := bq_comp (bq_transpose hC) hB
  have hZ := bq_comp hB hC
  have hW := bq_comp hX hC
  have hBc := bt_slice_cont hB y
  obtain ⟨CB, hCB⟩ := bt_slice_bdd hB y
  have hCTc := bt_slice_cont (bq_transpose hC) y
  obtain ⟨CT, hCT⟩ := bt_slice_bdd (bq_transpose hC) y
  have hCc := bt_slice_cont hC y
  obtain ⟨CC, hCC⟩ := bt_slice_bdd hC y
  have hXc := bt_slice_cont hX y
  obtain ⟨CX, hCX⟩ := bt_slice_bdd hX y
  have hZc := bt_slice_cont hZ y
  obtain ⟨CZ, hCZ⟩ := bt_slice_bdd hZ y
  have hWc := bt_slice_cont hW y
  obtain ⟨CW, hCW⟩ := bt_slice_bdd hW y
  have iB : Integrable (fun z => B y z z') μ := bt_int_row hBc hCB z'
  have iX : Integrable (fun z => bqComp μ (fun y z z' => C y z' z) B y z z') μ :=
    bt_int_row hXc hCX z'
  have iZ : Integrable (fun z => bqComp μ B C y z z') μ := bt_int_row hZc hCZ z'
  have iW : Integrable (fun z => bqComp μ (bqComp μ (fun y z z' => C y z' z) B) C y z z') μ :=
    bt_int_row hWc hCW z'
  have eB : ∫ z, B y z z' ∂μ = 0 := by
    have := hB1 z'
    exact this
  have eX : ∫ z, bqComp μ (fun y z z' => C y z' z) B y z z' ∂μ = 0 :=
    bt_centre_first (P := fun z w => C y w z) (Q := B y) hCTc hCT hBc hCB hC1 z'
  have eZ : ∫ z, bqComp μ B C y z z' ∂μ = 0 :=
    bt_centre_first (P := B y) (Q := C y) hBc hCB hCc hCC hB1 z'
  have eW : ∫ z, bqComp μ (bqComp μ (fun y z z' => C y z' z) B) C y z z' ∂μ = 0 :=
    bt_centre_first (P := fun z w => bqComp μ (fun y z z' => C y z' z) B y z w) (Q := C y)
      hXc hCX hCc hCC (fun w => bt_centre_first (P := fun z v => C y v z) (Q := B y)
        hCTc hCT hBc hCB hC1 w) z'
  have h1 := integral_add ((iB.add iX).add iZ) iW
  have h2 := integral_add (iB.add iX) iZ
  have h3 := integral_add iB iX
  simp only [Pi.add_apply] at h1 h2 h3
  unfold btQ
  rw [h1, h2, h3, eB, eX, eZ, eW]
  simp


end Kernel

end RieszChaos.Proofs
