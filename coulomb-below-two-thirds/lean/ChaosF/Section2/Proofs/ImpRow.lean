module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.Proofs.ImpBias
public import ChaosF.Section2.Proofs.ImpInst

/-! # Part F, Section 2: time-integrated rows of the two families (file ImpRow)

Helper prefix `ir_`.  The time integral over `[c,e]` of the row `outRow` (first family) is the sum over the sources of the
centred kernel `ii_Y` of `ic_W` (with `S = univ`) plus the bias `D_i = ∫ im_UI(Z_i,·) dμ - ∫_c^e E/(N-1)`, `|D_i| ≤ C q(d+q)|e-c|`
(`ib_bias`).  The second family (`outRowTerminal`) is exactly the centred kernel `ii_Y` of `ic_W` with the indicator of
`{ℓ < |X_b(z) - X_b(z')|}`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The marks' characteristic is continuous in the time, on `[c,e]`. -/
lemma ir_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a c e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    (z : Phase) : ContinuousOn (fun u : ℝ => (φ u a z).1) (uIcc c e) := by
  have h1 := im_cont_time hφ ha (ib_uIcc_sub hc he) z
  exact continuous_fst.comp_continuousOn
    (h1.comp (by fun_prop : Continuous fun t : ℝ => (t, z)).continuousOn (fun t ht => ⟨ht, mem_univ _⟩))

/-- The kernel integrand is interval integrable in time. -/
lemma ir_int_kernel {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (q : ℝ) (z z' : Phase) :
    IntervalIntegrable (fun u => q • outForce χ ζ ε d ((φ u a z).1 - (φ u a z').1)) volume c e := by
  haveI : IsFiniteMeasure (volume.restrict (uIoc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
  have hg : ContinuousOn (fun u => (φ u a z).1 - (φ u a z').1) (uIcc c e) :=
    (ir_cont hφ ha hc he z).sub (ir_cont hφ ha hc he z')
  have hm : AEMeasurable (fun u => (φ u a z).1 - (φ u a z').1) (volume.restrict (uIoc c e)) :=
    (hg.mono Set.uIoc_subset_uIcc).aemeasurable measurableSet_uIoc
  have hk : Measurable (fun x : Pos => q • outForce χ ζ ε d x) :=
    (xt_out_meas hχ hζ hε d).const_smul q
  rw [intervalIntegrable_iff]
  refine Integrable.mono' (integrable_const (|q| * (16 / d ^ 2))) (hk.comp_aemeasurable hm).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 (abs_nonneg _)

/-- The field term `(N-1)⁻¹ E_u(φ_u z)` is interval integrable in time. -/
lemma ir_E_int {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    (N : ℕ) (z : Phase) :
    IntervalIntegrable (fun u => ((N : ℝ) - 1)⁻¹ • E f u (φ u a z).1) volume c e := by
  have hcl : Continuous (fun u : ℝ => ((N : ℝ) - 1)⁻¹ •
      E f (max (min c e) (min u (max c e))) (φ (max (min c e) (min u (max c e))) a z).1) :=
    (ib_E_cont hf hφ ha hc he z).const_smul (((N : ℝ) - 1)⁻¹)
  have hcl' := hcl.intervalIntegrable (μ := volume) c e
  rw [intervalIntegrable_iff] at hcl' ⊢
  refine hcl'.congr_fun (fun u hu => ?_) measurableSet_uIoc
  dsimp only
  rw [ib_clamp_id (Set.uIoc_subset_uIcc hu)]

/-- **Row identity, first family.** The time integral over `[c,e]` of `outRow` is the sum over the sources of the
centred kernel `ii_Y` (with `S = univ`), plus `|S.erase i|` times the bias `D_i`. -/
lemma ir_row_first {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (N : ℕ) (Z : Config N) (S : Finset (Fin N)) (i : Fin N) :
    ∫ u in c..e, outRow (outForce χ ζ ε d) f u (fun j => φ u a (Z j)) S i =
      ∑ k ∈ S.erase i, ii_Y (RepulsiveChaos.markLaw f a)
          (ic_W χ ζ ε d (charge N) φ a c e Set.univ) (Z i) (Z k) +
        (S.erase i).card • ((∫ w, im_UI χ ζ ε d (charge N) φ a c e (Z i) w ∂(RepulsiveChaos.markLaw f a)) -
          ∫ u in c..e, ((N : ℝ) - 1)⁻¹ • E f u (φ u a (Z i)).1) := by
  have hWu : ∀ z w, ic_W χ ζ ε d (charge N) φ a c e Set.univ z w = im_UI χ ζ ε d (charge N) φ a c e z w := by
    intro z w
    simp [ic_W]
  unfold outRow
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ k ∈ S.erase i, ∫ u in c..e, (charge N • outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1)
        - ((N : ℝ) - 1)⁻¹ • E f u (φ u a (Z i)).1) =
        ii_Y (RepulsiveChaos.markLaw f a) (ic_W χ ζ ε d (charge N) φ a c e Set.univ) (Z i) (Z k) +
          ((∫ w, im_UI χ ζ ε d (charge N) φ a c e (Z i) w ∂(RepulsiveChaos.markLaw f a)) -
            ∫ u in c..e, ((N : ℝ) - 1)⁻¹ • E f u (φ u a (Z i)).1) := by
      intro k _
      rw [intervalIntegral.integral_sub (ir_int_kernel hχ hζ hφ ha hc he hε hd _ _ _)
        (ir_E_int hf hφ ha hc he N _)]
      unfold ii_Y ii_mean
      simp only [hWu]
      have : ∫ u in c..e, charge N • outForce χ ζ ε d ((φ u a (Z i)).1 - (φ u a (Z k)).1) = im_UI χ ζ ε d (charge N) φ a c e (Z i) (Z k) := rfl
      rw [this, sub_add_sub_cancel]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const]
  · intro k _
    exact (ir_int_kernel hχ hζ hφ ha hc he hε hd _ _ _).sub (ir_E_int hf hφ ha hc he N _)

/-- The restriction set `{(z,z') : ℓ < |X_b(z) - X_b(z')|}` of the terminal family. -/
def ir_Sℓ {φ : ℝ → ℝ → Phase → Phase} (a b ℓ : ℝ) : Set (Phase × Phase) :=
  {p | ℓ < ‖(φ b a p.1).1 - (φ b a p.2).1‖}

/-- The map `z ↦ φ_b(a, z)` is continuous. -/
lemma ir_cont_z {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a b : ℝ} (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) :
    Continuous (fun z : Phase => φ b a z) := by
  have hJ := im_cont_var hφ ha (S := {b}) (Set.singleton_subset_iff.2 hb)
  have hg : Continuous (fun z : Phase => ((b, z) : ℝ × Phase)) := continuous_const.prodMk continuous_id
  have h : ContinuousOn (fun z : Phase => φ b a z) univ :=
    hJ.comp hg.continuousOn (fun z _ => ⟨Set.mem_singleton b, mem_univ z⟩)
  exact continuousOn_univ.mp h

/-- The terminal restriction set is measurable. -/
lemma ir_S_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a b : ℝ} (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (ℓ : ℝ) :
    MeasurableSet (ir_Sℓ (φ := φ) a b ℓ) := by
  have hc := ir_cont_z hφ ha hb
  have h1 : Continuous (fun p : Phase × Phase => (φ b a p.1).1) := (continuous_fst.comp hc).comp continuous_fst
  have h2 : Continuous (fun p : Phase × Phase => (φ b a p.2).1) := (continuous_fst.comp hc).comp continuous_snd
  exact measurableSet_lt measurable_const ((h1.sub h2).norm.measurable)

/-- **Row identity, second family.** The time integral of `outRowTerminal` (exact centring) is the sum over the
sources of the centred kernel `ii_Y` of `ic_W` with the restriction set `ir_Sℓ`. -/
lemma ir_row_second {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a b c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad)
    (he : e ∈ paddedWindow T pad) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (ℓ : ℝ) (N : ℕ) (Z : Config N)
    (S : Finset (Fin N)) (i : Fin N) :
    ∫ u in c..e, outRowTerminal (outForce χ ζ ε d) f φ a b ℓ u Z S i =
      ∑ k ∈ S.erase i, ii_Y (RepulsiveChaos.markLaw f a)
        (ic_W χ ζ ε d (charge N) φ a c e (ir_Sℓ (φ := φ) a b ℓ)) (Z i) (Z k) := by
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (dns_markLaw_facts hf.toDensData a ha).1
  have hS : uIoc c e ⊆ paddedWindow T pad := (Set.uIoc_subset_uIcc).trans (ib_uIcc_sub hc he)
  have hSm := ir_S_meas hφ ha hb ℓ
  set U : ℝ → Phase → Phase → Pos := fun u z z' =>
    if ℓ < ‖(φ b a z).1 - (φ b a z').1‖ then charge N • outForce χ ζ ε d ((φ u a z).1 - (φ u a z').1) else 0
    with hUdef
  set W : Phase → Phase → Pos := ic_W χ ζ ε d (charge N) φ a c e (ir_Sℓ (φ := φ) a b ℓ) with hWdef
  have hrow : ∀ u, outRowTerminal (outForce χ ζ ε d) f φ a b ℓ u Z S i =
      ∑ k ∈ S.erase i, (U u (Z i) (Z k) - ∫ z', U u (Z i) z' ∂(RepulsiveChaos.markLaw f a)) := fun u => rfl
  have hic : ∀ z z', ∫ u in c..e, U u z z' = W z z' := by
    intro z z'
    by_cases h : ℓ < ‖(φ b a z).1 - (φ b a z').1‖
    · have hmem : (z, z') ∈ ir_Sℓ (φ := φ) a b ℓ := h
      simp only [hWdef, ic_W, Set.indicator_of_mem hmem, im_UI, hUdef, if_pos h]
    · have hnmem : (z, z') ∉ ir_Sℓ (φ := φ) a b ℓ := h
      simp only [hWdef, ic_W, Set.indicator_of_notMem hnmem, hUdef, if_neg h]
      simp
  have hB : ∀ u z w, ‖U u z w‖ ≤ |charge N| * (16 / d ^ 2) := by
    intro u z w
    by_cases h : ℓ < ‖(φ b a z).1 - (φ b a w).1‖
    · simp only [hUdef, if_pos h]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 (abs_nonneg _)
    · simp only [hUdef, if_neg h, norm_zero]
      positivity
  have hUint : ∀ z z', IntervalIntegrable (fun u => U u z z') volume c e := by
    intro z z'
    by_cases h : ℓ < ‖(φ b a z).1 - (φ b a z').1‖
    · have heq : (fun u => U u z z') = fun u => charge N • outForce χ ζ ε d ((φ u a z).1 - (φ u a z').1) :=
        funext fun u => by simp only [hUdef, if_pos h]
      rw [heq]
      exact ir_int_kernel hχ hζ hφ ha hc he hε hd _ z z'
    · have heq : (fun u => U u z z') = fun _ => 0 := funext fun u => by simp only [hUdef, if_neg h]
      rw [heq]
      exact intervalIntegrable_const
  -- measurability of the joint integrand in (u, w) for fixed source z
  have hF : ∀ z, AEMeasurable (fun p : ℝ × Phase => U p.1 z p.2)
      ((volume.restrict (uIoc c e)).prod (RepulsiveChaos.markLaw f a)) := by
    intro z
    have hc := ir_cont_z hφ ha hb
    have h2 : Continuous (fun p : ℝ × Phase => (φ b a p.2).1) := (continuous_fst.comp hc).comp continuous_snd
    have hT : MeasurableSet {p : ℝ × Phase | ℓ < ‖(φ b a z).1 - (φ b a p.2).1‖} :=
      measurableSet_lt measurable_const ((continuous_const.sub h2).norm.measurable)
    have hI := ((im_aemeas (d := d) (q := charge N) hχ hζ hε hφ ha hS measurableSet_uIoc
      (RepulsiveChaos.markLaw f a) z)).indicator hT
    refine hI.congr (ae_of_all _ fun p => ?_)
    simp only [hUdef, Set.indicator_apply, Set.mem_setOf_eq]
  have hAint : IntervalIntegrable (fun u => ∫ w, U u (Z i) w ∂(RepulsiveChaos.markLaw f a)) volume c e := by
    haveI : IsFiniteMeasure (volume.restrict (uIoc c e)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
    have hAm : AEStronglyMeasurable (fun u => ∫ w, U u (Z i) w ∂(RepulsiveChaos.markLaw f a))
        (volume.restrict (uIoc c e)) :=
      (hF (Z i)).aestronglyMeasurable.integral_prod_right'
    rw [intervalIntegrable_iff]
    exact Integrable.mono' (integrable_const (|charge N| * (16 / d ^ 2))) hAm
      (ae_of_all _ fun u => (norm_integral_le_of_norm_le_const (ae_of_all _ fun w => hB u (Z i) w)).trans (by simp))
  have hA : ∫ u in c..e, ∫ w, U u (Z i) w ∂(RepulsiveChaos.markLaw f a) =
      ∫ w, W (Z i) w ∂(RepulsiveChaos.markLaw f a) := by
    rw [← ib_swap (F := fun u w => U u (Z i) w) (hF (Z i)) (fun u w => hB u (Z i) w)]
    congr 1
    funext w
    exact hic (Z i) w
  simp only [hrow]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_sub (hUint _ _) hAint, hic, hA]
    unfold ii_Y ii_mean
    rfl
  · intro k _
    exact (hUint _ _).sub hAint

end ChaosF.Proofs
