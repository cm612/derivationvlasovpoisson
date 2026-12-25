module

public import RieszChaos.ProofsB.N2.N2TimeMeas

/-!
# N2: bounds for the centring field of the annular kernel

The centring `w ↦ ∫ rawKernel(r,s,z,w) dμ_s(w)` is bounded by the shell sum
estimate, and pointwise by `c^{-α}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Indicator translation: the shell indicator on pairs with the first variable
fixed equals the one-variable indicator of the relative ball. -/
lemma indicator_relPos_pair_left (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (z : Phase)
    (a : ℝ) (w : Phase) :
    Set.indicator {p : Phase × Phase | ‖relPos Φ r s p.1 p.2‖ ≤ a}
        (fun _ => (1 : ℝ)) (z, w) =
      Set.indicator {x : Phase | ‖relPos Φ r s z x‖ ≤ a} (fun _ => (1 : ℝ)) w := by
  by_cases h : ‖relPos Φ r s z w‖ ≤ a <;> simp [h]

/-- Indicator translation with the second variable fixed. -/
lemma indicator_relPos_pair_right (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (w : Phase)
    (a : ℝ) (z : Phase) :
    Set.indicator {p : Phase × Phase | ‖relPos Φ r s p.1 p.2‖ ≤ a}
        (fun _ => (1 : ℝ)) (z, w) =
      Set.indicator {x : Phase | ‖relPos Φ r s x w‖ ≤ a} (fun _ => (1 : ℝ)) z := by
  by_cases h : ‖relPos Φ r s z w‖ ≤ a <;> simp [h]

/-- Shell-sum bound for the centring field. -/
lemma norm_centring_le {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : 0 < α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu d : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    (hdα : α ≤ 2 - d) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (h2B : 2 * B ≤ 1)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hvisit : ∀ a : ℝ, 0 < a → ∀ z' : Phase,
      (vlasovMeasure f s).real {z : Phase |
        ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} ≤ Cv * a ^ 3)
    (z : Phase) :
    ‖centring α f χ B c nu Φ r s z‖ ≤ Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  let μ := vlasovMeasure f s
  let E : ℕ → Set Phase := fun j => {w | ‖relPos Φ r s z w‖ ≤ shellA B j}
  have hEmeas : ∀ j, MeasurableSet (E j) := fun j =>
    measurableSet_relPos_row hframe hr hs z (shellA B j)
  have hμE : ∀ j, μ.real (E j) ≤ Cv * (shellA B j) ^ (3 : ℕ) := by
    intro j
    have h := hvisit (shellA B j) (shellA_pos hB j) z
    have hset : E j = {w : Phase |
        ‖position (Φ r s w) - position (Φ r s z)‖ ≤ shellA B j} := by
      ext w
      simp only [E, Set.mem_ofPred_eq, relPos, norm_sub_rev]
    rw [hset]
    exact h
  have hraw_int : Integrable (fun w => rawKernel α χ B c nu Φ r s z w) μ :=
    integrable_rawKernel_row hframe hr hs hχ hB hc hnu hcB hα z
  have hsum_int := integrable_shell_sum (μ := μ) (B := B) (d := d)
    (J := shellJ B c) (E := E) hB hEmeas
  have hnorm_le : ∀ w, ‖rawKernel α χ B c nu Φ r s z w‖ ≤
      ∑ j ∈ Finset.range (shellJ B c),
        shellM B d j * (E j).indicator (fun _ => (1 : ℝ)) w := by
    intro w
    have h := norm_rawKernel_le_shellSum hχ hB hc hnu hcB hdα hα h2B Φ r s z w
    refine h.trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [indicator_relPos_pair_left Φ r s z (shellA B j) w]
  calc ‖centring α f χ B c nu Φ r s z‖
      ≤ ∫ w, ‖rawKernel α χ B c nu Φ r s z w‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ w, (∑ j ∈ Finset.range (shellJ B c),
          shellM B d j * (E j).indicator (fun _ => (1 : ℝ)) w) ∂μ :=
        integral_mono hraw_int.norm hsum_int hnorm_le
    _ ≤ Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d) :=
        integral_shell_sum_le hB hd0 hdhalf hCv hEmeas hμE

/-- Pointwise `c^{-α}` bound for the centring field. -/
lemma norm_centring_le_cpow {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : 0 < α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    (z : Phase) :
    ‖centring α f χ B c nu Φ r s z‖ ≤ c ^ (-α) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  let μ := vlasovMeasure f s
  have hraw_int : Integrable (fun w => rawKernel α χ B c nu Φ r s z w) μ :=
    integrable_rawKernel_row hframe hr hs hχ hB hc hnu hcB hα z
  have hbound : ∀ w, ‖rawKernel α χ B c nu Φ r s z w‖ ≤ c ^ (-α) :=
    fun w => norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ r s z w
  have hconst_int : Integrable (fun _ : Phase => c ^ (-α)) μ := integrable_const _
  calc ‖centring α f χ B c nu Φ r s z‖
      ≤ ∫ w, ‖rawKernel α χ B c nu Φ r s z w‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _w : Phase, c ^ (-α) ∂μ := integral_mono hraw_int.norm hconst_int hbound
    _ = c ^ (-α) := by
        rw [integral_const]
        have hμ1 : μ.real Set.univ = 1 := by rw [measureReal_def]; simp
        rw [hμ1, one_smul]

end RieszChaos.N2
