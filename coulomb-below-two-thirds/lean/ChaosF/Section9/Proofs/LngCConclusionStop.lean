module

public import ChaosF.Section9.Proofs.LngBExtPre
public import ChaosF.Section9.Proofs.LngBInhMarkFirst
public import ChaosF.Section9.Proofs.LngCConclusionMarks

/-! Exclude the provisional stopping thresholds on the full long interval. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open S3 (Block Entries sc)
open S9
open scoped BigOperators

/-- If every admissible prefix improves both stopping bounds, the full history is admissible. -/
theorem lngC_conc_stop {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (H : Entries N) (hh : IsHistory D H) (m₀ : ℕ)
    (hsize : ∀ i, i ∉ D.O → (grp D i).card ≤ m₀) (hm : (m₀ : ℝ) ≤ D.k / 2)
    (hinit : (D.O.card : ℝ) ≤ D.k) (Cs : ℝ) (hCs : 0 < Cs * (D.k * sc xT N))
    (hstop : ∀ n t, Prefix D H Cs n t → ((before D H n).card : ℝ) < D.k / 2 ∧
      extB D H t < Cs * (D.k * sc xT N)) : Prefix D H Cs H.len D.tf := by
  let F (u : ℝ) := ∑ i ∈ cur D H u,
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ cur D H u), D.F u i j
  have htf : D.tf ∈ Icc 0 D.tf := ⟨hD.range.1, le_rfl⟩
  have hint : IntervalIntegrable F volume 0 D.tf := lngB_extB_integrable hN D hD H htf
  have hF (u : ℝ) : 0 ≤ F u := by
    unfold F
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    unfold Block.F Sparse.pairF charge
    positivity
  have hmono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.tf) : extB D H s ≤ extB D H t :=
    intervalIntegral.integral_mono_interval le_rfl hs hst (Filter.Eventually.of_forall hF)
      (lngB_extB_integrable hN D hD H ⟨hs.trans hst, ht⟩)
  have hcont : ContinuousOn (fun t => extB D H t) (Icc 0 D.tf) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hint
      (show (0 : ℝ) ∈ uIcc 0 D.tf by rw [uIcc_of_le htf.1]; exact ⟨le_rfl, htf.1⟩)
    simpa only [uIcc_of_le htf.1, extB, F] using h
  let K := Cs * (D.k * sc xT N)
  have hprefix (n : ℕ) (t : ℝ) (hcur : Current D H n t) (hB : extB D H t ≤ K) :
      Prefix D H Cs n t := by
    have hcard : ∀ m ≤ n, ((before D H m).card : ℝ) ≤ D.k := by
      intro m
      induction m with
      | zero =>
        intro _
        simpa only [before, Nat.zero_min, Finset.range_zero, Finset.biUnion_empty, Finset.union_empty] using hinit
      | succ m ih =>
        intro hmn
        have hmn' : m < n := by omega
        have hml : m < H.len := hmn'.trans_le hcur.1
        have ht_m := hh.range m hml
        have hcur_m : Current D H m (H.time m) :=
          ⟨hml.le, ht_m.1, ht_m.2, fun j hj => hh.mono j m hj.le hml, fun _ => le_rfl⟩
        have hB_m : extB D H (H.time m) ≤ K :=
          (hmono ht_m.1 (hcur.2.2.2.1 m hmn') hcur.2.2.1).trans hB
        have hpm : Prefix D H Cs m (H.time m) := ⟨hcur_m, ih hmn'.le, hB_m⟩
        have himprove := (hstop m (H.time m) hpm).1
        have hstep := lngC_conc_succ D H hh hD.omitted m₀ hsize hml
        linarith only [himprove, hstep, hm]
    exact ⟨hcur, hcard n le_rfl, hB⟩
  have hlast : extB D H D.tf < K := by
    by_contra! hlast
    have hzero : extB D H 0 = 0 := by simp [extB]
    have hKi : K ∈ Icc (extB D H 0) (extB D H D.tf) := by rw [hzero]; exact ⟨hCs.le, hlast⟩
    obtain ⟨t, ht, hB⟩ := intermediate_value_Icc htf.1 hcont hKi
    have hp := hprefix (cc_cnt H t) t (lngB_mark_current D H ht) hB.le
    exact (hstop (cc_cnt H t) t hp).2.ne hB
  exact hprefix H.len D.tf
    ⟨le_rfl, htf.1, htf.2, fun i hi => (hh.range i hi).2, fun h => (lt_irrefl _ h).elim⟩ hlast.le

end ChaosF.Proofs
