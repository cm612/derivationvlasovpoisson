module

public import ChaosF.Section9.Proofs.LngCSlowPoint
public import ChaosF.Section9.Proofs.LngCSlowTruncate

/-! Restriction of each box test to the times when both labels are eligible. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open S9 MeasureTheory Set Classical

variable {N : ℕ}

noncomputable def lngC_slow_total (D : Block N) (H : Entries N) (n : ℕ)
    (j : cp_Lat → Fin N) (S : Finset cp_Lat) (F : cp_Lat → Fin N → ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ before D H n, ∑ e ∈ S, lngC_slow_gate (entry D H i) (entry D H (j e)) (F e i) u

lemma lngC_slow_total_eq (D : Block N) (H : Entries N) (hH : IsHistory D H)
    {n : ℕ} {t u : ℝ} (hc : Current D H n t) (hu : u ∈ Ico 0 t)
    (j : cp_Lat → Fin N) (S : Finset cp_Lat) (F : cp_Lat → Fin N → ℝ → ℝ) :
    lngC_slow_total D H n j S F u =
      ∑ e ∈ S.filter (fun e => u < entry D H (j e)), ∑ i ∈ cur D H u, F e i u := by
  rw [lngC_slow_total,Finset.sum_comm,← lngB_members_prefix D H hH hc hu,
    Sparse.members, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : u < entry D H (j e) <;> simp [lngC_slow_gate, he, Finset.sum_filter]

lemma lngC_slow_total_int (D : Block N) (H : Entries N) (n : ℕ)
    (j : cp_Lat → Fin N) (S : Finset cp_Lat) (F : cp_Lat → Fin N → ℝ → ℝ)
    {σ τ : ℝ} (hst : σ ≤ τ) (hc : ∀ e i, ContinuousOn (F e i) (Icc σ τ)) :
    IntervalIntegrable (lngC_slow_total D H n j S F) volume σ τ ∧
    (∫ u in σ..τ, lngC_slow_total D H n j S F u) =
      ∑ i ∈ before D H n, ∑ e ∈ S, ∫ u in σ..τ,
        lngC_slow_gate (entry D H i) (entry D H (j e)) (F e i) u := by
  let g (i : Fin N) (e : cp_Lat) := lngC_slow_gate (entry D H i) (entry D H (j e)) (F e i)
  let G (i : Fin N) (u : ℝ) := ∑ e ∈ S, g i e u
  have hg (i e) (_ : e ∈ S) : IntervalIntegrable (g i e) volume σ τ :=
    lngC_slow_gate_int hst _ _ (hc e i)
  have hG (i : Fin N) (_ : i ∈ before D H n) : IntervalIntegrable (G i) volume σ τ := by
    simpa only [G, Finset.sum_fn] using IntervalIntegrable.sum S (hg i)
  constructor
  · change IntervalIntegrable (fun u => ∑ i ∈ before D H n, G i u) volume σ τ
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (before D H n) hG
  · exact (intervalIntegral.integral_finsetSum hG).trans
      (Finset.sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum (hg i))

end ChaosF.Proofs
