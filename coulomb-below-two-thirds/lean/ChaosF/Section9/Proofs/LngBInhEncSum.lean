module

public import ChaosF.Section9.Proofs.LngBInhEncIntegral

/-! # Part F, Section 9: summing encounter tests over the prefix (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 MeasureTheory Set Classical

theorem lngB_inh_enc_sum {N : ℕ} (D : Block N) (H : Entries N) (hN : 2 ≤ N)
    (hh : IsHistory D H) {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : Physical D T pad f)
    (hfree : ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j →
      ‖Sparse.mark (sc xT N) 0 u (D.γ u j) - Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ ≤ sc xr N / 100)
    {n : ℕ} {t Cs : ℝ} (hp : Prefix D H Cs n t) :
    let A := (Finset.range (min n H.len)).filter (ByEncounter D H)
    ∃ jj : ℕ → Fin N, (∀ α ∈ A, jj α ∈ grp D (H.rep α)) ∧
      IntervalIntegrable (fun u => ∑ α ∈ A, lngB_inh_ga D H jj α u) volume 0 t ∧
      (A.card : ℝ) ≤ (∫ u in (0 : ℝ)..t, ∑ α ∈ A, lngB_inh_ga D H jj α u) ∧
      ∀ u, 0 ≤ u → u < t → ∑ α ∈ A, lngB_inh_ga D H jj α u =
        ∑ α ∈ A.filter (fun α => u < H.time α), ∑ i ∈ cur D H u,
          ec_gi D (sc xT N) (sc xr N) (Sparse.mark (sc xT N) 0 0 (D.γ 0 (jj α))) i u := by
  intro A
  obtain ⟨jj, hjj⟩ := lngB_inh_enc_data D H hN hh hD hfree
  have hmem (α : ℕ) (ha : α ∈ A) : α < n ∧ α < H.len ∧ ByEncounter D H α := by
    obtain ⟨ha', henc⟩ := Finset.mem_filter.mp ha
    obtain ⟨han, hal⟩ := lt_min_iff.mp (Finset.mem_range.mp ha')
    exact ⟨han, hal, henc⟩
  have ht : t ∈ Icc 0 D.tf := ⟨hp.1.2.1, hp.1.2.2.1⟩
  have hi (α : ℕ) (_hα : α ∈ A) : IntervalIntegrable (lngB_inh_ga D H jj α) volume 0 t :=
    lngB_inh_ga_int D H hD hN jj α ht
  refine ⟨jj, fun α ha => (hjj α (hmem α ha).2.1 (hmem α ha).2.2).1, ?_, ?_, ?_⟩
  · have he : (fun u => ∑ α ∈ A, lngB_inh_ga D H jj α u) = ∑ α ∈ A, lngB_inh_ga D H jj α := by
      funext u
      exact (Finset.sum_apply u A (lngB_inh_ga D H jj)).symm
    rw [he]
    exact IntervalIntegrable.sum A hi
  · calc
      (A.card : ℝ) = ∑ _α ∈ A, (1 : ℝ) := by simp
      _ ≤ ∑ α ∈ A, ∫ u in (0 : ℝ)..t, lngB_inh_ga D H jj α u := by
        refine Finset.sum_le_sum fun α ha => ?_
        exact lngB_inh_ga_one D H hD hN hh jj (hmem α ha).1 hp hjj (hmem α ha).2.2
      _ = _ := (intervalIntegral.integral_finsetSum hi).symm
  · intro u hu _hut
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun α ha => ?_
    by_cases h : u < H.time α
    · have hal := (hmem α ha).2.1
      have htime := hh.range α hal
      have hcur : Current D H α (H.time α) :=
        ⟨hal.le, htime.1, htime.2, fun i hi => hh.mono i α hi.le hal, fun _ => le_rfl⟩
      have hm := lngB_members_prefix D H hh hcur (show u ∈ Ico 0 (H.time α) from ⟨hu, h⟩)
      rw [ite_eq_left h, ← hm, Sparse.members, Finset.sum_filter]
      simp only [lngB_inh_ga, h, and_true]
    · simp [lngB_inh_ga, h]

end ChaosF.Proofs
