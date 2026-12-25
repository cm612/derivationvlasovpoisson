module

public import ChaosF.Section3.Proofs.MxBalA2
public import ChaosF.Section3.Proofs.CpTime

/-! # Part F, Section 3: the family of sources is a test function (FILE MxBalB, prefix `mx_`)

`mx_fam_test`: for a finite family of sources `mx_Src` with end times `τ j ∈ [0, T]`, the function
`mx_fam S k τ X V` is a `Work.Test` on `[0, T]` with jump set `J₀ ∪ S.image τ`. The time regularity
is the one of `cp_g_test`: on an interval `(a, b)` free of the jump set, the sources present are
those with `b ≤ τ j`, and their `i`-th `z`-derivatives are `C¹` in `(u, z)`. -/

@[expose] public section

namespace ChaosF

namespace Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

theorem mx_fam_test {T : ℝ} {S : Finset (Fin N)} {J₀ : Finset ℝ} {X V X' V' : Fin N → ℝ → Pos}
    (hs : mx_Src T S J₀ X V X' V') (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (τ : Fin N → ℝ)
    (hτ : ∀ j ∈ S, τ j ∈ Icc 0 T) :
    Work.Test T (mx_fam S k τ X V) (J₀ ∪ S.image τ) := by
  refine ⟨fun u => ?_, ?_, ?_⟩
  · unfold mx_fam
    exact ContDiff.sum (fun j _ => hk.comp (by fun_prop))
  · intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · exact hs.jumps t h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact hτ j hj
  · intro i _ a b ha hab hb hdisj
    have hdJ : Disjoint (Ioo a b) (J₀ : Set ℝ) :=
      Disjoint.mono_right (Finset.coe_subset.2 Finset.subset_union_left) hdisj
    refine ⟨fun p : ℝ × Phase => ∑ j ∈ S.filter (fun j => b ≤ τ j),
        iteratedFDeriv ℝ i (fun z : Phase => k (z.1 - X j p.1, z.2 - V j p.1)) p.2, ?_, ?_⟩
    · refine ContDiffOn.sum (fun j hj => ?_)
      have hX := (hs.piece j (Finset.mem_filter.1 hj).1 a b ha hab hb hdJ).1
      have hV := (hs.piece j (Finset.mem_filter.1 hj).1 a b ha hab hb hdJ).2
      have hΨ : ContDiff ℝ (⊤ : ℕ∞) (fun pz : (Pos × Pos) × Phase => k (pz.2.1 - pz.1.1, pz.2.2 - pz.1.2)) :=
        hk.comp (by fun_prop)
      have hΦ := cp_iter_contDiff (fun (c : Pos × Pos) (z : Phase) => k (z.1 - c.1, z.2 - c.2)) hΨ i
      have hK1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun pz : (Pos × Pos) × Phase =>
          iteratedFDeriv ℝ i (fun z : Phase => k (z.1 - pz.1.1, z.2 - pz.1.2)) pz.2) :=
        hΦ.of_le (by simp)
      have hcX : ContDiffOn ℝ 1 (fun p : ℝ × Phase => X j p.1) (Icc a b ×ˢ univ) :=
        hX.comp contDiff_fst.contDiffOn (fun p hp => hp.1)
      have hcV : ContDiffOn ℝ 1 (fun p : ℝ × Phase => V j p.1) (Icc a b ×ˢ univ) :=
        hV.comp contDiff_fst.contDiffOn (fun p hp => hp.1)
      have hcurve : ContDiffOn ℝ 1
          (fun p : ℝ × Phase => (((X j p.1, V j p.1) : Pos × Pos), p.2)) (Icc a b ×ˢ univ) :=
        (hcX.prodMk hcV).prodMk contDiffOn_snd
      exact hK1.comp_contDiffOn hcurve
    · intro u hu z
      have hnot : ∀ j ∈ S, τ j ∉ Ioo a b := fun j hj h =>
        Set.disjoint_left.1 hdisj h (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem τ hj)))
      have key : ∀ j ∈ S, (u < τ j ↔ b ≤ τ j) := by
        intro j hj
        constructor
        · intro h
          by_contra hc
          exact hnot j hj ⟨hu.1.trans h, not_le.1 hc⟩
        · intro h
          exact hu.2.trans_le h
      have hfilt : S.filter (fun j => u < τ j) = S.filter (fun j => b ≤ τ j) :=
        Finset.filter_congr (fun j hj => key j hj)
      have hfun : mx_fam S k τ X V u = fun z : Phase =>
          ∑ j ∈ S.filter (fun j => b ≤ τ j), k (z.1 - X j u, z.2 - V j u) := by
        funext z
        unfold mx_fam
        rw [hfilt]
      show ∑ j ∈ S.filter (fun j => b ≤ τ j),
          iteratedFDeriv ℝ i (fun z : Phase => k (z.1 - X j u, z.2 - V j u)) z = _
      rw [hfun, cp_iter_sum (S.filter (fun j => b ≤ τ j))
        (fun j (z : Phase) => k (z.1 - X j u, z.2 - V j u))
        (fun j _ => hk.comp (by fun_prop)) i z]

end Proofs

end ChaosF
