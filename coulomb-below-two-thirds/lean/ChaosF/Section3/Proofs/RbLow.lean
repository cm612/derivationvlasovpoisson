module

public import ChaosF.Section3.Proofs.RbInit
public import ChaosF.Section3.Proofs.RegHyp

/-! # Part F, Section 3: the labels of reach at the low levels (prefix `rch_`)

`rch_low_medium`: the medium labels whose group maximum `𝒜_j(t)` reaches `D_x` are at most `m₀ M / D_x`
in number, where `M = C L^m k d₀ P^{2c}` is the medium bound of `rch_mixed_cls`.  Each such group has a
member with `A_k(t) ≥ D_x`, the groups are disjoint, and they have at most `m₀` labels (a group meeting
`O` has `A = 0` on it, so every group in reach avoids `O`).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Finset
open Entries VisitTest

/-- The medium labels of reach `x` at time `t`: at most `m₀ M / D_x`. -/
theorem rch_low_medium (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ x : ℝ, 0 ≤ x →
        ((Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD x) N ≤ H.Amax D t j)).card : ℝ) *
            sc (eD x) N ≤ m₀ * (C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N) := by
  obtain ⟨C, hC, m, N₀, h⟩ := rch_mixed_cls ζ hζ T pad Cf cf m₀ m₁ hM K CR hK hCR
  refine ⟨C, hC, m, N₀, fun f N hN hN2 D hζD hR H hH n t hP x _ => ?_⟩
  have hD := hR.physical
  have ht : 0 ≤ t := hP.1.2.1
  have hcls := (h f N hN hN2 D hζD hR H hH n t hP).1
  have hpos : 0 < sc (eD x) N := by
    unfold sc
    exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  -- each group in reach has a member with `A ≥ D_x`, which is medium and not in `O`
  have hmem : ∀ a ∈ Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD x) N ≤ H.Amax D t j),
      ∃ k ∈ D.grp a, sc (eD x) N ≤ H.A D t k := by
    intro a ha
    have hA := (Finset.mem_filter.1 ha).2.2
    unfold Entries.Amax at hA
    exact (le_sSup_finset_iff (D.grp a) ⟨a, grp_self D a⟩ (fun i => H.A D t i) _).1 hA
  have hkO : ∀ a ∈ Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD x) N ≤ H.Amax D t j),
      ∃ k ∈ D.grp a, k ∉ D.O ∧ sc (eD x) N ≤ H.A D t k := by
    intro a ha
    obtain ⟨k, hk, hkA⟩ := hmem a ha
    refine ⟨k, hk, fun hkO => ?_, hkA⟩
    rw [rg_A_omit D H ht hkO] at hkA
    linarith
  let w : Fin N → ℝ := fun k => if D.kind k = .medium then H.A D t k else 0
  have hw0 : ∀ k, 0 ≤ w k := by
    intro k
    simp only [w]
    split_ifs
    · exact rh_A_nonneg D hD H hH ht k
    · exact le_rfl
  have hdisj : (((Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD x) N ≤ H.Amax D t j)).image
      D.grp : Finset (Finset (Fin N))) : Set (Finset (Fin N))).PairwiseDisjoint id := by
    intro g1 hg1 g2 hg2 hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg1)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg2)
    simp only [Function.onFun, id]
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    have e1 := rh_grp_eq D hx1
    have e2 := rh_grp_eq D hx2
    exact hne (e1.symm.trans e2)
  have hcard : ∀ g ∈ (Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD x) N ≤ H.Amax D t j)).image
      D.grp, g.card ≤ m₀ := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨k, hk, hkO, -⟩ := hkO a ha
    have hc : (D.grp k).card ≤ m₀ := hR.ref.size k hkO
    rw [rh_grp_eq D hk] at hc
    exact hc
  have hS : ∀ j ∈ Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD x) N ≤ H.Amax D t j),
      ∃ g ∈ (Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD x) N ≤ H.Amax D t j)).image D.grp,
        j ∈ g := fun j hj =>
    ⟨D.grp j, Finset.mem_image_of_mem _ hj, grp_self D j⟩
  have hw : ∀ g ∈ (Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD x) N ≤ H.Amax D t j)).image
      D.grp, ∃ j ∈ g, sc (eD x) N ≤ w j := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨k, hk, -, hkA⟩ := hkO a ha
    refine ⟨k, hk, ?_⟩
    have hka : D.kind k = D.kind a := (rh_grp D hD H hk).1
    have hamed : D.kind a = .medium := (Finset.mem_filter.1 ha).2.1
    simp only [w, hka, hamed, if_true]
    exact hkA
  have key := rch_count _ m₀ hdisj hcard _ hS w hw0 (sc (eD x) N) hpos.le hw
  have hsum : ∑ j, w j = ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .medium), H.A D t j := by
    rw [Finset.sum_filter]
  rw [hsum] at key
  calc _ ≤ (m₀ : ℝ) * ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .medium), H.A D t j := key
    _ ≤ (m₀ : ℝ) * (C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N) :=
      mul_le_mul_of_nonneg_left hcls (Nat.cast_nonneg _)

end ChaosF.Proofs
