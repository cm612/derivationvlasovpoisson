module

public import ChaosF.Section3.Proofs.RbInit
public import ChaosF.Section3.Proofs.RegHyp

/-! # Part F, Section 3: the primary labels of reach at the low levels (prefix `rch_`)

`rch_low_primary`: for `0 ≤ x ≤ c`, the primary labels whose group maximum `𝒜_j(t)` reaches `D_x` are at most
`m₀ M / D_x` in number, where `M` is the primary bound of `rch_mixed_stop`.  The stop of the plan at the level
`c` is `min (entry j) (min t (cr_c j))`; a group in reach has a member `k` (not in `O`) with `A_k(cr_x) ≥ D_x`,
and `A_k` at its stop is at least `A_k(cr_x)` since `cr_x ≤ cr_c` (the crossing times are monotone in the level).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Finset
open Entries VisitTest

variable {N : ℕ}

/-- The crossing time of a level is nondecreasing in the level, for a fixed label. -/
lemma rch_cr_mono (D : Block N) (H : Entries N) (t : ℝ) {x y : ℝ} (hxy : x ≤ y) (j : Fin N)
    (hx : ∃ v ∈ Icc 0 t, x ≤ H.Amax D v j) :
    rch_cr D H t x j ≤ rch_cr D H t y j := by
  obtain ⟨v₀, hv₀, hv₀'⟩ := hx
  have hxS : rch_cr D H t x j = sInf {v | v ∈ Icc 0 t ∧ x ≤ H.Amax D v j} := by
    unfold rch_cr
    rw [if_pos ⟨v₀, hv₀, hv₀'⟩]
  have hxbdd : BddBelow {v | v ∈ Icc 0 t ∧ x ≤ H.Amax D v j} := ⟨0, fun w hw => hw.1.1⟩
  by_cases hy : ∃ v ∈ Icc 0 t, y ≤ H.Amax D v j
  · obtain ⟨w₀, hw₀, hw₀'⟩ := hy
    have hyS : rch_cr D H t y j = sInf {v | v ∈ Icc 0 t ∧ y ≤ H.Amax D v j} := by
      unfold rch_cr
      rw [if_pos ⟨w₀, hw₀, hw₀'⟩]
    rw [hxS, hyS]
    exact csInf_le_csInf hxbdd ⟨w₀, hw₀, hw₀'⟩ (fun v hv => ⟨hv.1, hxy.trans hv.2⟩)
  · have hyt : rch_cr D H t y j = t + 1 := by
      unfold rch_cr
      rw [if_neg hy]
    rw [hxS, hyt]
    have h1 : sInf {v | v ∈ Icc 0 t ∧ x ≤ H.Amax D v j} ≤ v₀ := csInf_le hxbdd ⟨hv₀, hv₀'⟩
    linarith [hv₀.2]

/-- Labels with equal `𝒜` have equal crossing times. -/
lemma rch_cr_grp (D : Block N) (H : Entries N) (t x : ℝ) {j k : Fin N}
    (hk : ∀ v, H.Amax D v k = H.Amax D v j) : rch_cr D H t x k = rch_cr D H t x j := by
  unfold rch_cr
  simp only [hk]

/-- `A_k` depends on the time only through its minimum with the entry time of `k`. -/
lemma rch_A_min (D : Block N) (H : Entries N) (v : ℝ) (k : Fin N) :
    H.A D (min v (H.entry D k)) k = H.A D v k := by
  unfold Entries.A
  simp only [min_assoc, min_self]

/-- **The primary labels of reach at a low level** (the primary part of `rch_low`). -/
theorem rch_low_primary (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ x : ℝ, 0 ≤ x → x ≤ cStar →
        ((Finset.univ.filter (fun j => D.kind j = .primary ∧ sc (eD x) N ≤ H.Amax D t j)).card : ℝ) *
            sc (eD x) N ≤ m₀ * (C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N) := by
  obtain ⟨C, hC, m, N₀, h⟩ := rch_mixed_stop ζ hζ T pad Cf cf m₀ m₁ hpadpos hM K CR hK hCR
  refine ⟨C, hC, m, N₀, fun f N hN hN2 D hζD hR H hH n t hP x hx0 hxc => ?_⟩
  have hD := hR.physical
  have hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf := hH.range
  have ht : 0 ≤ t := hP.1.2.1
  have htf : t ≤ D.tf := hP.1.2.2.1
  have heP : 0 ≤ eP := by unfold eP eta; norm_num
  have hgl : IsLevel N cStar :=
    ⟨⟨by unfold cStar; norm_num, by unfold cStar EStar; norm_num⟩, Or.inl (by simp)⟩
  have hpos : 0 < sc (eD x) N := rch_sc_pos N hN2 _
  have hdx_le : sc (eD x) N ≤ sc (eD cStar) N :=
    rch_sc_mono N (by omega) (by unfold eD; linarith [mul_le_mul_of_nonneg_right hxc heP])
  -- the stop of the plan at the level `c`
  obtain ⟨stop, hstopdef⟩ : ∃ stop : Fin N → ℝ, ∀ j, stop j =
      min (H.entry D j) (min t (rch_cr D H t (sc (eD cStar) N) j)) := ⟨_, fun j => rfl⟩
  have hstop : ∀ j, 0 ≤ stop j ∧ stop j ≤ H.entry D j ∧ stop j ≤ t := by
    intro j
    rw [hstopdef j]
    refine ⟨le_min (entry_nonneg D hD.range.1 H hrange j) (le_min ht (rch_cr_nonneg D H t _ ht j)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _)⟩
  have hcl : ∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (stop j),
      u ≤ rch_cr D H t (sc (eD cStar) N) j ∨
        (u ≤ rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - cStar) * eP) N ∧
          H.Amax D u j ≤ sc (eD cStar) N) := by
    intro j _ u hu
    left
    have h1 : stop j ≤ rch_cr D H t (sc (eD cStar) N) j := by
      rw [hstopdef j]
      exact (min_le_right _ _).trans (min_le_right _ _)
    exact hu.2.trans h1
  have hsum := h f N hN hN2 D hζD hR H hH n t hP cStar hgl le_rfl stop hstop hcl
  -- every group in reach has a member outside `O` with `A` at its stop at least `D_x`
  have hmem : ∀ a ∈ Finset.univ.filter (fun j => D.kind j = .primary ∧ sc (eD x) N ≤ H.Amax D t j),
      ∃ k ∈ D.grp a, k ∉ D.O ∧ sc (eD x) N ≤ H.A D (stop k) k := by
    intro a ha
    have ha' := (Finset.mem_filter.1 ha).2
    have hxt : ∃ v ∈ Icc 0 t, sc (eD x) N ≤ H.Amax D v a := ⟨t, ⟨ht, le_rfl⟩, ha'.2⟩
    obtain ⟨hTaI, hTaA⟩ := rch_cr_spec D hD hN2 H hrange t (sc (eD x) N) ht htf a hxt
    unfold Entries.Amax at hTaA
    obtain ⟨k, hk, hkA⟩ := (le_sSup_finset_iff (D.grp a) ⟨a, grp_self D a⟩
      (fun i => H.A D (rch_cr D H t (sc (eD x) N) a) i) _).1 hTaA
    have hkA' : sc (eD x) N ≤ H.A D (rch_cr D H t (sc (eD x) N) a) k := hkA
    have hkeq := rh_grp D hD H hk
    have hkAmax : ∀ v, H.Amax D v k = H.Amax D v a := hkeq.2.2.1
    have hkO : k ∉ D.O := by
      intro hkO
      rw [rg_A_omit D H hTaI.1 hkO] at hkA'
      linarith
    have hcr_k : rch_cr D H t (sc (eD x) N) k = rch_cr D H t (sc (eD x) N) a :=
      rch_cr_grp D H t _ hkAmax
    have hT0k : rch_cr D H t (sc (eD x) N) a ≤ rch_cr D H t (sc (eD cStar) N) k := by
      rw [← hcr_k]
      exact rch_cr_mono D H t hdx_le k ⟨rch_cr D H t (sc (eD x) N) a, hTaI, by rw [hkAmax]; exact hTaA⟩
    have hstk : min (rch_cr D H t (sc (eD x) N) a) (H.entry D k) ≤ stop k := by
      rw [hstopdef k]
      exact le_min (min_le_right _ _) (le_min ((min_le_left _ _).trans hTaI.2)
        ((min_le_left _ _).trans hT0k))
    refine ⟨k, hk, hkO, ?_⟩
    calc sc (eD x) N ≤ H.A D (rch_cr D H t (sc (eD x) N) a) k := hkA'
      _ = H.A D (min (rch_cr D H t (sc (eD x) N) a) (H.entry D k)) k := (rch_A_min D H _ k).symm
      _ ≤ H.A D (stop k) k := rh_A_mono D hD hN2 H hH
          (le_min hTaI.1 (entry_nonneg D hD.range.1 H hrange k)) hstk ((hstop k).2.2.trans htf) k
  let w : Fin N → ℝ := fun k => if D.kind k = .primary then H.A D (stop k) k else 0
  have hw0 : ∀ k, 0 ≤ w k := by
    intro k
    simp only [w]
    split_ifs
    · exact rh_A_nonneg D hD H hH (hstop k).1 k
    · exact le_rfl
  have hdisj : (((Finset.univ.filter (fun j => D.kind j = .primary ∧ sc (eD x) N ≤ H.Amax D t j)).image
      D.grp : Finset (Finset (Fin N))) : Set (Finset (Fin N))).PairwiseDisjoint id := by
    intro g1 hg1 g2 hg2 hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg1)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg2)
    simp only [Function.onFun, id]
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    have e1 := rh_grp_eq D hx1
    have e2 := rh_grp_eq D hx2
    exact hne (e1.symm.trans e2)
  have hcard : ∀ g ∈ (Finset.univ.filter (fun j => D.kind j = .primary ∧ sc (eD x) N ≤ H.Amax D t j)).image
      D.grp, g.card ≤ m₀ := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨k, hk, hkO, -⟩ := hmem a ha
    have hc : (D.grp k).card ≤ m₀ := hR.ref.size k hkO
    rw [rh_grp_eq D hk] at hc
    exact hc
  have hS : ∀ j ∈ Finset.univ.filter (fun j => D.kind j = .primary ∧ sc (eD x) N ≤ H.Amax D t j),
      ∃ g ∈ (Finset.univ.filter (fun j => D.kind j = .primary ∧ sc (eD x) N ≤ H.Amax D t j)).image D.grp,
        j ∈ g := fun j hj =>
    ⟨D.grp j, Finset.mem_image_of_mem _ hj, grp_self D j⟩
  have hw : ∀ g ∈ (Finset.univ.filter (fun j => D.kind j = .primary ∧ sc (eD x) N ≤ H.Amax D t j)).image
      D.grp, ∃ j ∈ g, sc (eD x) N ≤ w j := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨k, hk, -, hkA⟩ := hmem a ha
    refine ⟨k, hk, ?_⟩
    have hkk : D.kind k = .primary := (rh_grp D hD H hk).1.trans (Finset.mem_filter.1 ha).2.1
    show sc (eD x) N ≤ (if D.kind k = .primary then H.A D (stop k) k else 0)
    rw [if_pos hkk]
    exact hkA
  have key := rch_count _ m₀ hdisj hcard _ hS w hw0 (sc (eD x) N) hpos.le hw
  have hsumw : ∑ j, w j = ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary), H.A D (stop j) j := by
    rw [Finset.sum_filter]
  rw [hsumw] at key
  calc _ ≤ (m₀ : ℝ) * ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary), H.A D (stop j) j := key
    _ ≤ (m₀ : ℝ) * (C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

end ChaosF.Proofs
