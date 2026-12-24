module

public import ChaosF.Section3.Proofs.RegBasicRef
public import ChaosF.Section3.Proofs.EncTest3
public import ChaosF.Section3.Proofs.HistoryCont

/-! # Part F, Section 3: geometry of the encounter test (prefix `ec_`)

Free labels stay near their reference marks (`ec_free`), labels of different groups are far apart at the launch (`ec_sep`), and the
consequences for the encounter entries (`ec_zero`, `ec_one`, `ec_disj`, `ec_level`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- The reference position of a label is a Taylor expansion at time zero up to the quadratic error `|Cf| u²`. -/
lemma ec_bar_pos (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) {Cf cf : ℝ}
    (hC : ChaosData T pad Cf cf f) (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    ‖(D.bar u j).1 - (D.bar 0 j).1 - u • (D.bar 0 j).2‖ ≤ |Cf| * u * u := by
  have hu0 : 0 ≤ u := hu.1
  have hutf : u ≤ D.tf := hu.2
  set v : Pos := (D.bar 0 j).2 with hv
  let g : ℝ → Pos := fun s => (D.bar s j).1 - s • v
  have hderiv : ∀ x ∈ Icc 0 u, HasDerivWithinAt g ((D.bar x j).2 - v) (Icc 0 u) x := by
    intro x hx
    have h1 : HasDerivAt (fun s => (D.bar s j).1) (D.bar x j).2 x :=
      rg_bar_hasDeriv D hD hpad j (Icc_subset_Icc_right hutf hx)
    have h2 : HasDerivAt (fun s : ℝ => s • v) v x := by
      simpa using (hasDerivAt_id' x).smul_const v
    exact (h1.sub h2).hasDerivWithinAt
  have hbound : ∀ x ∈ Icc 0 u, ‖(D.bar x j).2 - v‖ ≤ |Cf| * u := by
    intro x hx
    have h := rg_bar_vel_change D hD hpad hC j (u := x) ⟨hx.1, hx.2.trans hutf⟩
    have hx0 : 0 ≤ x := hx.1
    have hxu : x ≤ u := hx.2
    have hCf : Cf * x ≤ |Cf| * u := by
      calc Cf * x ≤ |Cf| * x := mul_le_mul_of_nonneg_right (le_abs_self Cf) hx0
        _ ≤ |Cf| * u := mul_le_mul_of_nonneg_left hxu (abs_nonneg Cf)
    exact h.trans hCf
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc 0 u)
    (x := 0) (y := u) ⟨le_refl 0, hu0⟩ ⟨hu0, le_refl u⟩
  have e : g u - g 0 = (D.bar u j).1 - (D.bar 0 j).1 - u • v := by
    simp only [g, zero_smul, sub_zero]
    abel
  rw [← e]
  calc ‖g u - g 0‖ ≤ |Cf| * u * ‖u - 0‖ := hmv
    _ = |Cf| * u * u := by rw [sub_zero, Real.norm_of_nonneg hu0]

/-- The velocity and position guards are small compared with the window `sc eWr`: the bound used by `ec_free`. -/
lemma ec_free_N0 (Cf : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100 := by
  have hds : eds < eWr := by
    simp only [eds, eWr, eta]; norm_num
  have heH : eH < eWr := by
    simp only [eH, eWr, eta]; norm_num
  obtain ⟨N1, h1⟩ := rg_pow_small eds eWr 16 (1 / 200) hds (by norm_num) (by norm_num)
  obtain ⟨N2, h2⟩ := rg_pow_small eH eWr (8 * |Cf|) (1 / 200) heH (by positivity) (by norm_num)
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have a := h1 N ((le_max_left _ _).trans hN)
  have b := h2 N ((le_max_right _ _).trans hN)
  linarith

/-- Free labels: a label before its entry stays within `Wr/100` of its reference mark in the mark coordinates. -/
lemma ec_free (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hpad : D.tf < pad) {Cf cf C c : ℝ} {m : ℕ}
    (hC : ChaosData T pad Cf cf f) (hRB : H.RegularBounds D f C c m) (hN : 2 ≤ N)
    (hN0 : 16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100) (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    (hj : u ≤ H.entry D j) :
    ‖Sparse.mark (sc eH N) 0 u (D.γ u j) - Sparse.mark (sc eH N) 0 0 (D.γ 0 j)‖ ≤ sc eWr N / 100 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hHs : 0 < sc eH N := Real.rpow_pos_of_pos hNpos _
  have hWr : 0 < sc eWr N := Real.rpow_pos_of_pos hNpos _
  have hN1 : 1 ≤ N := by omega
  have hu0 : 0 ≤ u := hu.1
  have hutf : u ≤ D.tf := hu.2
  have htf2 : D.tf ≤ 2 * sc eH N := hD.range.2
  have hu2 : u ≤ 2 * sc eH N := hutf.trans htf2
  have h0 := rg_bar_zero D hD hpad j
  have hkey : Sparse.mark (sc eH N) 0 u (D.γ u j) - Sparse.mark (sc eH N) 0 0 (D.γ 0 j) =
      ((sc eH N)⁻¹ • ((D.γ u j).1 - (D.γ 0 j).1 - u • (D.γ u j).2), (D.γ u j).2 - (D.γ 0 j).2) := by
    refine Prod.ext ?_ ?_
    · simp only [Sparse.mark, sub_zero, zero_smul, Prod.fst_sub]
      module
    · simp [Sparse.mark]
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = S3.guard N (D.kind j) := ⟨_, rfl⟩
  have hGle : G ≤ 4 * sc eds N := by rw [hG]; exact rg_guard_le_eds N hN1 _
  have hvel : ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ G := by rw [hG]; exact hRB.velocity u hu j hj
  have hpos : ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 2 * sc eH N * G := by
    rw [hG]; exact hRB.position u hu j hj
  have hGnn : 0 ≤ G := (norm_nonneg _).trans hvel
  have hbarpos := ec_bar_pos D hD hpad hC j hu
  rw [h0] at hbarpos
  have hbarvel := rg_bar_vel_change D hD hpad hC j hu
  rw [h0] at hbarvel
  have hCf0 : 0 ≤ |Cf| := abs_nonneg Cf
  have hbarvel' : ‖(D.bar u j).2 - (D.γ 0 j).2‖ ≤ |Cf| * u :=
    hbarvel.trans (mul_le_mul_of_nonneg_right (le_abs_self Cf) hu0)
  -- the bound on the position part `w = (X - x) - u V`
  have hw : ‖(D.γ u j).1 - (D.γ 0 j).1 - u • (D.γ u j).2‖ ≤ 4 * sc eH N * G + 8 * |Cf| * sc eH N ^ 2 := by
    have hsplit : (D.γ u j).1 - (D.γ 0 j).1 - u • (D.γ u j).2 =
        ((D.γ u j).1 - (D.bar u j).1) + ((D.bar u j).1 - (D.γ 0 j).1 - u • (D.γ 0 j).2) +
          u • ((D.γ 0 j).2 - (D.bar u j).2) + u • ((D.bar u j).2 - (D.γ u j).2) := by
      simp only [smul_sub]
      abel
    have t1 : ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 2 * sc eH N * G := hpos
    have t2 : ‖(D.bar u j).1 - (D.γ 0 j).1 - u • (D.γ 0 j).2‖ ≤ |Cf| * u * u := hbarpos
    have t3 : ‖u • ((D.γ 0 j).2 - (D.bar u j).2)‖ ≤ |Cf| * u * u := by
      rw [norm_smul, Real.norm_of_nonneg hu0, norm_sub_rev]
      calc u * ‖(D.bar u j).2 - (D.γ 0 j).2‖ ≤ u * (|Cf| * u) :=
            mul_le_mul_of_nonneg_left hbarvel' hu0
        _ = |Cf| * u * u := by ring
    have t4 : ‖u • ((D.bar u j).2 - (D.γ u j).2)‖ ≤ u * G := by
      rw [norm_smul, Real.norm_of_nonneg hu0, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hvel) hu0
    have hH0 : 0 ≤ sc eH N := hHs.le
    have huu : u * u ≤ 4 * sc eH N ^ 2 := by nlinarith
    have hA : |Cf| * u * u ≤ |Cf| * (4 * sc eH N ^ 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left huu hCf0
    have hB : u * G ≤ 2 * sc eH N * G := mul_le_mul_of_nonneg_right hu2 hGnn
    have hsum : ‖(D.γ u j).1 - (D.γ 0 j).1 - u • (D.γ u j).2‖ ≤
        ‖(D.γ u j).1 - (D.bar u j).1‖ + ‖(D.bar u j).1 - (D.γ 0 j).1 - u • (D.γ 0 j).2‖ +
          ‖u • ((D.γ 0 j).2 - (D.bar u j).2)‖ + ‖u • ((D.bar u j).2 - (D.γ u j).2)‖ := by
      rw [hsplit]
      have e1 := norm_add_le ((D.γ u j).1 - (D.bar u j).1 + ((D.bar u j).1 - (D.γ 0 j).1 - u • (D.γ 0 j).2))
        (u • ((D.γ 0 j).2 - (D.bar u j).2))
      have e2 := norm_add_le ((D.γ u j).1 - (D.bar u j).1) ((D.bar u j).1 - (D.γ 0 j).1 - u • (D.γ 0 j).2)
      have e3 := norm_add_le ((D.γ u j).1 - (D.bar u j).1 + ((D.bar u j).1 - (D.γ 0 j).1 - u • (D.γ 0 j).2) +
        u • ((D.γ 0 j).2 - (D.bar u j).2)) (u • ((D.bar u j).2 - (D.γ u j).2))
      linarith
    nlinarith
  have hsd : 0 ≤ sc eds N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hCH : 0 ≤ |Cf| * sc eH N := mul_nonneg hCf0 hHs.le
  rw [hkey, Prod.norm_def]
  dsimp only
  apply max_le
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hHs.le)]
    have hwHs : (sc eH N)⁻¹ * ‖(D.γ u j).1 - (D.γ 0 j).1 - u • (D.γ u j).2‖ ≤ 4 * G + 8 * |Cf| * sc eH N := by
      rw [inv_mul_le_iff₀ hHs]
      nlinarith
    nlinarith
  · have h1 : ‖(D.γ u j).2 - (D.γ 0 j).2‖ ≤ G + 2 * |Cf| * sc eH N := by
      have e := norm_sub_le ((D.γ u j).2 - (D.bar u j).2) ((D.bar u j).2 - (D.γ 0 j).2)
      have e' : (D.γ u j).2 - (D.γ 0 j).2 = ((D.γ u j).2 - (D.bar u j).2) + ((D.bar u j).2 - (D.γ 0 j).2) := by
        abel
      rw [e']
      have h2 : |Cf| * u ≤ 2 * |Cf| * sc eH N := by nlinarith
      linarith [norm_add_le ((D.γ u j).2 - (D.bar u j).2) ((D.bar u j).2 - (D.γ 0 j).2)]
    linarith

/-- The mark difference `mark Hs 0 u z - mark Hs 0 0 z0` in coordinates. -/
lemma ec_mark_sub (Hs u : ℝ) (z z0 : Phase) :
    Sparse.mark Hs 0 u z - Sparse.mark Hs 0 0 z0 = (Hs⁻¹ • (z.1 - u • z.2 - z0.1), z.2 - z0.2) := by
  refine Prod.ext ?_ ?_
  · simp only [Sparse.mark, sub_zero, zero_smul, Prod.fst_sub]
    module
  · simp [Sparse.mark]

lemma ec_mark0_sub (Hs : ℝ) (z z' : Phase) :
    Sparse.mark Hs 0 0 z - Sparse.mark Hs 0 0 z' = (Hs⁻¹ • (z.1 - z'.1), z.2 - z'.2) := by
  rw [ec_mark_sub]
  simp

/-- A group is closed under the relation of group membership: members of the set `before n` bring their groups. -/
lemma ec_closed {D : Block N} {H : Entries N} (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) (n : ℕ) {x y : Fin N}
    (hx : x ∈ H.before D n) (hy : y ∈ D.grp x) : y ∈ H.before D n := by
  unfold Entries.before at hx ⊢
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
  rcases hx with hx | ⟨k, hk, hxk⟩
  · exact Or.inl (hO x hx hy)
  · exact Or.inr ⟨k, hk, mem_grp_trans D hxk hy⟩

/-- The group of a label entered by the entry `α` is not before the entry `α`. -/
lemma ec_grp_not_before {D : Block N} {H : Entries N} (hH : H.IsHistory D)
    (hO : GroupClosed D.φ D.t₀ (D.γ 0) D.O) {α : ℕ} (hα : α < H.len) {x : Fin N} (hx : x ∈ D.grp (H.rep α)) :
    x ∉ H.before D α := by
  intro h
  exact hH.new α hα (ec_closed hO α h (mem_grp_symm D hx))

lemma ec_grp_before_mem {D : Block N} {H : Entries N} (n : ℕ) {α : ℕ} (hαn : α < n) (hαl : α < H.len) {x : Fin N}
    (hx : x ∈ D.grp (H.rep α)) : x ∈ H.before D n := by
  unfold Entries.before
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨α, Finset.mem_range.2 (lt_min hαn hαl), hx⟩)

/-- The entry of a label of the group of an entry `k` is at most the time of `k`. -/
lemma ec_entry_le {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) {k : ℕ} (hk : k < H.len)
    {x : Fin N} (hx : x ∈ D.grp (H.rep k)) : H.entry D x ≤ H.time k := by
  unfold Entries.entry
  split_ifs with hO
  · exact (hH.range k hk).1
  · refine csInf_le ⟨0, ?_⟩ (Set.mem_union_right _ ⟨k, hk, hx, rfl⟩)
    intro t ht
    rcases ht with ht | ht
    · rw [Set.mem_singleton_iff] at ht
      rw [ht]
      linarith [hD.range.1]
    · obtain ⟨i, hi, -, rfl⟩ := ht
      exact (hH.range i hi).1

/-- The entry of a label `x` of the group of the entry `α` is not before the time of the entry `α`. -/
lemma ec_entry_ge {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) {α : ℕ} (hα : α < H.len)
    {x : Fin N} (hx : x ∈ D.grp (H.rep α)) : H.time α ≤ H.entry D x := by
  have hO := hD.omitted
  have hnot : x ∉ D.O := fun h => ec_grp_not_before hH hO hα hx (Finset.mem_union_left _ h)
  unfold Entries.entry
  rw [if_neg hnot]
  refine le_csInf ⟨D.tf + 1, Or.inl rfl⟩ ?_
  intro t ht
  rcases ht with ht | ⟨i, hi, hxi, rfl⟩
  · rw [Set.mem_singleton_iff] at ht
    rw [ht]
    linarith [(hH.range α hα).2, hD.range.1]
  · by_cases hiα : i < α
    · exact absurd (ec_grp_before_mem α hiα hi hxi) (ec_grp_not_before hH hO hα hx)
    · push_neg at hiα
      exact hH.mono α i hiα hi

/-- Entries before `α` are made by the time of `α`. -/
lemma ec_entry_before_le {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) {α : ℕ}
    (hα : α < H.len) {i : Fin N} (hi : i ∈ H.before D α) : H.entry D i ≤ H.time α := by
  unfold Entries.before at hi
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hi
  rcases hi with hi | ⟨k, hk, hik⟩
  · unfold Entries.entry
    rw [if_pos hi]
    exact (hH.range α hα).1
  · have hkα : k < α := lt_of_lt_of_le hk (min_le_left _ _)
    have hkl : k < H.len := lt_of_lt_of_le hk (min_le_right _ _)
    exact (ec_entry_le hH hD hkl hik).trans (hH.mono k α hkα.le hα)

/-- Labels of different groups are separated at the launch: `‖c_i - c_j‖ ≥ 100 Wr`. -/
lemma ec_sep (D : Block N) (hN : 2 ≤ N) (i j : Fin N) (hj : j ∉ D.grp i) :
    100 * sc eWr N ≤ ‖Sparse.mark (sc eH N) 0 0 (D.γ 0 i) - Sparse.mark (sc eH N) 0 0 (D.γ 0 j)‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hHs : 0 < sc eH N := Real.rpow_pos_of_pos hNpos _
  have hWr : 0 < sc eWr N := Real.rpow_pos_of_pos hNpos _
  have hij : i ≠ j := by
    rintro rfl
    exact hj (grp_self D i)
  have hnl : ¬ Linked D.φ N D.t₀ (D.γ 0 i) (D.γ 0 j) := by
    intro hl
    apply hj
    have hadj : (linkGraph D.φ D.t₀ (D.γ 0)).Adj i j := by
      unfold linkGraph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hij, Or.inl hl⟩
    have hreach := hadj.reachable
    unfold Block.grp group
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hreach
  have hA : ¬ (‖(D.γ 0 i).1 - (D.γ 0 j).1‖ ≤ 200 * sc (eH + eWr) N ∧
      ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 100 * sc eWr N) := fun h => hnl (Or.inl h)
  have hsc : sc (eH + eWr) N = sc eH N * sc eWr N := Real.rpow_add hNpos eH eWr
  rw [hsc] at hA
  rw [ec_mark0_sub, Prod.norm_def]
  dsimp only
  by_cases hX : ‖(D.γ 0 i).1 - (D.γ 0 j).1‖ ≤ 200 * (sc eH N * sc eWr N)
  · have hV : 100 * sc eWr N ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
      by_contra hc
      exact hA ⟨hX, le_of_lt (not_le.1 hc)⟩
    exact le_max_of_le_right hV
  · push_neg at hX
    have key : (sc eH N)⁻¹ * (200 * (sc eH N * sc eWr N)) = 200 * sc eWr N := by
      field_simp
    have h1 : 200 * sc eWr N < (sc eH N)⁻¹ * ‖(D.γ 0 i).1 - (D.γ 0 j).1‖ := by
      rw [← key]
      exact mul_lt_mul_of_pos_left hX (inv_pos.2 hHs)
    apply le_max_of_le_left
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hHs.le)]
    linarith

/-- Two entries of the set of encounters at the same point of phase space are equal: at most one of them is within `10 Wr`. -/
lemma ec_zero {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {Cf cf C c : ℝ} {m : ℕ} (hC : ChaosData T pad Cf cf f) (hRB : H.RegularBounds D f C c m) (hN : 2 ≤ N)
    (hN0 : 16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100) {α : ℕ} (hα : α < H.len) {jα : Fin N}
    (hjα : jα ∈ D.grp (H.rep α)) {i : Fin N} (hi : i ∈ H.before D α) :
    10 * sc eWr N < ‖Sparse.mark (sc eH N) 0 (H.entry D i) (D.γ (H.entry D i) i) - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)‖ := by
  have hO := hD.omitted
  have hiN : i ∉ D.grp jα := fun h => ec_grp_not_before hH hO hα hjα (ec_closed hO α hi (mem_grp_symm D h))
  have hjN : jα ∉ D.grp i := fun h => hiN (mem_grp_symm D h)
  have hsep := ec_sep D hN i jα hjN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hWr : 0 < sc eWr N := Real.rpow_pos_of_pos hNpos _
  have hle : H.entry D i ≤ H.time α := ec_entry_before_le hH hD hα hi
  have hge0 : 0 ≤ H.entry D i := entry_nonneg D hD.range.1 H (fun k hk => (hH.range k hk)) i
  have hmem : H.entry D i ∈ Icc 0 D.tf := ⟨hge0, hle.trans (hH.range α hα).2⟩
  have hfree := ec_free D H hD hpad hC hRB hN hN0 i hmem le_rfl
  have tri : ‖Sparse.mark (sc eH N) 0 0 (D.γ 0 i) - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)‖ ≤
      ‖Sparse.mark (sc eH N) 0 0 (D.γ 0 i) - Sparse.mark (sc eH N) 0 (H.entry D i) (D.γ (H.entry D i) i)‖ +
        ‖Sparse.mark (sc eH N) 0 (H.entry D i) (D.γ (H.entry D i) i) - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)‖ := by
    calc _ = ‖(Sparse.mark (sc eH N) 0 0 (D.γ 0 i) - Sparse.mark (sc eH N) 0 (H.entry D i) (D.γ (H.entry D i) i)) +
          (Sparse.mark (sc eH N) 0 (H.entry D i) (D.γ (H.entry D i) i) - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα))‖ := by
            rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  rw [norm_sub_rev (Sparse.mark (sc eH N) 0 0 (D.γ 0 i))
    (Sparse.mark (sc eH N) 0 (H.entry D i) (D.γ (H.entry D i) i))] at tri
  linarith

/-- The exponent of the encounter radius is below `eH + eWr`: `10 sc ehe ≤ Hs Wr / 100` for large `N`. -/
lemma ec_ehe_N0 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → 10 * sc ehe N ≤ sc eH N * sc eWr N / 100 := by
  have hlt : ehe < eH + eWr := by
    simp only [ehe, eh0, aStar, eP, eH, eWr, eta]
    norm_num
  obtain ⟨N₀, h⟩ := rg_pow_small ehe (eH + eWr) 10 (1 / 100) hlt (by norm_num) (by norm_num)
  refine ⟨N₀, fun N hN hN1 => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hsc : sc (eH + eWr) N = sc eH N * sc eWr N := Real.rpow_add hNpos eH eWr
  have := h N hN
  rw [hsc] at this
  linarith

/-- Two distinct encounter entries have groups at distance at least `100 Wr` at the launch. -/
lemma ec_disj {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    {α α' : ℕ} (hlt : α < α') (hα' : α' < H.len) {jα jα' : Fin N}
    (hjα : jα ∈ D.grp (H.rep α)) (hjα' : jα' ∈ D.grp (H.rep α')) :
    100 * sc eWr N ≤ ‖Sparse.mark (sc eH N) 0 0 (D.γ 0 jα) - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα')‖ := by
  have hα_len : α < H.len := lt_trans hlt hα'
  have hO := hD.omitted
  have hjb : jα ∈ H.before D α' := ec_grp_before_mem α' hlt hα_len hjα
  have hnb : jα' ∉ H.before D α' := fun h => (hH.new α' hα') (ec_closed hO α' h (mem_grp_symm D hjα'))
  have hng : jα' ∉ D.grp jα := fun h => hnb (ec_closed hO α' hjb h)
  exact ec_sep D hN jα jα' hng

/-- The encounter entries have distinct triggering groups, so a point within `10 Wr` of two of them does not exist. -/
lemma ec_disj_ne {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    {α α' : ℕ} (hne : α ≠ α') (hα : α < H.len) (hα' : α' < H.len) {jα jα' : Fin N}
    (hjα : jα ∈ D.grp (H.rep α)) (hjα' : jα' ∈ D.grp (H.rep α')) :
    100 * sc eWr N ≤ ‖Sparse.mark (sc eH N) 0 0 (D.γ 0 jα) - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα')‖ := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ec_disj hH hD hN h hα' hjα hjα'
  · rw [norm_sub_rev]
    exact ec_disj hH hD hN h hα hjα' hjα

/-- Two encounter entries whose centres are both within `10 Wr` of a point coincide. -/
lemma ec_eq_of_close {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    {α α' : ℕ} (hα : α < H.len) (hα' : α' < H.len) {jα jα' : Fin N}
    (hjα : jα ∈ D.grp (H.rep α)) (hjα' : jα' ∈ D.grp (H.rep α')) {z : Phase}
    (h1 : ‖z - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)‖ ≤ 10 * sc eWr N)
    (h2 : ‖z - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα')‖ ≤ 10 * sc eWr N) : α = α' := by
  by_contra hne
  have hd := ec_disj_ne hH hD hN hne hα hα' hjα hjα'
  have tri : ‖Sparse.mark (sc eH N) 0 0 (D.γ 0 jα) - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα')‖ ≤
      ‖Sparse.mark (sc eH N) 0 0 (D.γ 0 jα) - z‖ + ‖z - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα')‖ := by
    calc _ = ‖(Sparse.mark (sc eH N) 0 0 (D.γ 0 jα) - z) + (z - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα'))‖ := by
            rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  rw [norm_sub_rev (Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)) z] at tri
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hWr : 0 < sc eWr N := Real.rpow_pos_of_pos hNpos _
  linarith

/-- The triggering label is close to the encounter centre at its own entry time, up to `5 Wr`. -/
lemma ec_one {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {Cf cf C c : ℝ} {m : ℕ} (hC : ChaosData T pad Cf cf f) (hRB : H.RegularBounds D f C c m) (hN : 2 ≤ N)
    (hN0 : 16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100)
    (hN1 : 10 * sc ehe N ≤ sc eH N * sc eWr N / 100) {α : ℕ} (hα : α < H.len) {jα : Fin N}
    (hjα : jα ∈ D.grp (H.rep α)) (hEnc : Entries.EncRule D (H.before D α) (H.time α) jα) :
    ∃ i ∈ H.before D α, ‖Sparse.mark (sc eH N) 0 (H.time α) (D.γ (H.time α) i) - Sparse.mark (sc eH N) 0 0 (D.γ 0 jα)‖
      ≤ 5 * sc eWr N := by
  obtain ⟨i, hi, hr, hw⟩ := hEnc
  refine ⟨i, hi, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hHs : 0 < sc eH N := Real.rpow_pos_of_pos hNpos _
  have hWr : 0 < sc eWr N := Real.rpow_pos_of_pos hNpos _
  have ht : H.time α ∈ Icc 0 D.tf := hH.range α hα
  have htent : H.time α ≤ H.entry D jα := ec_entry_ge hH hD hα hjα
  have hfree := ec_free D H hD hpad hC hRB hN hN0 jα ht htent
  rw [ec_mark_sub] at hfree
  have hfree2 := hfree
  rw [Prod.norm_def] at hfree2
  dsimp only at hfree2
  have hfirst : ‖(sc eH N)⁻¹ • ((D.γ (H.time α) jα).1 - H.time α • (D.γ (H.time α) jα).2 - (D.γ 0 jα).1)‖ ≤
      sc eWr N / 100 := le_of_max_le_left hfree2
  have hsecond : ‖(D.γ (H.time α) jα).2 - (D.γ 0 jα).2‖ ≤ sc eWr N / 100 := le_of_max_le_right hfree2
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hHs.le)] at hfirst
  have hB : ‖(D.γ (H.time α) jα).1 - H.time α • (D.γ (H.time α) jα).2 - (D.γ 0 jα).1‖ ≤ sc eH N * (sc eWr N / 100) :=
    (inv_mul_le_iff₀ hHs).1 hfirst
  have htf2 : D.tf ≤ 2 * sc eH N := hD.range.2
  have ht0 : 0 ≤ H.time α := ht.1
  have hT2 : H.time α ≤ 2 * sc eH N := ht.2.trans htf2
  rw [ec_mark_sub, Prod.norm_def]
  dsimp only
  apply max_le
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hHs.le)]
    have hdec : (D.γ (H.time α) i).1 - H.time α • (D.γ (H.time α) i).2 - (D.γ 0 jα).1 =
        ((D.γ (H.time α) i).1 - (D.γ (H.time α) jα).1) +
          ((D.γ (H.time α) jα).1 - H.time α • (D.γ (H.time α) jα).2 - (D.γ 0 jα).1) +
          H.time α • ((D.γ (H.time α) jα).2 - (D.γ (H.time α) i).2) := by
      simp only [smul_sub]
      abel
    have hA : ‖(D.γ (H.time α) i).1 - (D.γ (H.time α) jα).1‖ ≤ 10 * sc ehe N := hr
    have hCc : ‖H.time α • ((D.γ (H.time α) jα).2 - (D.γ (H.time α) i).2)‖ ≤ 2 * sc eH N * sc eWr N := by
      rw [norm_smul, Real.norm_of_nonneg ht0, norm_sub_rev]
      have hw' : ‖(D.γ (H.time α) i).2 - (D.γ (H.time α) jα).2‖ ≤ sc eWr N := hw
      have := mul_le_mul hT2 hw' (norm_nonneg _) (by positivity)
      linarith
    have hsum : ‖(D.γ (H.time α) i).1 - H.time α • (D.γ (H.time α) i).2 - (D.γ 0 jα).1‖ ≤
        ‖(D.γ (H.time α) i).1 - (D.γ (H.time α) jα).1‖ +
          ‖(D.γ (H.time α) jα).1 - H.time α • (D.γ (H.time α) jα).2 - (D.γ 0 jα).1‖ +
            ‖H.time α • ((D.γ (H.time α) jα).2 - (D.γ (H.time α) i).2)‖ := by
      rw [hdec]
      linarith [norm_add_le (((D.γ (H.time α) i).1 - (D.γ (H.time α) jα).1) +
          ((D.γ (H.time α) jα).1 - H.time α • (D.γ (H.time α) jα).2 - (D.γ 0 jα).1))
          (H.time α • ((D.γ (H.time α) jα).2 - (D.γ (H.time α) i).2)),
        norm_add_le ((D.γ (H.time α) i).1 - (D.γ (H.time α) jα).1)
          ((D.γ (H.time α) jα).1 - H.time α • (D.γ (H.time α) jα).2 - (D.γ 0 jα).1)]
    have hbig : ‖(D.γ (H.time α) i).1 - H.time α • (D.γ (H.time α) i).2 - (D.γ 0 jα).1‖ ≤
        sc eH N * (5 * sc eWr N) := by
      nlinarith
    exact (inv_mul_le_iff₀ hHs).2 hbig
  · have hwi : ‖(D.γ (H.time α) i).2 - (D.γ 0 jα).2‖ ≤ 5 * sc eWr N := by
      have e : (D.γ (H.time α) i).2 - (D.γ 0 jα).2 =
          ((D.γ (H.time α) i).2 - (D.γ (H.time α) jα).2) + ((D.γ (H.time α) jα).2 - (D.γ 0 jα).2) := by abel
      rw [e]
      have hw' : ‖(D.γ (H.time α) i).2 - (D.γ (H.time α) jα).2‖ ≤ sc eWr N := hw
      linarith [norm_add_le ((D.γ (H.time α) i).2 - (D.γ (H.time α) jα).2)
        ((D.γ (H.time α) jα).2 - (D.γ 0 jα).2)]
    exact hwi

end ChaosF.Proofs
