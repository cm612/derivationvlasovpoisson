module

public import ChaosF.Section3.Proofs.PeCount
public import ChaosF.Section3.Proofs.PeSec
public import ChaosF.Section3.Proofs.PeFast
public import ChaosF.Section3.Proofs.PeSlowOne
public import ChaosF.Section3.Proofs.PeLists
public import ChaosF.Section3.Proofs.PeCases
public import ChaosF.Section3.Proofs.PeMono

/-! # Part F, Section 3: statements and bookkeeping for `push_entries` (prefix `pe_`), file A

* `PeDispStmt`: the statement of `displaced_recipients` (Mixed.lean, copied as a proposition; Mixed.lean is not imported).
* `pe_famSet`, `pe_bdAlt`: the family of `pe_fast` and the alternatives of `pe_bd` at one primary label, abbreviated.
* group facts (proved): `pe_grp_eq_of_mem`, `pe_grp_notO`, `pe_idx_ge`, `pe_entry_eq`, `pe_Amax_mono`, `pe_dev_wit`
  (the last with the hypothesis `RegularBounds`, obtained from `Ready.reg` for large `N`).
* card bounds (proved): `pe_card_grp_biUnion`, `pe_card_fam_labels`, `pe_card_labels`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

/-- The statement of `displaced_recipients` (Mixed.lean, body copied verbatim; `hζ` is not used in it). -/
def PeDispStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) : Prop :=
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks c₁ Λ₀ : ℝ, 0 < Ks ∧ 0 < c₁ ∧ 0 < Λ₀ ∧ ∃ 𝒦 : Finset ℝ, (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) ∧ ∃ 𝒵 : Finset ℝ, (∀ x ∈ 𝒵, 0 < x) ∧ ∀ Cs γ : ℝ, 0 < Cs → 0 < γ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f → SampleTests D m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 𝒵 →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        ((Finset.univ.filter fun j => D.kind j ≠ .secondary ∧ ∃ u ∈ Icc 0 t, u ≤ H.entry D j ∧ D.δ₀ j + H.Amax D u j ≤ H.Cimp D u j).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k

/-- The family of the groups of `pe_fast` (the same set as in its statement). -/
noncomputable def pe_famSet (D : Block N) (H : Entries N) (t C₁ : ℝ) : Finset (Finset (Fin N)) :=
  (Finset.univ.image fun j => D.grp j).filter fun S => ∃ lb la : ℕ,
    (lb : ℝ) ≤ C₁ * logScale N ∧ (la : ℝ) ≤ C₁ * logScale N ∧ pe_P D H t C₁ lb la S

/-- The alternatives (A) and (B) of `pe_bd` for one primary label `j` (the conclusion of `pe_bd` after `Bd`). -/
def pe_bdAlt (D : Block N) (H : Entries N) (t C₁ : ℝ) (j : Fin N) : Prop :=
  ((∃ j₂ ∈ D.grp j, rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - EStar) * eP) N ≤
        rch_cr D H t (sc (eD EStar) N) j ∧ rch_cr D H t (sc (eD EStar) N) j ≤ t ∧
      rch_cr D H t (sc (eD EStar) N) j ≤ H.entry D j₂ ∧
      ∃ l : ℕ, (l : ℝ) ≤ C₁ * logScale N ∧ (2 : ℝ) ^ l * (Uc N false EStar / 2) ≤ (N : ℝ) ^ 5 ∧
        sc (eD EStar) N / (C₁ * logScale N) ≤
          H.shellImpulse D ((2 : ℝ) ^ l * (Uc N false EStar / 2))
            (rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - EStar) * eP) N)
            (rch_cr D H t (sc (eD EStar) N) j) j₂)) ∧
  ((∃ j₁ ∈ D.grp j, ∃ l : ℕ, (l : ℝ) ≤ C₁ * logScale N ∧
      (2 : ℝ) ^ l * (Uc N true EStar / 2) ≤ (N : ℝ) ^ 5 ∧
      sc (eD cStar) N / (C₁ * logScale N) ≤
        H.shellImpulse D ((2 : ℝ) ^ l * (Uc N true EStar / 2)) 0
          (rch_cr D H t (sc (eD cStar) N) j) j₁) ∨
    (∃ j₁ ∈ D.grp j, ∃ u ∈ Ico 0 (rch_cr D H t (sc (eD cStar) N) j), u ≤ H.entry D j₁ ∧
      ∃ i ∈ H.cur D u, ‖(D.γ u i).2 - (D.bar u j₁).2‖ ≤ Uc N true EStar))

lemma pe_g0_primary (D : Block N) {j : Fin N} (hk : D.kind j = .primary) : D.g₀ j = EStar := by
  simp [Block.g₀, hk]

lemma pe_g0_medium (D : Block N) {j : Fin N} (hk : D.kind j = .medium) : D.g₀ j = aStar := by
  simp [Block.g₀, hk]

/-- Groups are equivalence classes: a member of `D.grp j` has the same group. (GroupsDefs; not yet proved here.) -/
lemma pe_grp_eq_of_mem (D : Block N) {j k : Fin N} (h : k ∈ D.grp j) :
    D.grp k = D.grp j := by
  ext x
  exact ⟨fun hx => mem_grp_trans D h hx, fun hx => mem_grp_trans D (mem_grp_symm D h) hx⟩

/-- A label of a group entered at `i` is not omitted (`GroupClosed` of `O`, `IsHistory.new`). -/
lemma pe_grp_notO {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f) (H : Entries N)
    (hH : H.IsHistory D) {i : ℕ} (hi : i < H.len) {j : Fin N} (hj : j ∈ D.grp (H.rep i)) : j ∉ D.O := by
  intro hjO
  have hrO : H.rep i ∈ D.O := hD.omitted j hjO (mem_grp_symm D hj)
  exact hH.new i hi (by unfold Entries.before; rw [Finset.mem_union]; exact Or.inl hrO)

/-- Two entries `i`, `i'` of the same group: `i ≤ i'` (otherwise `rep i` lies in `before i`, `IsHistory.new`). -/
lemma pe_idx_ge (D : Block N) (H : Entries N) (hH : H.IsHistory D) {i : ℕ} (hi : i < H.len) {j : Fin N}
    (hj : j ∈ D.grp (H.rep i)) {i' : ℕ} (hi' : i' < H.len) (hj' : j ∈ D.grp (H.rep i')) : i ≤ i' := by
  by_contra hlt
  have hlt' : i' < i := not_le.1 hlt
  have h1 : H.rep i ∈ D.grp (H.rep i') := mem_grp_trans D hj' (mem_grp_symm D hj)
  apply hH.new i hi
  unfold Entries.before
  rw [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨i', Finset.mem_range.2 (lt_min hlt' (lt_trans hlt' hi)), h1⟩

/-- A group enters at the time of its entry: `H.entry D j = H.time i` for a member `j` of the group entered at `i`. -/
lemma pe_entry_eq {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f) (H : Entries N)
    (hH : H.IsHistory D) {i : ℕ} (hi : i < H.len) {j : Fin N} (hj : j ∈ D.grp (H.rep i)) :
    H.entry D j = H.time i := by
  have hjO := pe_grp_notO D hD H hH hi hj
  have ht0 : H.time i ∈ Icc 0 D.tf := hH.range i hi
  apply le_antisymm
  · by_contra hcon
    have hlt : H.time i < H.entry D j := not_le.1 hcon
    exact lt_irrefl _ ((rg_entry_lt_iff D H j ht0.2 hjO).1 hlt i hi hj)
  · apply le_of_forall_lt
    intro c hc
    apply (rg_entry_lt_iff D H j (le_trans hc.le ht0.2) hjO).2
    intro i' hi' hj'
    exact lt_of_lt_of_le hc (hH.mono i i' (pe_idx_ge D H hH hi hj hi' hj') hi')

/-- The mixed impulse `A` is monotone in its time (its integrand is nonnegative; `Amax` is a finite supremum). -/
lemma pe_Amax_mono {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f) (H : Entries N)
    (hH : H.IsHistory D) (hN : 2 ≤ N) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ D.tf) (j : Fin N) :
    H.Amax D u j ≤ H.Amax D v j :=
  rh_Amax_mono D hD hN H hH hu huv hv j

/-- Velocity deviation of a non-secondary member of a group entered at `H.time i`, when a rule holds for it
(the continuity argument before the entry and `velocity'`; this is the `hdev` of `pe_class`). The bound
`RegularBounds` holds for `N ≥ N₀` of `Ready.reg` (hypothesis `hRB`, as in `pe_count_sec`). -/
theorem pe_dev_wit {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR : ℝ} {f : ℝ → Phase → ℝ} {C c : ℝ} {m : ℕ}
    (D : Block N) (hR : D.Ready T pad Cf cf m₀ m₁ K CR f) (H : Entries N) (hH : H.IsHistory D)
    {n : ℕ} {t : ℝ} (hP : H.Prefix D n t) {i : ℕ} (hi : i < H.len) (hin : i ≤ n) (hτ : H.time i ≤ t)
    (hB : H.ByPush D i) (hRB : H.RegularBounds D f C c m) (j : Fin N) (hj : j ∈ D.grp (H.rep i))
    (hk : D.kind j ≠ .secondary)
    (hr : Entries.VelRule D (H.time i) j ∨ H.ImpRule D (H.time i) j) :
    ‖(D.γ (H.time i) j).2 - (D.bar (H.time i) j).2‖ ≤ 5 / 2 * (D.δ₀ j + H.Amax D (H.time i) j) := by
  have hτ0 : 0 ≤ H.time i := (hH.range i hi).1
  have htf : H.time i ≤ D.tf := le_trans hτ hP.1.2.2.1
  have he : H.time i ≤ H.entry D j := le_of_eq (pe_entry_eq D hR.physical H hH hi hj).symm
  exact (hRB.velocity' (H.time i) ⟨hτ0, htf⟩ j he hk).2

/-- The union of the groups of a set `K` of non-omitted labels: at most `m₀` labels for each. -/
lemma pe_card_grp_biUnion (D : Block N) (m₀ : ℕ) (hsize : ∀ k, k ∉ D.O → (D.grp k).card ≤ m₀)
    (K : Finset (Fin N)) (hK : ∀ k ∈ K, k ∉ D.O) : (K.biUnion D.grp).card ≤ m₀ * K.card := by
  calc (K.biUnion D.grp).card ≤ ∑ k ∈ K, (D.grp k).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ K, m₀ := Finset.sum_le_sum fun k hk => hsize k (hK k hk)
    _ = m₀ * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- A family of groups `D.grp j`: the non-omitted labels of its members are at most `m₀` per group. -/
lemma pe_card_fam_labels (D : Block N) (m₀ : ℕ) (hsize : ∀ k, k ∉ D.O → (D.grp k).card ≤ m₀)
    (fam : Finset (Finset (Fin N))) (hfam : ∀ S ∈ fam, ∃ j, S = D.grp j) :
    ((fam.biUnion id).filter (fun k => k ∉ D.O)).card ≤ m₀ * fam.card := by
  have hper : ∀ S ∈ fam, (S.filter (fun k => k ∉ D.O)).card ≤ m₀ := by
    intro S hS
    obtain ⟨j, rfl⟩ := hfam S hS
    by_cases h : ∃ k ∈ D.grp j, k ∉ D.O
    · obtain ⟨k, hk, hkO⟩ := h
      calc ((D.grp j).filter (fun k => k ∉ D.O)).card ≤ (D.grp j).card := Finset.card_filter_le _ _
        _ = (D.grp k).card := by rw [pe_grp_eq_of_mem D hk]
        _ ≤ m₀ := hsize k hkO
    · have hempty : (D.grp j).filter (fun k => k ∉ D.O) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hk hkO
        exact h ⟨k, hk, hkO⟩
      rw [hempty]
      simp
  have hsub : (fam.biUnion id).filter (fun k => k ∉ D.O) ⊆
      fam.biUnion (fun S => S.filter (fun k => k ∉ D.O)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_biUnion] at hk
    obtain ⟨⟨S, hS, hkS⟩, hkO⟩ := hk
    rw [Finset.mem_biUnion]
    exact ⟨S, hS, Finset.mem_filter.2 ⟨hkS, hkO⟩⟩
  calc ((fam.biUnion id).filter (fun k => k ∉ D.O)).card
      ≤ (fam.biUnion (fun S => S.filter (fun k => k ∉ D.O))).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ fam, (S.filter (fun k => k ∉ D.O)).card := Finset.card_biUnion_le
    _ ≤ ∑ S ∈ fam, m₀ := Finset.sum_le_sum fun S hS => hper S hS
    _ = m₀ * fam.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- A family of label sets of size at most `m₀` each: its non-omitted labels are at most `m₀` times its size. -/
lemma pe_card_labels (D : Block N) (m₀ : ℕ) (fam : Finset (Finset (Fin N))) (hsz : ∀ S ∈ fam, S.card ≤ m₀) :
    ((fam.biUnion id).filter (fun k => k ∉ D.O)).card ≤ m₀ * fam.card := by
  calc ((fam.biUnion id).filter (fun k => k ∉ D.O)).card ≤ (fam.biUnion id).card := Finset.card_filter_le _ _
    _ ≤ ∑ S ∈ fam, (id S).card := Finset.card_biUnion_le
    _ ≤ ∑ S ∈ fam, m₀ := Finset.sum_le_sum fun S hS => hsz S hS
    _ = m₀ * fam.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end ChaosF.Proofs
