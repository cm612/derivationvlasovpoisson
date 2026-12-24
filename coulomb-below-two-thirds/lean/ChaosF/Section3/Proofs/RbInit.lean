module

public import ChaosF.Section3.Proofs.RbStmts
public import ChaosF.Section3.Proofs.RbNum
public import ChaosF.Section3.Proofs.RbCross
public import ChaosF.Section3.Proofs.RegWhole
public import ChaosF.Section3.Proofs.RegBasic
public import ChaosF.Section3.Proofs.MkFree

/-! # Part F, Section 3: the initial portions of `reach_bound` (prefix `rch_`)

The mixed impulses with stop at the entry (`rch_mixed_cls`): for the medium and the secondary labels
the total of `A_j(t)` is bounded by `M = C L^m k d₀ P^{2c}`.  The bridge `rch_A_eq` identifies `A_j(t)`
with the mixed impulse of `MixedStmt` (its sum over the current particles, without the exclusion of `j`):
for `u < entry j` the label `j` is not current.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology
open Entries VisitTest

section Basic

lemma rch_sc_mul (N : ℕ) (hN : 2 ≤ N) (a b : ℝ) : sc a N * sc b N = sc (a + b) N := by
  unfold sc
  rw [Real.rpow_add (by exact_mod_cast (by omega : 0 < N))]

lemma rch_sc_div (N : ℕ) (hN : 2 ≤ N) (a b : ℝ) : sc a N / sc b N = sc (a - b) N := by
  unfold sc
  rw [Real.rpow_sub (by exact_mod_cast (by omega : 0 < N))]

lemma rch_sc_prod4 (N : ℕ) (hN : 2 ≤ N) (a b c d : ℝ) :
    sc a N * sc b N * sc c N / sc d N = sc (a + b + c - d) N := by
  rw [rch_sc_mul N hN, rch_sc_mul N hN, rch_sc_div N hN]

lemma rch_sc_pos (N : ℕ) (hN : 2 ≤ N) (e : ℝ) : 0 < sc e N := by
  unfold sc
  exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _

lemma rch_sc_mono (N : ℕ) (hN : 1 ≤ N) {a b : ℝ} (h : a ≤ b) : sc a N ≤ sc b N := by
  unfold sc
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

/-- A label which is not in `O` is not current before its entry time. -/
lemma rch_notcur {N : ℕ} (D : Block N) (H : Entries N) (hO0 : 0 ≤ D.tf)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) {j : Fin N} {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u < H.entry D j) : j ∉ H.cur D u := by
  intro h
  by_cases hjO : j ∈ D.O
  · have h0 : H.entry D j = 0 := by unfold Entries.entry; simp [hjO]
    linarith
  · unfold Entries.cur at h
    rcases Finset.mem_union.1 h with hO | hb
    · exact hjO hO
    · obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.1 hb
      have hi' := Finset.mem_filter.1 hi
      have hilt : i < H.len := Finset.mem_range.1 hi'.1
      have hle : H.entry D j ≤ H.time i := by
        unfold Entries.entry
        rw [if_neg hjO]
        apply csInf_le
        · refine ⟨0, fun x hx => ?_⟩
          rcases hx with hx | ⟨k, hk, _, rfl⟩
          · rw [Set.mem_singleton_iff] at hx
            rw [hx]
            linarith [hO0]
          · exact (hrange k hk).1
        · exact Or.inr ⟨i, hilt, hj, rfl⟩
      linarith [hi'.2, hle, hu]

/-- `A_j(t)` is the integral over the current particles, which is the mixed impulse of `MixedStmt`. -/
lemma rch_A_eq {N : ℕ} (D : Block N) (H : Entries N) (hO0 : 0 ≤ D.tf)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j : Fin N) (t : ℝ) (ht : 0 ≤ t) :
    H.A D t j = ∫ u in (0 : ℝ)..(min t (H.entry D j)),
      ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j), D.F u i j := by
  unfold Entries.A
  have he : 0 ≤ H.entry D j := entry_nonneg D hO0 H hrange j
  apply intervalIntegral.integral_congr_ae
  have hnull : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ H.entry D j := by
    rw [ae_iff]
    simp
  filter_upwards [hnull] with u hu hIoc
  rw [uIoc_of_le (le_min ht he)] at hIoc
  have hu0 : 0 ≤ u := hIoc.1.le
  have hlt : u < H.entry D j := lt_of_le_of_ne (hIoc.2.trans (min_le_right _ _)) hu
  have hnc : j ∉ H.cur D u := rch_notcur D H hO0 hrange hu0 hlt
  exact Finset.sum_congr (Finset.filter_congr fun i hi => ⟨fun h => h.2,
    fun h => ⟨fun hij => hnc (by rw [hij] at hi; exact hi), h⟩⟩) (fun _ _ => rfl)

end Basic

/-- The medium and secondary parts of the mixed impulse with stop at the entry bound `A` in total. -/
theorem rch_mixed_cls (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        (∑ j ∈ Finset.univ.filter (fun j => D.kind j = .medium), H.A D t j ≤
            C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N) ∧
        (∑ j ∈ Finset.univ.filter (fun j => D.kind j = .secondary), H.A D t j ≤
            C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N) := by
  obtain ⟨C, hC, m, N₀, h⟩ := hM K CR 1 hK hCR one_pos
  refine ⟨C, hC, m, N₀, fun f N hN hN2 D hζD hR H hH n t hP => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hD := hR.physical
  have hO0 : 0 ≤ D.tf := hD.range.1
  have hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf := hH.range
  have ht : 0 ≤ t := hP.1.2.1
  obtain ⟨hmed, hsec, -⟩ := h f N hN hN2 D hζD hR H hH n t hP
  have hkpos : 0 ≤ D.k := le_trans (by unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
    hR.k_low
  have hLpos : 0 ≤ logScale N := rw_logScale_nonneg hN1
  have hβ := hD.beta
  -- the exponent comparison `N^{eH} (charge/ε) N^{aStar eP} / N^{eh0} ≤ N^{ed0 + 2 c eP}`
  have key : sc eH N * (charge N / D.ε) * sc (aStar * eP) N / sc eh0 N ≤ sc (ed0 + 2 * cStar * eP) N := by
    have hε : D.ε = coreRadius D.β N := rfl
    rw [hε, rw_charge_eps D.β hN1, rch_sc_prod4 N hN2]
    apply rch_sc_mono N hN1
    have h1 := rch_n1 D.β hβ
    have h9 := rch_n9d
    have e9 : (aStar - 2 * cStar) * eP = aStar * eP - 2 * cStar * eP := by ring
    unfold rch_delta at h1 h9
    linarith
  have hM' : ∀ α : ℝ, α = aStar → C * logScale N ^ m *
      (D.k * sc eH N * (charge N / D.ε) * sc (α * eP) N / sc eh0 N) ≤
        C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N := by
    intro α hα
    subst hα
    have hpos : 0 ≤ C * logScale N ^ m * D.k := mul_nonneg (mul_nonneg hC.le (pow_nonneg hLpos m)) hkpos
    have hX : D.k * sc eH N * (charge N / D.ε) * sc (aStar * eP) N / sc eh0 N =
        D.k * (sc eH N * (charge N / D.ε) * sc (aStar * eP) N / sc eh0 N) := by ring
    rw [hX, show C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N =
      C * logScale N ^ m * (D.k * sc (ed0 + 2 * cStar * eP) N) by ring]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (pow_nonneg hLpos m))
    exact mul_le_mul_of_nonneg_left key hkpos
  have hmedEq : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .medium), H.A D t j =
      H.mixed D .medium (H.entry D) (fun _ _ _ => True) t := by
    unfold Entries.mixed
    apply Finset.sum_congr rfl
    intro j _
    rw [rch_A_eq D H hO0 hrange j t ht]
    simp only [and_true]
  have hsecEq : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .secondary), H.A D t j =
      H.mixed D .secondary (H.entry D) (fun _ _ _ => True) t := by
    unfold Entries.mixed
    apply Finset.sum_congr rfl
    intro j _
    rw [rch_A_eq D H hO0 hrange j t ht]
    simp only [and_true]
  constructor
  · rw [hmedEq]
    exact le_trans hmed (hM' aStar rfl)
  · rw [hsecEq]
    exact le_trans hsec (hM' aStar rfl)

section Stop

variable {N : ℕ}

/-- At a positive crossing time the level is at most `x₀`. -/
lemma rch_Amax_cr_le {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (t x₀ : ℝ) (ht : 0 ≤ t) (htf : t ≤ D.tf) (j : Fin N)
    (hc : rch_cr D H t x₀ j ∈ Icc 0 t) (hpos : 0 < rch_cr D H t x₀ j) :
    H.Amax D (rch_cr D H t x₀ j) j ≤ x₀ := by
  have hcont : ContinuousOn (fun v => H.Amax D v j) (Icc 0 t) :=
    (rch_Amax_contOn D hD hN H hrange j).mono (Icc_subset_Icc le_rfl htf)
  have hK : IsClosed (Icc 0 t ∩ (fun v => H.Amax D v j) ⁻¹' Iic x₀) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : Ico 0 (rch_cr D H t x₀ j) ⊆ Icc 0 t ∩ (fun v => H.Amax D v j) ⁻¹' Iic x₀ := by
    intro v hv
    have hvt : v ∈ Icc 0 t := ⟨hv.1, hv.2.le.trans hc.2⟩
    exact ⟨hvt, (rch_cr_below D H t x₀ j hvt hv.2).le⟩
  have hcl := hK.closure_subset_iff.2 hsub
  rw [closure_Ico (ne_of_lt hpos)] at hcl
  exact (hcl ⟨hpos.le, le_rfl⟩).2

lemma rch_cr_nonneg {N : ℕ} (D : Block N) (H : Entries N) (t x₀ : ℝ) (ht : 0 ≤ t) (j : Fin N) :
    0 ≤ rch_cr D H t x₀ j := by
  unfold rch_cr
  split_ifs with h
  · exact Real.sInf_nonneg fun x hx => hx.1.1
  · linarith

/-- The position error of a primary label on `[0, s]`, before its stop, at the level `c`: the shift bound
up to the crossing time, and the mean value bound with the velocity bound afterwards. -/
lemma rch_pos_bound {T pad : ℝ} {f : ℝ → Phase → ℝ} {C c : ℝ} {m : ℕ} (D : Block N) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D)
    (hRB : H.RegularBounds D f C c m) (t : ℝ) (ht : 0 ≤ t) (htf : t ≤ D.tf) (j : Fin N)
    (hj : D.kind j = .primary) (s : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) (hse : s ≤ H.entry D j) (g : ℝ)
    (hcg : cStar ≤ g)
    (hcl : ∀ u ∈ Icc 0 s, u ≤ rch_cr D H t (sc (eD cStar) N) j ∨
      (u ≤ rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - g) * eP) N ∧ H.Amax D u j ≤ sc (eD g) N))
    (hbig : 15 ≤ (N : ℝ) ^ (rch_delta / 2)) :
    ∀ u ∈ Icc 0 s, ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ (N : ℝ) ^ (-(rch_delta / 2)) * sc (eB cStar) N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hns : D.kind j ≠ .secondary := by rw [hj]; decide
  have hd : D.δ₀ j = sc ed0 N := by simp [Block.δ₀, hj]
  have hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf := hH.range
  have hs_tf : s ≤ D.tf := hst.trans htf
  have heP : 0 ≤ eP := by unfold eP eta; norm_num
  have hDc : 0 ≤ sc (eD cStar) N := (rch_sc_pos N hN _).le
  set cr := rch_cr D H t (sc (eD cStar) N) j with hcr
  have hcr0 : 0 ≤ cr := rch_cr_nonneg D H t _ ht j
  -- the level at the crossing, and below it
  have hAm : ∀ v ∈ Icc 0 s, v ≤ cr → 0 < v → H.Amax D v j ≤ sc (eD cStar) N := by
    intro v hv hvc hv0
    rcases eq_or_lt_of_le hvc with heq | hlt
    · have hcrmem : cr ∈ Icc 0 t := by rw [← heq]; exact ⟨hv.1, hv.2.trans hst⟩
      rw [heq]
      exact rch_Amax_cr_le D hD hN H hrange t _ ht htf j hcrmem (lt_of_lt_of_eq hv0 heq)
    · exact (rch_cr_below D H t _ j ⟨hv.1, hv.2.trans hst⟩ hlt).le
  -- the velocity bound with `Amax ≤ D_g`
  have hvel : ∀ x ∈ Icc 0 s, H.Amax D x j ≤ sc (eD g) N →
      ‖(D.γ x j).2 - (D.bar x j).2‖ ≤ 5 / 2 * (sc ed0 N + sc (eD g) N) := by
    intro x hx hA
    have hv := (hRB.velocity' x ⟨hx.1, hx.2.trans hs_tf⟩ j (hx.2.trans hse) hns).2
    rw [hd] at hv
    have h5 : (0 : ℝ) ≤ 5 / 2 := by norm_num
    linarith [mul_le_mul_of_nonneg_left (add_le_add_left hA (sc ed0 N)) h5]
  -- the position error at the crossing time
  have hpcr : cr ≤ s → ‖(D.γ cr j).1 - (D.bar cr j).1‖ ≤ 5 * sc eH N * (sc ed0 N + sc (eD cStar) N) := by
    intro hcs
    rcases eq_or_lt_of_le hcr0 with h0 | hpos
    · rw [← h0, rg_bar_zero D hD hpad j]
      simp only [sub_self, norm_zero]
      have : 0 ≤ 5 * sc eH N * (sc ed0 N + sc (eD cStar) N) := by unfold sc; positivity
      exact this
    · exact rch_shift D hD H hRB cr ⟨hcr0, hcs.trans hs_tf⟩ j (hcs.trans hse) hj cStar
        (hAm cr ⟨hcr0, hcs⟩ le_rfl hpos)
  -- the exponent bound: the total is at most `15 X` with `X = sc (eH + eD c)`, and `15 X ≤ N^{-δ/2} B_c`
  have hc0 : 0 ≤ cStar := by unfold cStar; norm_num
  have hg0 : 0 ≤ g := le_trans hc0 hcg
  have hX0 : 0 ≤ sc (eH + eD cStar) N := (rch_sc_pos N hN _).le
  have hB1 : 5 * sc eH N * (sc ed0 N + sc (eD cStar) N) ≤ 10 * sc (eH + eD cStar) N := by
    have h1 : sc ed0 N ≤ sc (eD cStar) N :=
      rch_sc_mono N (by omega) (by unfold eD; linarith [mul_nonneg hc0 heP])
    have h2 : sc eH N * (sc ed0 N + sc (eD cStar) N) ≤ sc eH N * (2 * sc (eD cStar) N) :=
      mul_le_mul_of_nonneg_left (by linarith) (rch_sc_pos N hN _).le
    calc 5 * sc eH N * (sc ed0 N + sc (eD cStar) N)
        = 5 * (sc eH N * (sc ed0 N + sc (eD cStar) N)) := by ring
      _ ≤ 5 * (sc eH N * (2 * sc (eD cStar) N)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 10 * (sc eH N * sc (eD cStar) N) := by ring
      _ = 10 * sc (eH + eD cStar) N := by rw [rch_sc_mul N hN]
  have hDg : sc (eD cStar) N ≤ sc (eD g) N :=
    rch_sc_mono N (by omega) (by unfold eD; linarith [mul_le_mul_of_nonneg_right hcg heP])
  have hCD : 5 / 2 * (sc ed0 N + sc (eD g) N) * sc (eH + (cStar - g) * eP) N ≤
      5 * sc (eH + eD cStar) N := by
    have hg1 : sc ed0 N ≤ sc (eD g) N :=
      rch_sc_mono N (by omega) (by unfold eD; linarith [mul_nonneg hg0 heP])
    have hprod : sc (eD g) N * sc (eH + (cStar - g) * eP) N = sc (eH + eD cStar) N := by
      rw [mul_comm, rch_sc_mul N hN, rch_dprime_eq g]
    have hD'0 : 0 ≤ sc (eH + (cStar - g) * eP) N := (rch_sc_pos N hN _).le
    calc 5 / 2 * (sc ed0 N + sc (eD g) N) * sc (eH + (cStar - g) * eP) N
        ≤ 5 / 2 * (2 * sc (eD g) N) * sc (eH + (cStar - g) * eP) N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hD'0
      _ = 5 * (sc (eD g) N * sc (eH + (cStar - g) * eP) N) := by ring
      _ = 5 * sc (eH + eD cStar) N := by rw [hprod]
  have hbig' : sc (eH + eD cStar) N * (N : ℝ) ^ (rch_delta / 2) =
      sc (eH + eD cStar + rch_delta / 2) N := by
    unfold sc
    rw [Real.rpow_add hNpos (eH + eD cStar) (rch_delta / 2)]
  have hmono' : sc (eH + eD cStar + rch_delta / 2) N ≤ sc (eB cStar - rch_delta / 2) N :=
    rch_sc_mono N (by omega) (by unfold eD eB; linarith [rch_n2])
  have hR' : (N : ℝ) ^ (-(rch_delta / 2)) * sc (eB cStar) N = sc (eB cStar - rch_delta / 2) N := by
    unfold sc
    rw [sub_eq_add_neg, Real.rpow_add hNpos, mul_comm]
  have h15 : 15 * sc (eH + eD cStar) N ≤ sc (eH + eD cStar) N * (N : ℝ) ^ (rch_delta / 2) :=
    by linarith [mul_le_mul_of_nonneg_left hbig hX0]
  have hfin : 5 * sc eH N * (sc ed0 N + sc (eD cStar) N) +
      5 / 2 * (sc ed0 N + sc (eD g) N) * sc (eH + (cStar - g) * eP) N ≤
      (N : ℝ) ^ (-(rch_delta / 2)) * sc (eB cStar) N := by
    linarith [hB1, hCD, h15, hbig', hmono', hR']
  intro u hu
  have hus : u ≤ s := hu.2
  rcases le_total u cr with huc | huc
  · -- below the crossing time: shift bound
    rcases eq_or_lt_of_le hu.1 with h0 | hpos0
    · rw [← h0, rg_bar_zero D hD hpad j, sub_self, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (rch_sc_pos N hN _).le
    · have hsh := rch_shift D hD H hRB u ⟨hu.1, hus.trans hs_tf⟩ j (hus.trans hse) hj cStar
        (hAm u hu huc hpos0)
      linarith [hsh, hfin, (by unfold sc; positivity : (0:ℝ) ≤ 5 / 2 * (sc ed0 N + sc (eD g) N) *
        sc (eH + (cStar - g) * eP) N)]
  · -- after the crossing time: mean value bound on `[cr, u]`
    have hcs : cr ≤ s := huc.trans hus
    have hsub : Icc cr u ⊆ Icc 0 D.tf := Icc_subset_Icc hcr0 (hus.trans hs_tf)
    have hderiv : ∀ x ∈ Icc cr u, HasDerivWithinAt (fun y => (D.γ y j).1 - (D.bar y j).1)
        ((D.γ x j).2 - (D.bar x j).2) (Icc cr u) x := by
      intro x hx
      have hx' : x ∈ Icc 0 D.tf := hsub hx
      have h1 : HasDerivWithinAt (fun y => (D.γ y j).1) ((D.γ x j).2) (Icc cr u) x :=
        (hD.system.position j (Finset.mem_univ _) x hx').mono hsub
      have h2 : HasDerivWithinAt (fun y => (D.bar y j).1) ((D.bar x j).2) (Icc cr u) x :=
        (rg_bar_hasDeriv D hD hpad j hx').hasDerivWithinAt
      exact h1.sub h2
    have hbd : ∀ x ∈ Ico cr u, ‖(D.γ x j).2 - (D.bar x j).2‖ ≤
        5 / 2 * (sc ed0 N + sc (eD g) N) := by
      intro x hx
      have hxs : x ∈ Icc 0 s := ⟨hcr0.trans hx.1, hx.2.le.trans hus⟩
      rcases eq_or_lt_of_le hx.1 with hxc | hxc
      · rw [← hxc]
        rcases eq_or_lt_of_le hcr0 with h0 | hpos
        · rw [← h0, rg_bar_zero D hD hpad j, sub_self, norm_zero]
          exact mul_nonneg (by norm_num) (by unfold sc; positivity)
        · exact hvel cr ⟨hcr0, hcs⟩ ((hAm cr ⟨hcr0, hcs⟩ le_rfl hpos).trans hDg)
      · rcases hcl x hxs with hle | ⟨_, hA⟩
        · exact absurd hle (not_le.2 hxc)
        · exact hvel x hxs hA
    have hmvt : ‖((D.γ u j).1 - (D.bar u j).1) - ((D.γ cr j).1 - (D.bar cr j).1)‖ ≤
        5 / 2 * (sc ed0 N + sc (eD g) N) * (u - cr) :=
      norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbd u ⟨huc, le_rfl⟩
    have hdiff : u - cr ≤ sc (eH + (cStar - g) * eP) N := by
      rcases hcl u hu with h | ⟨h, _⟩
      · linarith [(rch_sc_pos N hN (eH + (cStar - g) * eP)).le]
      · linarith
    have hC0 : 0 ≤ 5 / 2 * (sc ed0 N + sc (eD g) N) := by
      have := (rch_sc_pos N hN ed0).le
      have := (rch_sc_pos N hN (eD g)).le
      linarith
    have hCD' : 5 / 2 * (sc ed0 N + sc (eD g) N) * (u - cr) ≤
        5 / 2 * (sc ed0 N + sc (eD g) N) * sc (eH + (cStar - g) * eP) N :=
      mul_le_mul_of_nonneg_left hdiff hC0
    have hpu : ‖(D.γ u j).1 - (D.bar u j).1‖ ≤
        ‖(D.γ cr j).1 - (D.bar cr j).1‖ + ‖((D.γ u j).1 - (D.bar u j).1) - ((D.γ cr j).1 - (D.bar cr j).1)‖ := by
      simpa using norm_add_le ((D.γ cr j).1 - (D.bar cr j).1)
        (((D.γ u j).1 - (D.bar u j).1) - ((D.γ cr j).1 - (D.bar cr j).1))
    linarith [hpu, hmvt, hCD', hpcr hcs, hfin]

end Stop

/-- The mixed impulse at the level `2c` is bounded by the constant `M` of the statements. -/
lemma rch_key_al (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (hβ : BetaRange β) :
    sc eH N * (charge N / coreRadius β N) * sc (2 * cStar * eP) N / sc eh0 N ≤
      sc (ed0 + 2 * cStar * eP) N := by
  have hN1 : 1 ≤ N := by omega
  rw [rw_charge_eps β hN1, rch_sc_prod4 N hN]
  apply rch_sc_mono N hN1
  have h1 := rch_n1 β hβ
  unfold rch_delta at h1
  linarith

/-- **The primary initial portions** (`mixed` with the stop of the plan, at the level `c`). -/
theorem rch_mixed_stop (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∀ g : ℝ, IsLevel N g → cStar ≤ g → ∀ stop : Fin N → ℝ,
        (∀ j, 0 ≤ stop j ∧ stop j ≤ H.entry D j ∧ stop j ≤ t) →
        (∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (stop j),
          u ≤ rch_cr D H t (sc (eD cStar) N) j ∨
            (u ≤ rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - g) * eP) N ∧
              H.Amax D u j ≤ sc (eD g) N)) →
        ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary), H.A D (stop j) j ≤
          C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N := by
  obtain ⟨Cm, hCm, mm, N0m, hm⟩ := hM K CR (rch_delta / 2) hK hCR (by unfold rch_delta; norm_num)
  obtain ⟨Npad, hNpad⟩ := mk_pad pad hpadpos
  obtain ⟨Nabs, hNabs⟩ := mkf_absorb 15 (rch_delta / 2) (by unfold rch_delta; norm_num)
  obtain ⟨Cr, cr', hCr, hcr', mr, N0r, hreg⟩ := hK m₀ m₁ CR (by linarith)
  refine ⟨Cm, hCm, mm, max N0m (max N0r (max Npad Nabs)),
    fun f N hN hN2 D hζD hR H hH n t hP g hg hcg stop hstop hcl => ?_⟩
  have hA1 : N0m ≤ N := by omega
  have hA2 : N0r ≤ N := by omega
  have hA3 : Npad ≤ N := by omega
  have hA4 : Nabs ≤ N := by omega
  have hD := hR.physical
  have hpad : D.tf < pad := lt_of_le_of_lt hD.range.2 (hNpad N hA3 hN2)
  have hRB := hreg f hR.data N hA2 hN2 D hD hR.m₀_eq hR.k_low hR.k_up hR.ref hR.force H hH
  have ht : 0 ≤ t := hP.1.2.1
  have htf : t ≤ D.tf := hP.1.2.2.1
  have hbig := hNabs N hA4
  have hkpos : 0 ≤ D.k :=
    le_trans (by unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg _) _) hR.k_low
  have hL : 0 ≤ logScale N := rw_logScale_nonneg (by omega)
  have hgl : IsLevel N cStar :=
    ⟨⟨by unfold cStar; norm_num, by unfold cStar EStar; norm_num⟩, Or.inl (by simp)⟩
  obtain ⟨-, -, hmixall⟩ := hm f N hA1 hN2 D hζD hR H hH n t hP
  have hpb : ∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (min t (stop j)),
      ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ (N : ℝ) ^ (-(rch_delta / 2)) * sc (eB cStar) N := by
    intro j hj u hu
    rw [min_eq_right (hstop j).2.2] at hu
    exact rch_pos_bound D hD hpad hN2 H hH hRB t ht htf j hj (stop j) (hstop j).1 (hstop j).2.2
      (hstop j).2.1 g hcg (hcl j hj) hbig u hu
  have hmix := (hmixall cStar stop hgl le_rfl (fun j => ⟨(hstop j).1, (hstop j).2.1⟩) hpb).1 rfl
  have hAeq : ∀ j, H.A D (stop j) j = ∫ u in (0 : ℝ)..(stop j),
      ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j), D.F u i j := by
    intro j
    rw [rch_A_eq D H hD.range.1 hH.range j (stop j) (hstop j).1, min_eq_left (hstop j).2.1]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary), H.A D (stop j) j =
      H.mixed D .primary stop (fun _ _ _ => True) t := by
    unfold Entries.mixed
    apply Finset.sum_congr rfl
    intro j _
    rw [hAeq j, min_eq_right (hstop j).2.2]
    simp only [and_true]
  have hkey := rch_key_al N hN2 D.β hD.beta
  have hX : D.k * sc eH N * (charge N / D.ε) * sc (2 * cStar * eP) N / sc eh0 N ≤
      D.k * sc (ed0 + 2 * cStar * eP) N := by
    have e : D.k * sc eH N * (charge N / D.ε) * sc (2 * cStar * eP) N / sc eh0 N =
        D.k * (sc eH N * (charge N / D.ε) * sc (2 * cStar * eP) N / sc eh0 N) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hkey hkpos
  rw [hsum]
  refine le_trans hmix ?_
  calc _ ≤ Cm * logScale N ^ mm * (D.k * sc (ed0 + 2 * cStar * eP) N) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg hCm.le (pow_nonneg hL mm))
    _ = Cm * logScale N ^ mm * D.k * sc (ed0 + 2 * cStar * eP) N := by ring

end ChaosF.Proofs
