module

public import ChaosF.Section3.Proofs.RbDyad
public import ChaosF.Section3.Proofs.RbLow2
public import ChaosF.Section3.Proofs.RbCross

/-! # Part F, Section 3: helper lemmas for the trichotomy `rch_tri` (prefix `rta_`)

Deterministic pieces: the values of `𝒜` at time `0` and at the crossing times, the split of the
impulse integrand by the speed, the exponent bound for the position error, the slow impulses
up to an arbitrary stop (from `mixed_impulse`), and the counting of groups by a weight.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

/-- At time `0` the value `A_i(0)` vanishes (the integral runs over an empty interval). -/
lemma rta_A_zero (D : Block N) (H : Entries N) (hO0 : 0 ≤ D.tf)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (i : Fin N) : H.A D 0 i = 0 := by
  unfold Entries.A
  rw [min_eq_left (entry_nonneg D hO0 H hrange i)]
  simp

/-- `𝒜_j(0) ≤ x` for `x ≥ 0`. -/
lemma rta_Amax_zero_le (D : Block N) (H : Entries N) (hO0 : 0 ≤ D.tf)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (j : Fin N) {x : ℝ} (hx : 0 ≤ x) :
    H.Amax D 0 j ≤ x := by
  rw [rch_Amax_eq]
  apply Finset.sup'_le
  intro i _
  rw [rta_A_zero D H hO0 hrange i]
  exact hx

/-- Below the first crossing time of the level `x`, and at the crossing time, `𝒜_j ≤ x`. -/
lemma rta_amax_le {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (t x : ℝ) (ht : 0 ≤ t) (htf : t ≤ D.tf)
    (hx0 : 0 ≤ x) (j : Fin N) {v : ℝ} (hv : v ∈ Icc 0 (min t (rch_cr D H t x j))) :
    H.Amax D v j ≤ x := by
  obtain ⟨hv0, hv1⟩ := hv
  have hug0 : 0 ≤ rch_cr D H t x j := rch_cr_nonneg D H t x ht j
  by_cases hvu : v < rch_cr D H t x j
  · exact (rch_cr_below D H t x j ⟨hv0, hv1.trans (min_le_left _ _)⟩ hvu).le
  · push_neg at hvu
    have hvug : v = rch_cr D H t x j :=
      le_antisymm (hv1.trans (min_le_right _ _)) hvu
    rcases eq_or_lt_of_le hug0 with h0 | hpos
    · rw [hvug, ← h0]
      exact rta_Amax_zero_le D H (le_trans ht htf) hrange j hx0
    · have hut : rch_cr D H t x j ≤ t := by
        have := hv1.trans (min_le_left _ _)
        rwa [hvug] at this
      rw [hvug]
      exact rch_Amax_cr_le D hD hN H hrange t x ht htf j ⟨hug0, hut⟩ hpos

/-- The speed split of the impulse integrand at a level `U`. -/
lemma rta_split (D : Block N) (H : Entries N) (j : Fin N) (u : ℝ) (U : ℝ) :
    ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j), D.F u i j =
      ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ U), D.F u i j +
      ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧ U < ‖(D.γ u i).2 - (D.bar u j).2‖), D.F u i j := by
  have h := Finset.sum_filter_add_sum_filter_not ((H.cur D u).filter (fun i => D.r u i j ≤ D.bj j))
    (fun i => ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ U) (fun i => D.F u i j)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  simp only [not_le] at h
  exact h.symm

/-- The exponent bound of the position error: `5 Hs (d₀ + D_g) ≤ N^{-c₁} B_g` for `g ≥ c`. -/
lemma rta_exp (N : ℕ) (hN : 2 ≤ N) (g : ℝ) (hg : cStar ≤ g)
    (hbig : 15 ≤ (N : ℝ) ^ (rch_delta / 2)) :
    5 * sc eH N * (sc ed0 N + sc (eD g) N) ≤ (N : ℝ) ^ (-(rch_delta / 2)) * sc (eB g) N := by
  have hc0 : 0 ≤ cStar := by unfold cStar; norm_num
  have heP : 0 ≤ eP := by unfold eP eta; norm_num
  have hg0 : 0 ≤ g := le_trans hc0 hg
  have hed : ed0 ≤ eD g := by unfold eD; nlinarith [mul_nonneg hg0 heP]
  have hsd : sc ed0 N ≤ sc (eD g) N := rch_sc_mono N (by omega) hed
  have hH0 : 0 ≤ sc eH N := (rch_sc_pos N hN eH).le
  have hB0 : 0 ≤ sc (eB g) N := (rch_sc_pos N hN _).le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h10 : 5 * sc eH N * (sc ed0 N + sc (eD g) N) ≤ 10 * sc (eH + eD g) N := by
    have h2 : sc ed0 N + sc (eD g) N ≤ 2 * sc (eD g) N := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hH0
    have h4 := rch_sc_mul N hN eH (eD g)
    nlinarith
  have hexp : eH + eD g ≤ eB g - rch_delta := by
    unfold eD eB; linarith [rch_n2]
  have hsB : sc (eH + eD g) N ≤ sc (eB g - rch_delta) N := rch_sc_mono N (by omega) hexp
  have hsplit : sc (eB g - rch_delta) N = sc (eB g) N * (N : ℝ) ^ (-(rch_delta / 2)) * (N : ℝ) ^ (-(rch_delta / 2)) := by
    have e1 := rch_sc_mul N hN (eB g) (-rch_delta)
    have e2 := rch_sc_mul N hN (-(rch_delta / 2)) (-(rch_delta / 2))
    have e3 : eB g + -rch_delta = eB g - rch_delta := by ring
    have e4 : -(rch_delta / 2) + -(rch_delta / 2) = -rch_delta := by ring
    unfold sc at e1 e2 ⊢
    rw [e3] at e1
    rw [e4] at e2
    rw [← e1, ← e2]
    ring
  set s : ℝ := (N : ℝ) ^ (-(rch_delta / 2)) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hNpos.le _
  have hs1 : s * (N : ℝ) ^ (rch_delta / 2) = 1 := by
    rw [hs, ← Real.rpow_add hNpos]; norm_num
  have h10s : 10 * s ≤ 1 := by nlinarith
  have hBs : 0 ≤ sc (eB g) N * s := mul_nonneg hB0 hs0
  have key : 10 * sc (eH + eD g) N ≤ 10 * (sc (eB g) N * s * s) := by
    have := mul_le_mul_of_nonneg_left hsB (by norm_num : (0:ℝ) ≤ 10)
    rw [hsplit] at this
    linarith
  calc 5 * sc eH N * (sc ed0 N + sc (eD g) N) ≤ 10 * (sc (eB g) N * s * s) := h10.trans key
    _ = (sc (eB g) N * s) * (10 * s) := by ring
    _ ≤ (sc (eB g) N * s) * 1 := mul_le_mul_of_nonneg_left h10s hBs
    _ = s * sc (eB g) N := by ring

/-- The entries of the omitted labels vanish. -/
lemma rta_entry_O (D : Block N) (H : Entries N) {j : Fin N} (hj : j ∈ D.O) : H.entry D j = 0 := by
  unfold Entries.entry
  rw [if_pos hj]

/-- **Counting by a weight** on labels whose groups are of size `≤ m₀` (the labels are outside `O`). -/
lemma rta_count (D : Block N) (m₀ : ℕ) (P : Finset (Fin N)) (w : Fin N → ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (θ : ℝ) (hθ : 0 < θ) (hP : ∀ a ∈ P, θ ≤ w a) (hPO : ∀ a ∈ P, a ∉ D.O)
    (hsz : ∀ k, k ∉ D.O → (D.grp k).card ≤ m₀) :
    ((P.image D.grp).card : ℝ) * θ ≤ m₀ * ∑ j, w j := by
  set G := P.image D.grp with hG
  have hdisj : (G : Set (Finset (Fin N))).PairwiseDisjoint id := by
    intro g1 hg1 g2 hg2 hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg1)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg2)
    simp only [Function.onFun, id]
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    exact hne ((rh_grp_eq D hx1).symm.trans (rh_grp_eq D hx2))
  have hcard : ∀ g ∈ G, g.card ≤ m₀ := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
    exact hsz a (hPO a ha)
  have hS : ∀ j ∈ G.biUnion id, ∃ g ∈ G, j ∈ g := fun j hj => by
    obtain ⟨g, hg, hjg⟩ := Finset.mem_biUnion.1 hj
    exact ⟨g, hg, hjg⟩
  have hw : ∀ g ∈ G, ∃ j ∈ g, θ ≤ w j := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨a, grp_self D a, hP a ha⟩
  have key := rch_count G m₀ hdisj hcard (G.biUnion id) hS w hw0 θ hθ.le hw
  have hle : (G.card : ℝ) ≤ ((G.biUnion id).card : ℝ) := by
    have h1 : (G.card : ℝ) = ∑ g ∈ G, (1 : ℝ) := by simp
    have h2 : ∑ g ∈ G, (1 : ℝ) ≤ ∑ g ∈ G, ((g.card : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro g hg
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
      have : 0 < (D.grp a).card := Finset.card_pos.2 ⟨a, grp_self D a⟩
      exact_mod_cast this
    have h3 : ((G.biUnion id).card : ℝ) = ∑ g ∈ G, ((g.card : ℕ) : ℝ) := by
      rw [Finset.card_biUnion (fun x hx y hy hne => hdisj hx hy hne)]
      push_cast
      rfl
    rw [h1, h3]
    exact h2
  calc ((G.card : ℕ) : ℝ) * θ ≤ ((G.biUnion id).card : ℝ) * θ := mul_le_mul_of_nonneg_right hle hθ.le
    _ ≤ _ := key

/-- **The slow primary impulses up to an arbitrary stop** (restricted clause of `mixed_impulse`,
with the position error given by `rch_shift` from the bound `𝒜 ≤ D_g`). -/
theorem rta_slow_full (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∀ g : ℝ, IsLevel N g → cStar ≤ g → ∀ σ : Fin N → ℝ,
        (∀ j, 0 ≤ σ j ∧ σ j ≤ H.entry D j ∧ σ j ≤ t) →
        (∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (min t (σ j)), H.Amax D u j ≤ sc (eD g) N) →
        ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary),
            ∫ u in (0 : ℝ)..(σ j),
              ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧
                ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ Uc N false g), D.F u i j ≤
          C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N := by
  obtain ⟨Cm, hCm, mm, N0m, hm⟩ := hM K CR (rch_delta / 2) hK hCR (by unfold rch_delta; norm_num)
  obtain ⟨Npad, hNpad⟩ := mk_pad pad hpadpos
  obtain ⟨Nabs, hNabs⟩ := mkf_absorb 15 (rch_delta / 2) (by unfold rch_delta; norm_num)
  obtain ⟨Cr, cr', hCr, hcr', mr, N0r, hreg⟩ := hK m₀ m₁ CR (by linarith)
  refine ⟨Cm, hCm, mm, max N0m (max N0r (max Npad Nabs)),
    fun f N hN hN2 D hζD hR H hH n t hP g hg hcg σ hσ hamax => ?_⟩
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
  obtain ⟨-, -, hmixall⟩ := hm f N hA1 hN2 D hζD hR H hH n t hP
  have hpb : ∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (min t (σ j)),
      ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ (N : ℝ) ^ (-(rch_delta / 2)) * sc (eB g) N := by
    intro j hj u hu
    have hue : u ≤ H.entry D j := (hu.2.trans (min_le_right _ _)).trans (hσ j).2.1
    have hut : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.trans ((min_le_left _ _).trans htf)⟩
    have h1 := rch_shift D hD H hRB u hut j hue hj g (hamax j hj u hu)
    exact h1.trans (rta_exp N hN2 g hcg hbig)
  have hmix := (hmixall g σ hg hcg (fun j => ⟨(hσ j).1, (hσ j).2.1⟩) hpb).2
  have hsum : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary),
      ∫ u in (0 : ℝ)..(σ j),
        ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧
          ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ Uc N false g), D.F u i j =
      H.mixed D .primary σ (fun u i j => ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ Uc N false g) t := by
    unfold Entries.mixed
    apply Finset.sum_congr rfl
    intro j _
    rw [min_eq_right (hσ j).2.2]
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

/-- `𝒜_j(v)` dominates `A_i(v)` for the labels `i` of the group of `j`. -/
lemma rta_le_amax (D : Block N) (H : Entries N) {j i : Fin N} (hi : i ∈ D.grp j) (v : ℝ) :
    H.A D v i ≤ H.Amax D v j := by
  rw [rch_Amax_eq]
  exact Finset.le_sup' (fun i => H.A D v i) hi

/-- If `𝒜_j(v) ≥ x`, some label of the group of `j` has `A(v) ≥ x`. -/
lemma rta_exists_sup (D : Block N) (H : Entries N) (j : Fin N) (v x : ℝ) (h : x ≤ H.Amax D v j) :
    ∃ i ∈ D.grp j, x ≤ H.A D v i := by
  rw [rch_Amax_eq] at h
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' (⟨j, grp_self D j⟩ : (D.grp j).Nonempty)
    (fun i => H.A D v i)
  exact ⟨i, hi, by rw [he] at h; exact h⟩

/-- Monotonicity of an integral of a nonnegative function in its upper limit. -/
lemma rta_mono_upper (g : ℝ → ℝ) (hg : ∀ u, 0 ≤ g u) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : IntervalIntegrable g volume 0 b) :
    ∫ u in (0 : ℝ)..a, g u ≤ ∫ u in (0 : ℝ)..b, g u := by
  have hb0 : 0 ≤ b := ha.trans hab
  have hI : IntegrableOn g (Icc 0 b) volume := (intervalIntegrable_iff_integrableOn_Icc_of_le hb0).1 hint
  have h1 : IntervalIntegrable g volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).2 (hI.mono_set (Icc_subset_Icc le_rfl hab))
  have h2 : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (hI.mono_set (Icc_subset_Icc ha le_rfl))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have : 0 ≤ ∫ u in a..b, g u := intervalIntegral.integral_nonneg hab (fun u _ => hg u)
  linarith

/-- The restricted impulse integrand (slow part) is interval integrable. -/
lemma rta_int_lo {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) (hN : 2 ≤ N) (H : Entries N) (j : Fin N) (U : ℝ) {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ Icc 0 D.tf) (h₂ : t₂ ∈ Icc 0 D.tf) (h12 : t₁ ≤ t₂) :
    IntervalIntegrable (fun u => ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧
      ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ U), D.F u i j) volume t₁ t₂ := by
  have h := rch_int D hD hpad hN H (Iic U) measurableSet_Iic j h₁ h₂ h12
  simpa only [Set.mem_Iic] using h

/-- The restricted impulse integrand (fast part) is interval integrable. -/
lemma rta_int_hi {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) (hN : 2 ≤ N) (H : Entries N) (j : Fin N) (U : ℝ) {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ Icc 0 D.tf) (h₂ : t₂ ∈ Icc 0 D.tf) (h12 : t₁ ≤ t₂) :
    IntervalIntegrable (fun u => ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧
      U < ‖(D.γ u i).2 - (D.bar u j).2‖), D.F u i j) volume t₁ t₂ := by
  have h := rch_int D hD hpad hN H (Ioi U) measurableSet_Ioi j h₁ h₂ h12
  simpa only [Set.mem_Ioi] using h

/-- The slow part of an impulse integral is nonnegative. -/
lemma rta_nonneg_sum (D : Block N) (H : Entries N) (j : Fin N) (u : ℝ) (P : Fin N → Prop) [DecidablePred P] :
    0 ≤ ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧ P i), D.F u i j :=
  Finset.sum_nonneg fun i _ => rg_F_nonneg D u i j

/-- Splitting an interval integral of a sum of two integrable parts. -/
lemma rta_split_int (f sl fa : ℝ → ℝ) (a b : ℝ) (h : ∀ u, f u = sl u + fa u)
    (hs : IntervalIntegrable sl volume a b) (hf : IntervalIntegrable fa volume a b) :
    ∫ u in a..b, f u = (∫ u in a..b, sl u) + ∫ u in a..b, fa u := by
  rw [← intervalIntegral.integral_add hs hf]
  exact intervalIntegral.integral_congr (fun u _ => h u)


end ChaosF.Proofs
