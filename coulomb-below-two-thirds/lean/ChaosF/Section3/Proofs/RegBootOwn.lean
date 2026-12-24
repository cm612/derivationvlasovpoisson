module

public import ChaosF.Section3.Proofs.RegWhole

/-! # Part F, Section 3: the own-group impulse and the dyadic level (FILE 7, prefix `rb_`, part 1)

`rb_level`: for a nonsecondary label `j` (before its entry), the level `g` with `D_g ≤ 𝓜 ≤ 2 D_g`, where
`𝓜 = max(δ₀ j, 𝒜_j(u))`, `D_g = d₀ P^g`.  `rb_own`: the impulse of the other labels of the group of `j`,
within the force cut `sc eb N`, on `[0,u]` is `≤ N^(-c) (δ₀ j + 𝒜_j(u))`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

lemma rb_eP_pos : 0 < eP := by unfold eP; rw [rw_eta]; norm_num

lemma rb_eP_nonneg : 0 ≤ eP := rb_eP_pos.le

/-- Dyadic levels: for `d ≤ M ≤ d · N^(X P)` there is a level `g ∈ [0,X]` with `N^(gP) = 2^l` and `d 2^l ≤ M < 2 d 2^l`. -/
lemma rb_dyadic (N : ℕ) (hN : 2 ≤ N) (d M X : ℝ) (hd : 0 < d) (hM : d ≤ M) (hX : 0 ≤ X)
    (hMX : M ≤ d * sc (X * eP) N) :
    ∃ g : ℝ, ∃ l : ℕ, 0 ≤ g ∧ g ≤ X ∧ sc (g * eP) N = 2 ^ l ∧ d * 2 ^ l ≤ M ∧ M < 2 * (d * 2 ^ l) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hq : 1 ≤ M / d := (one_le_div hd).2 hM
  obtain ⟨l, hl1, hl2⟩ := exists_nat_pow_near hq (by norm_num : (1 : ℝ) < 2)
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (l : ℝ) * Real.log 2 / (eP * Real.log N) := ⟨_, rfl⟩
  have hg_sc : sc (g * eP) N = 2 ^ l := by
    unfold sc
    rw [Real.rpow_def_of_pos hNpos]
    have e : Real.log N * (g * eP) = (l : ℝ) * Real.log 2 := by
      rw [hg]; have h1 := rb_eP_pos.ne'; have h2 := hlogN.ne'; field_simp
    rw [e, ← Real.exp_log (show (0 : ℝ) < 2 ^ l by positivity), Real.log_pow]
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg l) (Real.log_nonneg (by norm_num))) (mul_nonneg rb_eP_nonneg hlogN.le)
  have hgX : g ≤ X := by
    have h1 : sc (g * eP) N ≤ sc (X * eP) N := by
      rw [hg_sc]
      refine hl1.trans ?_
      rw [div_le_iff₀ hd]
      linarith [mul_comm d (sc (X * eP) N)]
    unfold sc at h1
    have h2 := (Real.rpow_le_rpow_left_iff hN1).1 h1
    exact le_of_mul_le_mul_right h2 rb_eP_pos
  have hdl : d * 2 ^ l ≤ M := by
    have := (le_div_iff₀ hd).1 hl1
    linarith [mul_comm d ((2 : ℝ) ^ l)]
  have hMl : M < 2 * (d * 2 ^ l) := by
    have h := (div_lt_iff₀ hd).1 hl2
    have e : (2 : ℝ) ^ (l + 1) * d = 2 * (d * 2 ^ l) := by ring
    linarith
  exact ⟨g, l, hg0, hgX, hg_sc, hdl, hMl⟩

/-- **Item 1 (`rb_level`)**: the dyadic level of the maximum `max(δ₀ j, 𝒜_j(u))`, with the medium range `[ℓ_*, a_*]`. -/
lemma rb_level {f : ℝ → Phase → ℝ} {D : Block N} (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hH : H.IsHistory D) {u : ℝ} (hu : u ∈ Icc 0 D.tf) {j : Fin N} (hj : u ≤ H.entry D j) (hk : D.kind j ≠ Cls.secondary) :
    ∃ g : ℝ, IsLevel N g ∧ sc (eD g) N ≤ max (D.δ₀ j) (H.Amax D u j) ∧ max (D.δ₀ j) (H.Amax D u j) ≤ 2 * sc (eD g) N ∧
      (D.kind j = Cls.primary ∨ (D.kind j = Cls.medium ∧ lStar ≤ g ∧ g ≤ aStar)) := by
  have hN1 : 1 ≤ N := by omega
  have hdpos : 0 < sc ed0 N := rs_sc_pos _ N hN1
  have hcl : D.kind j = Cls.primary ∨ D.kind j = Cls.medium := by
    rcases (show ∀ c : Cls, c = Cls.primary ∨ c = Cls.medium ∨ c = Cls.secondary from fun c => by cases c <;> simp)
      (D.kind j) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hk
  have hepos : 0 ≤ lStar * eP := mul_nonneg (by unfold lStar; norm_num) rb_eP_nonneg
  have hepos2 : 0 ≤ aStar * eP := mul_nonneg (by unfold aStar; norm_num) rb_eP_nonneg
  have hepos3 : 0 ≤ EStar * eP := mul_nonneg (by unfold EStar; norm_num) rb_eP_nonneg
  have hd0 : sc ed0 N ≤ D.δ₀ j := by
    unfold Block.δ₀
    split_ifs with hp
    · exact le_rfl
    · apply rg_sc_le _ N hN1
      unfold eD; linarith
  have hLA : lStar ≤ aStar := by unfold lStar aStar; norm_num
  have hδX : D.δ₀ j ≤ sc (eD (D.g₀ j)) N := by
    rcases hcl with hp | hp
    · have hg : D.g₀ j = EStar := by unfold Block.g₀; rw [if_pos hp]
      rw [hg]
      unfold Block.δ₀; rw [if_pos hp]
      exact rg_sc_le (by unfold eD; linarith) N hN1
    · have hg : D.g₀ j = aStar := by
        unfold Block.g₀; rw [if_neg (by rw [hp]; intro h; cases h)]
      rw [hg]
      unfold Block.δ₀; rw [if_neg (by rw [hp]; intro h; cases h)]
      apply rg_sc_le _ N hN1
      have h := mul_le_mul_of_nonneg_right hLA rb_eP_nonneg
      unfold eD; linarith
  have hcap := rh_cap D hD hN H hH hu hj hk
  have hM : max (D.δ₀ j) (H.Amax D u j) ≤ sc (eD (D.g₀ j)) N := max_le hδX hcap.1
  have hX0 : 0 ≤ D.g₀ j := by
    unfold Block.g₀ EStar aStar
    split_ifs <;> norm_num
  have hMlow : sc ed0 N ≤ max (D.δ₀ j) (H.Amax D u j) := hd0.trans (le_max_left _ _)
  have hMX : max (D.δ₀ j) (H.Amax D u j) ≤ sc ed0 N * sc (D.g₀ j * eP) N := by
    have e : sc (eD (D.g₀ j)) N = sc ed0 N * sc (D.g₀ j * eP) N := (rw_sc_split ed0 (D.g₀ j * eP) hN1).symm
    linarith
  obtain ⟨g0, l, hg0, hgX0, hgsc, hdl, hMl⟩ :=
    rb_dyadic N hN (sc ed0 N) _ (D.g₀ j) hdpos hMlow hX0 hMX
  have hsc_eD : ∀ g : ℝ, sc (eD g) N = sc ed0 N * sc (g * eP) N := fun g => (rw_sc_split ed0 (g * eP) hN1).symm
  rcases hcl with hp | hp
  · -- primary: the level `g0` is at most `E_*`
    have hg : D.g₀ j = EStar := by unfold Block.g₀; rw [if_pos hp]
    rw [hg] at hgX0
    refine ⟨g0, ⟨⟨hg0, hgX0⟩, Or.inr ⟨l, hgsc⟩⟩, ?_, ?_, Or.inl hp⟩
    · rw [hsc_eD, hgsc]; exact hdl
    · rw [hsc_eD, hgsc]; exact hMl.le
  · -- medium: the level is at least `ℓ_*`; below it the level `ℓ_*` is used
    have hg : D.g₀ j = aStar := by unfold Block.g₀; rw [if_neg (by rw [hp]; intro h; cases h)]
    have hDj : D.δ₀ j = sc (eD lStar) N := by
      unfold Block.δ₀; rw [if_neg (by rw [hp]; intro h; cases h)]
    rw [hg] at hgX0
    have hlS : lStar ∈ Icc 0 EStar := ⟨by unfold lStar; norm_num, by unfold lStar EStar; norm_num⟩
    by_cases hlt : g0 < lStar
    · refine ⟨lStar, ⟨hlS, Or.inl (by simp)⟩, ?_, ?_, Or.inr ⟨hp, le_rfl, hLA⟩⟩
      · rw [← hDj]; exact le_max_left _ _
      · have hmono : sc (eD g0) N ≤ sc (eD lStar) N := by
          rw [hsc_eD, hsc_eD]
          apply mul_le_mul_of_nonneg_left _ (rs_sc_pos _ N hN1).le
          exact rg_sc_le (mul_le_mul_of_nonneg_right hlt.le rb_eP_nonneg) N hN1
        have h2 : sc (eD g0) N = sc ed0 N * 2 ^ l := by rw [hsc_eD, hgsc]
        linarith [hMl, hmono, h2]
    · have hgE : g0 ∈ Icc 0 EStar := ⟨hg0, hgX0.trans (by unfold aStar EStar; norm_num)⟩
      refine ⟨g0, ⟨hgE, Or.inr ⟨l, hgsc⟩⟩, ?_, ?_, Or.inr ⟨hp, not_lt.1 hlt, hgX0⟩⟩
      · rw [hsc_eD, hgsc]; exact hdl
      · rw [hsc_eD, hgsc]; exact hMl.le

lemma rb_eta_pos : 0 < eta := rw_eta_pos

/-- The ratio `N^(-10η) N^(eD g) ≥ 24 N^(eH) N^(eD g)` against the force cut `N^(eB g)`, uniformly in `g`. -/
lemma rb_tiny : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ g : ℝ, 24 * sc eH n * sc (eD g) n ≤ sc (eB g) n := by
  have hac : eH + ed0 < eb := by
    unfold eH ed0 eb; linarith [rb_eta_pos]
  obtain ⟨N₀, h⟩ := rg_pow_small (eH + ed0) eb 24 1 hac (by norm_num) one_pos
  refine ⟨max N₀ 1, fun n hn g => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have h1 := h n ((le_max_left _ _).trans hn)
  have e1 : sc (eD g) n = sc ed0 n * sc (g * eP) n := (rw_sc_split ed0 (g * eP) hn1).symm
  have e2 : sc (eB g) n = sc eb n * sc (g * eP) n := (rw_sc_split eb (g * eP) hn1).symm
  have e3 : sc eH n * sc ed0 n = sc (eH + ed0) n := rw_sc_split eH ed0 hn1
  have hS : 0 ≤ sc (g * eP) n := (rs_sc_pos _ n hn1).le
  rw [e1, e2]
  calc 24 * sc eH n * (sc ed0 n * sc (g * eP) n) = (24 * (sc eH n * sc ed0 n)) * sc (g * eP) n := by ring
    _ = (24 * sc (eH + ed0) n) * sc (g * eP) n := by rw [e3]
    _ ≤ (1 * sc eb n) * sc (g * eP) n := mul_le_mul_of_nonneg_right h1 hS
    _ = sc eb n * sc (g * eP) n := by ring

/-- Integrability of the restricted pair force `1[r ≤ c] F` on `[0,u]`. -/
lemma rb_piece_int {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) {u : ℝ} (hu0 : 0 ≤ u)
    (hut : u ≤ D.tf) (i j : Fin N) (c : ℝ) :
    IntervalIntegrable (fun v => if D.r v i j ≤ c then D.F v i j else 0) volume 0 u := by
  have hsub : Icc 0 u ⊆ Icc 0 D.tf := Icc_subset_Icc_right hut
  have hFc : ContinuousOn (fun v => D.F v i j) (Icc 0 D.tf) := phys_F D hD hN i j
  have hIc : IntegrableOn (fun v => D.F v i j) (Icc 0 u) := (hFc.mono hsub).integrableOn_Icc
  have hS := closed_r D hD hN i j c
  have h1 := hIc.indicator hS.measurableSet
  have h2 : IntegrableOn (fun v => if D.r v i j ≤ c then D.F v i j else 0) (Icc 0 u) := by
    refine h1.congr_fun (fun v hv => ?_) measurableSet_Icc
    have hvT : v ∈ Icc 0 D.tf := hsub hv
    by_cases hp : D.r v i j ≤ c
    · simp [Set.indicator_apply, hvT, hp]
    · simp [Set.indicator_apply, hvT, hp]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hu0).2 h2

/-- The relative velocity change of two nonsecondary labels, up to time `v ≤ tf`: at most `8 sc(d_E) + 4 C sc(H)`. -/
lemma rb_pair_vel {Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hC : ChaosData T pad Cf cf f) (hN1 : 1 ≤ N) (D : Block N)
    (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad) {v : ℝ} (hv : v ∈ Icc 0 D.tf)
    {i j : Fin N} (hi : D.kind i ≠ Cls.secondary) (hvi : v ≤ H.entry D i) (hvj : v ≤ H.entry D j)
    (hj : D.kind j ≠ Cls.secondary) :
    ‖((D.γ v i).2 - (D.γ v j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)‖ ≤ 8 * sc (eD EStar) N + 4 * max Cf 0 * sc eH N := by
  have h1 := rg_vel_change D H hH hD hpad hC hv hvi
  have h2 := rg_vel_change D H hH hD hpad hC hv hvj
  have g1 := rg_guard_nonsec_le N hN1 (D.kind i) hi
  have g2 := rg_guard_nonsec_le N hN1 (D.kind j) hj
  have hsplit : ‖((D.γ v i).2 - (D.γ v j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)‖ ≤
      ‖(D.γ v i).2 - (D.γ 0 i).2‖ + ‖(D.γ v j).2 - (D.γ 0 j).2‖ := by
    have e : ((D.γ v i).2 - (D.γ v j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2) =
        ((D.γ v i).2 - (D.γ 0 i).2) - ((D.γ v j).2 - (D.γ 0 j).2) := by abel
    rw [e]; exact norm_sub_le _ _
  have hC' : Cf * v ≤ max Cf 0 * v := mul_le_mul_of_nonneg_right (le_max_left _ _) hv.1
  have hC'' : max Cf 0 * v ≤ max Cf 0 * (2 * sc eH N) :=
    mul_le_mul_of_nonneg_left (hv.2.trans hD.range.2) (le_max_right _ _)
  have e4 : max Cf 0 * (2 * sc eH N) = 2 * (max Cf 0 * sc eH N) := by ring
  linarith

/-- **One partner of the group** (`rb_pair`): the restricted impulse of `i ∈ grp j` on `[0,u]` is at most
`16π N^(-10η) D_g`, where the level `g` of `j` satisfies `N^(eU - gP)` as the relative speed bound. -/
lemma rb_pair {Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hC : ChaosData T pad Cf cf f) {D : Block N} (hD : D.Physical T pad f)
    (hpad : D.tf < pad) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    (hsm : 8 * sc (eD EStar) N + 4 * max Cf 0 * sc eH N ≤ 1 / 2 * sc (eU - EStar * eP) N)
    {i j : Fin N} (hij : i ≠ j) (hgrp : i ∈ D.grp j) (hjk : D.kind j ≠ Cls.secondary)
    (hui : u ≤ H.entry D i) (huj : u ≤ H.entry D j) {g : ℝ} (hg : IsLevel N g)
    (hkind : D.kind j = Cls.primary ∨ (D.kind j = Cls.medium ∧ lStar ≤ g ∧ g ≤ aStar))
    (hS : ∀ v ∈ Icc 0 u, D.r v i j ≤ sc eb N → sc (eU - g * eP) N ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) :
    ∫ v in (0 : ℝ)..u, (if D.r v i j ≤ sc eb N then D.F v i j else 0) ≤
      16 * Real.pi * sc (-(10 * eta)) N * sc (eD g) N := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hkeq, -, -, -⟩ := rh_grp D hD H hgrp
  have hki : D.kind i ≠ Cls.secondary := by rw [hkeq]; exact hjk
  have hgE : g ≤ EStar := hg.1.2
  have hg0 : 0 ≤ g := hg.1.1
  have hsub : Icc 0 u ⊆ Icc 0 D.tf := Icc_subset_Icc_right hu.2
  have hFc : ContinuousOn (fun v => D.F v i j) (Icc 0 D.tf) := phys_F D hD hN i j
  have hFi : IntervalIntegrable (fun v => D.F v i j) volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).2 ((hFc.mono hsub).integrableOn_Icc)
  have hint := rb_piece_int D hD hN hu.1 hu.2 i j (sc eb N)
  have hB0 : 0 ≤ 16 * Real.pi * sc (-(10 * eta)) N * sc (eD g) N :=
    mul_nonneg (mul_nonneg (by positivity) (rs_sc_pos _ N hN1).le) (rs_sc_pos _ N hN1).le
  by_cases hex : ∃ v ∈ Icc 0 u, D.r v i j ≤ sc eb N
  · obtain ⟨v₀, hv₀, hr₀⟩ := hex
    have hw0' := hS v₀ hv₀ hr₀
    have hwpos : 0 < ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := lt_of_lt_of_le (rs_sc_pos _ N hN1) hw0'
    have hE : sc (eU - EStar * eP) N ≤ sc (eU - g * eP) N :=
      rg_sc_le (sub_le_sub_left (mul_le_mul_of_nonneg_right hgE rb_eP_nonneg) eU) N hN1
    have hvel : ∀ v ∈ Icc 0 u, ‖((D.γ v i).2 - (D.γ v j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)‖ ≤
        ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ / 2 := by
      intro v hv
      have hvD : v ∈ Icc 0 D.tf := ⟨hv.1, hv.2.trans hu.2⟩
      have h1 := rb_pair_vel hC hN1 D H hH hD hpad hvD hki (hv.2.trans hui) (hv.2.trans huj) hjk
      linarith
    have hF := rs_integral_F hN1 D hD i j hwpos le_rfl hu.1 hu.2 rfl hvel
    have hmono : ∫ v in (0 : ℝ)..u, (if D.r v i j ≤ sc eb N then D.F v i j else 0) ≤
        ∫ v in (0 : ℝ)..u, D.F v i j :=
      intervalIntegral.integral_mono_on hu.1 hint hFi (fun v _ => by
        split_ifs
        · exact le_rfl
        · exact rg_F_nonneg D v i j)
    have hch : charge N / D.ε = sc (2 * es D.β) N := by
      rw [show D.ε = coreRadius D.β N from rfl]; exact rw_charge_eps D.β hN1
    rw [hch] at hF
    have hinv : 1 / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ sc (-(eU - g * eP)) N := by
      rw [← rw_inv_sc _ hN1]; exact one_div_le_one_div_of_le (rs_sc_pos _ N hN1) hw0'
    have key0 : 2 * es D.β + -eU + -ed0 ≤ -(10 * eta) := by
      obtain ⟨hb1, hb2⟩ := hD.beta
      simp only [es, eU, ed0, rw_eta]; linarith
    have hexp : sc (2 * es D.β) N * sc (-(eU - g * eP)) N ≤ sc (-(10 * eta)) N * sc (eD g) N := by
      rw [rw_sc_split _ _ hN1, rw_sc_split _ _ hN1]
      apply rg_sc_le _ N hN1
      unfold eD
      linarith
    have hS2 : 0 ≤ sc (2 * es D.β) N := (rs_sc_pos _ N hN1).le
    calc ∫ v in (0 : ℝ)..u, (if D.r v i j ≤ sc eb N then D.F v i j else 0)
        ≤ ∫ v in (0 : ℝ)..u, D.F v i j := hmono
      _ ≤ 16 * Real.pi * sc (2 * es D.β) N / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := hF
      _ = 16 * Real.pi * (sc (2 * es D.β) N * (1 / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖)) := by ring
      _ ≤ 16 * Real.pi * (sc (2 * es D.β) N * sc (-(eU - g * eP)) N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hS2) (by positivity)
      _ ≤ 16 * Real.pi * (sc (-(10 * eta)) N * sc (eD g) N) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 16 * Real.pi * sc (-(10 * eta)) N * sc (eD g) N := by ring
  · have hz : ∫ v in (0 : ℝ)..u, (if D.r v i j ≤ sc eb N then D.F v i j else 0) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
      intro v hv
      rw [uIcc_of_le hu.1] at hv
      exact if_neg (fun h => hex ⟨v, hv, h⟩)
    rw [hz]; exact hB0

/-- **Item 2 (`rb_own`)**: the impulse of the other labels of the group of a nonsecondary `j`, within the force cut
`sc eb N`, on `[0,u]`, is at most `N^(-c) (δ₀ j + 𝒜_j(u))`, with `c = 5η`; the constant is uniform in `K` and `CR`. -/
theorem rb_own (T pad Cf cf : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ m₀ : ℕ, ∀ CR K : ℝ, 0 < CR → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f → D.tf < pad →
      D.m₀ = m₀ → RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O → ∀ H : Entries N, H.IsHistory D →
      ∀ t : ℝ, rb_Hyp D H t → t ≤ D.tf → ∀ j : Fin N, D.kind j ≠ Cls.secondary → ∀ u : ℝ, u ∈ Icc 0 t → u ≤ H.entry D j →
        ∫ v in (0 : ℝ)..u, ∑ i ∈ (D.grp j).filter (fun i => i ≠ j ∧ D.r v i j ≤ sc eb N), D.F v i j ≤
          sc (-(5 * eta)) N * (D.δ₀ j + H.Amax D u j) := by
  refine ⟨5 * eta, by linarith [rb_eta_pos], fun m₀ CR K hCR => ?_⟩
  obtain ⟨N₀s, hs⟩ := rs_speed_level T pad Cf cf
  obtain ⟨N₀p, hp⟩ := rg_pair_nonsec_small (le_max_right Cf 0)
  obtain ⟨N₀t, ht⟩ := rb_tiny
  obtain ⟨N₀m, hm⟩ := rg_pow_small 0 (5 * eta) ((m₀ : ℝ) * (16 * Real.pi)) 1 (by linarith [rb_eta_pos])
    (by positivity) one_pos
  refine ⟨max (max N₀s N₀p) (max N₀t (max N₀m 2)), fun f hC N hN D hD hpad hmD hR H hH t hyp htD j hk u hu huj => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hs1, hp1⟩, ht1, hm1, h2⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := h2
  have hsc0 : sc 0 N = 1 := by unfold sc; simp
  have hmN : (m₀ : ℝ) * (16 * Real.pi) ≤ sc (5 * eta) N := by
    have := hm N hm1
    rw [hsc0, mul_one, one_mul] at this
    exact this
  have hsm := hp N hp1
  have hT := ht N ht1
  have hw5 : sc (5 * eta) N * sc (-(10 * eta)) N = sc (-(5 * eta)) N := by
    rw [rw_sc_split _ _ hN1]; congr 1; ring
  have hw0 : 0 ≤ sc (-(10 * eta)) N := (rs_sc_pos _ N hN1).le
  have hu' : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.trans htD⟩
  have hyp_u : rb_Hyp D H u := rb_Hyp_mono hyp hu.2
  have hAnn := rh_Amax_nonneg D hD H hH hu.1 j
  have hδn := rh_delta_nonneg D hN1 j
  have hcS : 0 ≤ sc (-(5 * eta)) N := (rs_sc_pos _ N hN1).le
  by_cases hjO : j ∈ D.O
  · -- an omitted label has entry time `0`, so `u = 0`
    have h0 : H.entry D j = 0 := by unfold Entries.entry; simp [hjO]
    have hu0 : u = 0 := le_antisymm (huj.trans h0.le) hu.1
    subst hu0
    rw [intervalIntegral.integral_same]
    exact mul_nonneg hcS (add_nonneg hδn hAnn)
  -- the level of `j` at time `u`
  obtain ⟨g, hg, hMg1, hMg2, hkg⟩ := rb_level hD hN2 H hH hu' huj hk
  have hM4 : D.δ₀ j + H.Amax D u j ≤ 4 * sc (eD g) N := by
    have a1 := le_max_left (D.δ₀ j) (H.Amax D u j)
    have a2 := le_max_right (D.δ₀ j) (H.Amax D u j)
    linarith
  have hZM : sc (eD g) N ≤ D.δ₀ j + H.Amax D u j := by
    have hmaxle : max (D.δ₀ j) (H.Amax D u j) ≤ D.δ₀ j + H.Amax D u j :=
      max_le (by linarith) (by linarith)
    linarith
  have hTg := hT g
  -- the shift of every group label, before the entry, within the force cut
  have hshift : ∀ v ∈ Icc 0 u, ∀ k, k ∈ D.grp j → v ≤ H.entry D k →
      ‖(D.γ v k).1 - (D.bar v k).1‖ ≤ sc (eB g) N := by
    intro v hv k hkj hvk
    obtain ⟨hkk, -, hAk, -⟩ := rh_grp D hD H hkj
    have hks : D.kind k ≠ Cls.secondary := by rw [hkk]; exact hk
    have hsh := rh_shift D hD hpad hN2 H hH hyp_u (hu.2.trans htD) hv hvk hks
    have hδk : D.δ₀ k = D.δ₀ j := by unfold Block.δ₀; rw [hkk]
    have hmono := rh_Amax_mono D hD hN2 H hH hv.1 hv.2 (hu.2.trans htD) j
    calc ‖(D.γ v k).1 - (D.bar v k).1‖ ≤ 6 * sc eH N * (D.δ₀ k + H.Amax D v k) := hsh
      _ = 6 * sc eH N * (D.δ₀ j + H.Amax D v j) := by rw [hδk, hAk v]
      _ ≤ 6 * sc eH N * (4 * sc (eD g) N) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) (rs_sc_pos _ N hN1).le)
      _ = 24 * sc eH N * sc (eD g) N := by ring
      _ ≤ sc (eB g) N := hTg
  -- the sum over the group, term by term
  have hsum_eq : ∫ v in (0 : ℝ)..u, ∑ i ∈ (D.grp j).filter (fun i => i ≠ j ∧ D.r v i j ≤ sc eb N), D.F v i j =
      ∫ v in (0 : ℝ)..u, ∑ i ∈ D.grp j, (if i ≠ j ∧ D.r v i j ≤ sc eb N then D.F v i j else 0) := by
    simp only [Finset.sum_filter]
  have hint : ∀ i ∈ D.grp j, IntervalIntegrable
      (fun v => if i ≠ j ∧ D.r v i j ≤ sc eb N then D.F v i j else 0) volume 0 u := by
    intro i _
    by_cases hij : i = j
    · have hfun : (fun v : ℝ => if i ≠ j ∧ D.r v i j ≤ sc eb N then D.F v i j else 0) = fun _ => (0 : ℝ) := by
        funext v; simp [hij]
      rw [hfun]; exact intervalIntegrable_const
    · have hfun : (fun v : ℝ => if i ≠ j ∧ D.r v i j ≤ sc eb N then D.F v i j else 0) =
          fun v => if D.r v i j ≤ sc eb N then D.F v i j else 0 := by
        funext v; simp [hij]
      rw [hfun]; exact rb_piece_int D hD hN2 hu.1 (hu.2.trans htD) i j (sc eb N)
  have hB0 : 0 ≤ 16 * Real.pi * sc (-(10 * eta)) N * sc (eD g) N :=
    mul_nonneg (mul_nonneg (by positivity) hw0) (rs_sc_pos _ N hN1).le
  have hper : ∀ i ∈ D.grp j, ∫ v in (0 : ℝ)..u, (if i ≠ j ∧ D.r v i j ≤ sc eb N then D.F v i j else 0) ≤
      16 * Real.pi * sc (-(10 * eta)) N * sc (eD g) N := by
    intro i hi
    by_cases hij : i = j
    · have hfun : (fun v : ℝ => if i ≠ j ∧ D.r v i j ≤ sc eb N then D.F v i j else 0) = fun _ => (0 : ℝ) := by
        funext v; simp [hij]
      rw [hfun, intervalIntegral.integral_const]; simpa using hB0
    · have hki := rh_grp D hD H hi
      have hjgi : j ∈ D.grp i := by rw [rh_grp_eq D hi]; exact rs_self_mem D j
      have hui : u ≤ H.entry D i := by rw [hki.2.2.2]; exact huj
      have hkind_i : D.kind i = Cls.primary ∨ (D.kind i = Cls.medium ∧ lStar ≤ g ∧ g ≤ aStar) := by
        rw [hki.1]; exact hkg
      have hS : ∀ v ∈ Icc 0 u, D.r v i j ≤ sc eb N → sc (eU - g * eP) N ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
        intro v hv hr
        have hvD : v ∈ Icc 0 D.tf := ⟨hv.1, hv.2.trans hu'.2⟩
        have hg0 : 0 ≤ g := hg.1.1
        have hrB : D.r v i j ≤ sc (eB g) N :=
          hr.trans (rg_sc_le (le_add_of_nonneg_right (mul_nonneg hg0 rb_eP_nonneg)) N hN1)
        exact hs f hC N hs1 D H hD hpad hH hvD i j hij (hv.2.trans hui) (hv.2.trans huj) hjgi g hg hkind_i
          (hshift v hv i hi (hv.2.trans hui)) (hshift v hv j (rs_self_mem D j) (hv.2.trans huj)) hrB
      have hpair := rb_pair hC hD hpad hN2 H hH hu' hsm hij hi hk hui huj hg hkg hS
      have hfun : (fun v : ℝ => if i ≠ j ∧ D.r v i j ≤ sc eb N then D.F v i j else 0) =
          fun v => if D.r v i j ≤ sc eb N then D.F v i j else 0 := by
        funext v; simp [hij]
      rw [hfun]; exact hpair
  rw [hsum_eq, intervalIntegral.integral_finsetSum hint]
  have hcard : ((D.grp j).card : ℝ) ≤ m₀ := by
    have hc : (D.grp j).card ≤ m₀ := hR.size j hjO
    exact_mod_cast hc
  calc ∑ i ∈ D.grp j, ∫ v in (0 : ℝ)..u, (if i ≠ j ∧ D.r v i j ≤ sc eb N then D.F v i j else 0)
      ≤ ∑ _i ∈ D.grp j, 16 * Real.pi * sc (-(10 * eta)) N * sc (eD g) N := Finset.sum_le_sum hper
    _ = ((D.grp j).card : ℝ) * (16 * Real.pi * sc (-(10 * eta)) N * sc (eD g) N) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m₀ : ℝ) * (16 * Real.pi * sc (-(10 * eta)) N * sc (eD g) N) :=
        mul_le_mul_of_nonneg_right hcard hB0
    _ = ((m₀ : ℝ) * (16 * Real.pi)) * sc (-(10 * eta)) N * sc (eD g) N := by ring
    _ ≤ (sc (5 * eta) N) * sc (-(10 * eta)) N * sc (eD g) N := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmN hw0) (rs_sc_pos _ N hN1).le
    _ = sc (-(5 * eta)) N * sc (eD g) N := by rw [hw5]
    _ ≤ sc (-(5 * eta)) N * (D.δ₀ j + H.Amax D u j) := mul_le_mul_of_nonneg_left hZM hcS

end ChaosF.Proofs
