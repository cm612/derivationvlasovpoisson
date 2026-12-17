module

public import CoulombCutoff.Long.S3Shift.Bj
public import CoulombCutoff.Long.S3Shift.RowsB
public import CoulombCutoff.Long.S2Law.Disjoint
public import CoulombCutoff.Long.S3Shift.QuadrowsAux

/-!
# Quadratic row sums: `eq:quadrows` (rev3 §3.2)

Realises `eq:quadrows` of rev3 (L992-998, R3.3.6; node B.3.6): on `eq:occ`, with parameter `A`,
`∑_i b_i² ≪ p` and `∑_i B_i² ≤ 1`, `b_i = ∑_k b_{ik}`, `b_{ik} = B_{ik} + J_{ik}`. Route: the
expectations are `≾ N m⁴ + m³/ε² ≪ p` (resp. `≾ N m⁴ + m ≪ 1`), the incident sums are controlled
by `eq:rowsB` (`≲ max_i b_i² ≪ 1`, resp. `≾ (m M_1)² ≪ 1/p`), then Lemma 10
(`disjoint_corollary`, B.2.4).

Lean form: as `rowsB_bound`: `≪` is `≤ L^{-c₀}` with `c₀ > 0` chosen first, `Cb > 0` arbitrary,
`N ≥ N₀(A, C₁, C₂, …)`, the exceptional set `{occ ∧ ¬ (…)}` has `μ_t^{⊗N}`-outer measure
`≤ e^{-A p}`. The rows are the enlarged ones, `B^{enl}_i, J^{enl}_i` (support `|R| ≤ 8m`; rev3 L959
"the same estimates with any fixed enlargement of the support", used at L1033-1034 to control
the rows at the new points; orchestrator change, DEVLOG); they dominate `B_i, J_i`.
Differs from the paper: `∑ B_i² ≤ 1` is the bound with constant exactly `1` (true
for large `N` since the quantity is `≪ 1`); D3.

Main declarations: `quadrows_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- **`eq:quadrows`** (rev3 L992-998, R3.3.6; B.3.6). -/
theorem quadrows_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptionalAt A (pLong β κ N) N (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z : Config N | OccupationCondition β C₁ C₂ Z ∧
          ¬ ((∑ i, ((shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bRowEnl Cb
                (cutoffScale β N) (mLong β κ N) t Z i +
              (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jRowEnl Cb
                (cutoffScale β N) (mLong β κ N) t Z i) ^ 2 ≤
              lScale N ^ (-c₀) * pLong β κ N) ∧
            ∑ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bRowEnl Cb
                (cutoffScale β N) (mLong β κ N) t Z i ^ 2 ≤ 1)} := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb C₁ C₂ hC₁
  obtain ⟨cs, hcs, HS⟩ := qr_scales hD.beta_mem hD.kappa_mem
  obtain ⟨K1, N1, h1⟩ := bjEnl_row_one ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb cs hcs
  obtain ⟨K2, N2, h2⟩ := bjEnl_row_two_b ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb cs hcs
  obtain ⟨K3, N3, h3⟩ := bjEnl_row_two_B ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb cs hcs
  refine ⟨2 * cs, by positivity, fun A hA => ?_⟩
  obtain ⟨Kr, Nr, hr⟩ := rowsBEnl_core ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb C₁ C₂ hC₁ cs hcs
    (A + 2) (by linarith)
  set k1 := max K1 0 with hk1
  set k2 := max K2 0 with hk2
  set k3 := max K3 0 with hk3
  set kr := max Kr 0 with hkr
  have hk10 : 0 ≤ k1 := le_max_right _ _
  have hk20 : 0 ≤ k2 := le_max_right _ _
  have hk30 : 0 ≤ k3 := le_max_right _ _
  have hkr0 : 0 ≤ kr := le_max_right _ _
  set Kbig : ℝ := 4 * Real.exp 1 * (k1 ^ 2 + k2 + k3) + 144 * (A + 3) * kr ^ 2 + 1 with hKbig
  obtain ⟨Nq, hNq⟩ := eventually_le_lScale_rpow Kbig hcs
  refine ⟨max (max (max N1 N2) (max N3 Nr)) (max Nq 2), ?_⟩
  intro f φ hsol N hN t ht
  have hN1 : N1 ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN2 : N2 ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN3 : N3 ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hNr : Nr ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hNq' : Nq ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2' : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN1' : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1'
  have := qr_referenceDensity_isProbability hD hsol hN2' ht
  have hb1 := h1 f φ hsol N hN1 t ht
  have hb2 := h2 f φ hsol N hN2 t ht
  have hb3 := h3 f φ hsol N hN3 t ht
  have hrN := hr f φ hsol N hNr t ht
  have hKq := hNq N hNq'
  obtain ⟨hq1, hp1, hεm, hm8, hNm4, hm3ε, hJs, hmMp, -⟩ := HS N hN1'
  have hφc := qr_phi_continuous hD.sign hsol
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t with hμ
  set ε := cutoffScale β N with hεd
  set m := mLong β κ N with hmd
  set p := pLong β κ N with hpd
  set M₁ := M1Long β N with hM₁d
  set L := lScale N with hLd
  set q := L ^ cs with hq
  have hL1 : 1 ≤ L := lScale_one_le hN1'
  have hL0 : 0 < L := by linarith
  have hq0 : 0 < q := by linarith
  have hε : 0 < ε := Real.rpow_pos_of_pos hNpos _
  have hm : 0 < m := Real.rpow_pos_of_pos hL0 _
  have hM₁ : 0 < M₁ := Real.rpow_pos_of_pos hL0 _
  have hp0 : 0 < p := by linarith
  set iq := q⁻¹ with hiq
  have hiq0 : 0 < iq := inv_pos.2 hq0
  have hiq1 : iq ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hqiq : q * iq = 1 := mul_inv_cancel₀ hq0.ne'
  rw [← inv_pow] at hm8 hNm4 hm3ε hJs hmMp
  have hLc0 : L ^ (-(2 * cs)) = iq ^ 2 := by
    rw [hiq, inv_pow, Real.rpow_neg hL0.le, hq, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 2; push_cast; ring
  -- the kernels
  set Lb : Phase → Phase → ℝ := fun z z' =>
    cx.bPairEnl Cb ε N m t z z' + cx.jPairEnl Cb ε N m t z z' with hLb
  set LB : Phase → Phase → ℝ := fun z z' => cx.bPairEnl Cb ε N m t z z' with hLB
  obtain ⟨hmB, hmb⟩ := cx.qrMeasurable_enl_pair hφc t hm.le Cb ε N
  have hLB0 : ∀ z z', 0 ≤ LB z z' := fun z z' => cx.qrBPairEnl_nonneg hCb.le hε.le N hm.le t z z'
  have hLb0 : ∀ z z', 0 ≤ Lb z z' := fun z z' =>
    add_nonneg (hLB0 z z') (cx.qrJPairEnl_nonneg hCb.le hε.le N hm.le t z z')
  have hLBs : ∀ z z', LB z z' = LB z' z := fun z z' => cx.bPairEnl_comm Cb ε N m t z z'
  have hLbs : ∀ z z', Lb z z' = Lb z' z := fun z z' => by
    simp only [hLb]; rw [cx.bPairEnl_comm, cx.jPairEnl_comm]
  have hLBb : ∀ z z', LB z z' ≤ Lb z z' := fun z z' =>
    le_add_of_nonneg_right (cx.qrJPairEnl_nonneg hCb.le hε.le N hm.le t z z')
  -- expectations
  have hX1 : (N : ℝ≥0∞) * rowNormOne μ Lb ≤ ENNReal.ofReal (k1 * q * m ^ 2) :=
    hb1.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  have hX1B : (N : ℝ≥0∞) * rowNormOne μ LB ≤ ENNReal.ofReal (k1 * q * m ^ 2) := by
    refine le_trans ?_ hX1
    gcongr
    exact qr_rowNormOne_mono μ hLB0 hLBb
  have hX2 : (N : ℝ≥0∞) ^ 2 * rowNorm μ Lb ^ 2 ≤ ENNReal.ofReal (k2 * q * (m ^ 3 / ε ^ 2)) :=
    hb2.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  have hX3 : (N : ℝ≥0∞) ^ 2 * rowNorm μ LB ^ 2 ≤ ENNReal.ofReal (k3 * q * m) :=
    hb3.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  have t1 : (N : ℝ) * (k1 * q * m ^ 2) ^ 2 ≤ k1 ^ 2 * iq ^ 6 := by
    have e : (N : ℝ) * (k1 * q * m ^ 2) ^ 2 = k1 ^ 2 * q ^ 2 * ((N : ℝ) * m ^ 4) := by ring
    rw [e]
    calc k1 ^ 2 * q ^ 2 * ((N : ℝ) * m ^ 4) ≤ k1 ^ 2 * q ^ 2 * iq ^ 8 := by gcongr
      _ = k1 ^ 2 * iq ^ 6 * (q * iq) ^ 2 := by ring
      _ = k1 ^ 2 * iq ^ 6 := by rw [hqiq]; ring
  have t2 : k2 * q * (m ^ 3 / ε ^ 2) ≤ k2 * iq ^ 6 * p := by
    calc k2 * q * (m ^ 3 / ε ^ 2) ≤ k2 * q * (iq ^ 8 * p) := by gcongr
      _ = k2 * iq ^ 6 * p * (iq * (q * iq)) := by ring
      _ ≤ k2 * iq ^ 6 * p * 1 := by
          rw [hqiq, mul_one]
          exact mul_le_mul_of_nonneg_left hiq1 (by positivity)
      _ = k2 * iq ^ 6 * p := mul_one _
  have t3 : k3 * q * m ≤ k3 * iq ^ 6 := by
    calc k3 * q * m ≤ k3 * q * iq ^ 8 := by gcongr
      _ = k3 * iq ^ 6 * (iq * (q * iq)) := by ring
      _ ≤ k3 * iq ^ 6 * 1 := by
          rw [hqiq, mul_one]
          exact mul_le_mul_of_nonneg_left hiq1 (by positivity)
      _ = k3 * iq ^ 6 := mul_one _
  set Eb : ℝ := (N : ℝ) * (k1 * q * m ^ 2) ^ 2 + k2 * q * (m ^ 3 / ε ^ 2) with hEb
  set EB : ℝ := (N : ℝ) * (k1 * q * m ^ 2) ^ 2 + k3 * q * m with hEB
  have hEb3 : (N : ℝ≥0∞) ^ 3 * rowNormOne μ Lb ^ 2 ≤ ENNReal.ofReal Eb :=
    (qr_cube_le hX1 (by positivity)).trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ k2 * q * (m ^ 3 / ε ^ 2) := by positivity
      linarith))
  have hEb2 : (N : ℝ≥0∞) ^ 2 * rowNorm μ Lb ^ 2 ≤ ENNReal.ofReal Eb :=
    hX2.trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ (N : ℝ) * (k1 * q * m ^ 2) ^ 2 := by positivity
      linarith))
  have hEB3 : (N : ℝ≥0∞) ^ 3 * rowNormOne μ LB ^ 2 ≤ ENNReal.ofReal EB :=
    (qr_cube_le hX1B (by positivity)).trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ k3 * q * m := by positivity
      linarith))
  have hEB2 : (N : ℝ≥0∞) ^ 2 * rowNorm μ LB ^ 2 ≤ ENNReal.ofReal EB :=
    hX3.trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ (N : ℝ) * (k1 * q * m ^ 2) ^ 2 := by positivity
      linarith))
  -- the constants against `q`
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hKiq : ∀ x : ℝ, 0 ≤ x → x ≤ Kbig → x * iq ≤ 1 := fun x hx0 hx => by
    calc x * iq ≤ q * iq := mul_le_mul_of_nonneg_right (hx.trans hKq) hiq0.le
      _ = 1 := hqiq
  have hiqpow : ∀ j : ℕ, iq ^ j ≤ 1 := fun j => pow_le_one₀ hiq0.le hiq1
  have hmul1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy1 =>
    (mul_le_mul_of_nonneg_right hx hy0).trans (by rw [one_mul]; exact hy1)
  have hA3 : 0 ≤ A + 3 := by linarith
  have hT1 : 0 ≤ 4 * Real.exp 1 * k3 := by positivity
  have hT2 : 0 ≤ 144 * (A + 3) * kr ^ 2 := by positivity
  have hT3 : 0 ≤ 4 * Real.exp 1 * k2 := by positivity
  have hT4 : 0 ≤ 4 * Real.exp 1 * (k1 ^ 2 + k2 + k3) := by positivity
  have c1 : 4 * Real.exp 1 * (k1 ^ 2 + k2) * iq ≤ 1 :=
    hKiq _ (by positivity) (by rw [hKbig]; linarith)
  have c2 : 4 * Real.exp 1 * (k1 ^ 2 + k3) * iq ≤ 1 :=
    hKiq _ (by positivity) (by rw [hKbig]; linarith)
  have c3 : 144 * (A + 3) * kr ^ 2 * iq ≤ 1 :=
    hKiq _ hT2 (by rw [hKbig]; linarith)
  have c4 : 36 * (A + 3) * kr ^ 2 * iq ≤ 1 := by
    have := mul_nonneg (mul_nonneg hA3 (sq_nonneg kr)) hiq0.le
    linarith
  -- the parameters of Lemma 10
  set nn : ℕ := ⌈(A + 2) * p⌉₊ with hnn
  have hn_ge : (A + 2) * p ≤ nn := Nat.le_ceil _
  have hn_le : (nn : ℝ) ≤ (A + 3) * p := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (A + 2) * p by positivity)
    linarith
  have hn1 : 1 ≤ nn := by
    have hAp := mul_nonneg (show (0 : ℝ) ≤ A by linarith) hp0.le
    have : (1 : ℝ) ≤ nn := by linarith
    exact_mod_cast this
  set u₁ : ℝ := iq ^ 2 * p / 2 with hu₁
  have hu₁0 : 0 < u₁ := by positivity
  have hrat1 : 2 * Eb ≤ Real.exp (-1) * u₁ := by
    have hE : Eb ≤ (k1 ^ 2 + k2) * iq ^ 6 * p := by
      have : k1 ^ 2 * iq ^ 6 ≤ k1 ^ 2 * iq ^ 6 * p :=
        le_mul_of_one_le_right (by positivity) hp1
      rw [hEb]; linarith
    calc 2 * Eb ≤ 2 * ((k1 ^ 2 + k2) * iq ^ 6 * p) := by linarith
      _ = (4 * Real.exp 1 * (k1 ^ 2 + k2) * iq * iq ^ 3) * (Real.exp (-1) * u₁) := by
          rw [hu₁, Real.exp_neg]; field_simp; ring
      _ ≤ 1 * (Real.exp (-1) * u₁) := by
          gcongr
          exact hmul1 _ _ c1 (by positivity) (hiqpow 3)
      _ = Real.exp (-1) * u₁ := one_mul _
  have hrat2 : 2 * EB ≤ Real.exp (-1) * (1 / 2) := by
    have hE : EB ≤ (k1 ^ 2 + k3) * iq ^ 6 := by rw [hEB]; linarith
    calc 2 * EB ≤ 2 * ((k1 ^ 2 + k3) * iq ^ 6) := by linarith
      _ = (4 * Real.exp 1 * (k1 ^ 2 + k3) * iq * iq ^ 5) * (Real.exp (-1) * (1 / 2)) := by
          rw [Real.exp_neg]; field_simp; ring
      _ ≤ 1 * (Real.exp (-1) * (1 / 2)) := by
          gcongr
          exact hmul1 _ _ c2 (by positivity) (hiqpow 5)
      _ = Real.exp (-1) * (1 / 2) := one_mul _
  -- the row bounds
  set R₁ : ℝ := 2 * (kr * q * (m * M₁)) * (m / ε) with hR₁
  set R₂ : ℝ := kr * q * (m * M₁) with hR₂
  have hR₁0 : 0 ≤ R₁ := by positivity
  have hR₂0 : 0 ≤ R₂ := by positivity
  have hmε : 1 ≤ m / ε := by rw [le_div_iff₀ hε]; linarith
  have hR₁b : 18 * (nn : ℝ) * R₁ ^ 2 ≤ u₁ := by
    have hR : R₁ ≤ 2 * kr * iq ^ 7 := by
      calc R₁ = 2 * kr * q * (m ^ 2 * M₁ / ε) := by rw [hR₁]; ring
        _ ≤ 2 * kr * q * iq ^ 8 := by gcongr
        _ = 2 * kr * iq ^ 7 * (q * iq) := by ring
        _ = 2 * kr * iq ^ 7 := by rw [hqiq, mul_one]
    calc 18 * (nn : ℝ) * R₁ ^ 2 ≤ 18 * ((A + 3) * p) * (2 * kr * iq ^ 7) ^ 2 := by
          gcongr
      _ = (144 * (A + 3) * kr ^ 2 * iq * iq ^ 11) * u₁ := by rw [hu₁]; ring
      _ ≤ 1 * u₁ := by
          gcongr
          exact hmul1 _ _ c3 (by positivity) (hiqpow 11)
      _ = u₁ := one_mul _
  have hR₂b : 18 * (nn : ℝ) * R₂ ^ 2 ≤ 1 / 2 := by
    calc 18 * (nn : ℝ) * R₂ ^ 2 ≤ 18 * ((A + 3) * p) * R₂ ^ 2 := by gcongr
      _ = 18 * (A + 3) * kr ^ 2 * q ^ 2 * ((m * M₁) ^ 2 * p) := by rw [hR₂]; ring
      _ ≤ 18 * (A + 3) * kr ^ 2 * q ^ 2 * iq ^ 8 := by
          have : 0 ≤ A + 3 := by linarith
          gcongr
      _ = (36 * (A + 3) * kr ^ 2 * iq * iq ^ 5) * (1 / 2) * (q * iq) ^ 2 := by ring
      _ ≤ 1 * (1 / 2) * 1 := by
          rw [hqiq, one_pow]
          gcongr
          exact hmul1 _ _ c4 (by positivity) (hiqpow 5)
      _ = 1 / 2 := by ring
  -- the two events of Lemma 10
  have Eb_ev := qr_sq_rows_event μ Lb hmb hLb0 hLbs nn hn1 u₁ hu₁0 Eb hEb3 hEb2 hrat1 R₁ hR₁0
    hR₁b
  have EB_ev := qr_sq_rows_event μ LB hmB hLB0 hLBs nn hn1 (1 / 2) (by norm_num) EB hEB3 hEB2
    hrat2 R₂ hR₂0 hR₂b
  have hnexp : ENNReal.ofReal (Real.exp (-(nn : ℝ))) ≤
      ENNReal.ofReal (Real.exp (-((A + 2) * p))) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  unfold ParamExceptionalAt at hrN ⊢
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add hrN ((measure_union_le _ _).trans (add_le_add Eb_ev EB_ev))).trans ?_))
  · rintro Z ⟨hocc, hnot⟩
    by_cases hrows : ∀ i, cx.bRowEnl Cb ε m t Z i ≤ Kr * q * (m * M₁)
    · right
      have hRBZ : ∀ a, ∑ b ∈ Finset.univ.erase a, LB (Z a) (Z b) ≤ R₂ := fun a =>
        (hrows a).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hq0.le) (by positivity))
      have hRbZ : ∀ a, ∑ b ∈ Finset.univ.erase a, Lb (Z a) (Z b) ≤ R₁ := by
        intro a
        have hJ : ∑ b ∈ Finset.univ.erase a, cx.jPairEnl Cb ε N m t (Z a) (Z b) ≤
            m / ε * ∑ b ∈ Finset.univ.erase a, LB (Z a) (Z b) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun b _ => cx.jPairEnl_le_bPairEnl hCb.le hε N hm t _ _
            (shiftCtx_relPos_neg_continuous hsol.characteristic χ _ t _ _)
        have hB0 : 0 ≤ ∑ b ∈ Finset.univ.erase a, LB (Z a) (Z b) :=
          Finset.sum_nonneg fun b _ => hLB0 _ _
        have e : ∑ b ∈ Finset.univ.erase a, Lb (Z a) (Z b) =
            ∑ b ∈ Finset.univ.erase a, LB (Z a) (Z b) +
              ∑ b ∈ Finset.univ.erase a, cx.jPairEnl Cb ε N m t (Z a) (Z b) :=
          Finset.sum_add_distrib
        rw [e]
        calc _ ≤ ∑ b ∈ Finset.univ.erase a, LB (Z a) (Z b) +
              m / ε * ∑ b ∈ Finset.univ.erase a, LB (Z a) (Z b) := by linarith
          _ ≤ 2 * (m / ε) * ∑ b ∈ Finset.univ.erase a, LB (Z a) (Z b) := by
              have := mul_le_mul_of_nonneg_right hmε hB0
              linarith
          _ ≤ 2 * (m / ε) * R₂ := by gcongr; exact hRBZ a
          _ = R₁ := by rw [hR₁, hR₂]; ring
      have eb : ∀ i, cx.bRowEnl Cb ε m t Z i + cx.jRowEnl Cb ε m t Z i =
          ∑ k ∈ Finset.univ.erase i, Lb (Z i) (Z k) := fun i =>
        (Finset.sum_add_distrib).symm
      simp only [eb] at hnot
      rw [hLc0] at hnot
      by_cases hQ1 : ∑ i, (∑ k ∈ Finset.univ.erase i, Lb (Z i) (Z k)) ^ 2 ≤ iq ^ 2 * p
      · right
        refine ⟨hRBZ, ?_⟩
        have hQ2 : ¬ ∑ i, cx.bRowEnl Cb ε m t Z i ^ 2 ≤ 1 := fun h => hnot ⟨hQ1, h⟩
        push Not at hQ2
        have e2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
        rw [e2]
        exact hQ2
      · left
        refine ⟨hRbZ, ?_⟩
        push Not at hQ1
        rw [hu₁]; linarith
    · left
      exact ⟨hocc, hrows⟩
  · have h5 := qr_five_exp_le (A := A) hp1
    calc ENNReal.ofReal (Real.exp (-((A + 2) * p))) +
          (2 * ENNReal.ofReal (Real.exp (-(nn : ℝ))) + 2 * ENNReal.ofReal (Real.exp (-(nn : ℝ))))
        ≤ ENNReal.ofReal (Real.exp (-((A + 2) * p))) +
          (2 * ENNReal.ofReal (Real.exp (-((A + 2) * p))) +
            2 * ENNReal.ofReal (Real.exp (-((A + 2) * p)))) := by gcongr
      _ = ENNReal.ofReal (5 * Real.exp (-((A + 2) * p))) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
      _ ≤ ENNReal.ofReal (Real.exp (-(A * p))) := ENNReal.ofReal_le_ofReal h5

end CoulombCutoff
