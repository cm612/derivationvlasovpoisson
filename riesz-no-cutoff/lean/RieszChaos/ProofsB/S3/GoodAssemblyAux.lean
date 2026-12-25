module

public import RieszChaos.ProofsB.S3.GoodDeterministic

/-!
# Auxiliary estimates for the S3 good-event assembly

Scale reduction of the S1 pointwise bound (`predictionQ_norm_le_l2`),
the arithmetic decomposition of the vector Bernstein deviation
(`row_F_dev_bound`), the deterministic row assembly
(`predictionRowGoodAt_of_bounds`), and elementary phase-difference
lemmas.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

lemma predictionQ_norm_le_l2 {α : ℝ} {χ : ℝ → ℝ} (hα : IsRieszExponent α)
    (hα2 : α ≤ 2) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval C : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (hC : 0 ≤ C)
    (hq : ∀ Y W : Pos,
      ‖predictionQ α χ row N lval Y W‖ ≤
        C * (predictionRadius row N lval W + ‖Y‖) ^ (-α)) :
    ∀ Y W : Pos, ‖predictionQ α χ row N lval Y W‖ ≤ C * lval ^ (-2 : ℝ) := by
  intro Y W
  have hbase : lval ≤ predictionRadius row N lval W + ‖Y‖ := by
    have := predictionRadius_ge_lval_of_row row hrow hN hl hlh W
    have hy : 0 ≤ ‖Y‖ := norm_nonneg Y
    linarith
  have hαpos : 0 < α := hα.pos
  have h1 : (predictionRadius row N lval W + ‖Y‖) ^ (-α) ≤ lval ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hl hbase (by linarith)
  have hl1 : lval ≤ 1 := le_trans hlh (signH_le_one (row := row) hrow hN)
  have h2 : lval ^ (-α) ≤ lval ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith)
  calc ‖predictionQ α χ row N lval Y W‖
      ≤ C * (predictionRadius row N lval W + ‖Y‖) ^ (-α) := hq Y W
    _ ≤ C * lval ^ (-α) := mul_le_mul_of_nonneg_left h1 hC
    _ ≤ C * lval ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left h2 hC

lemma rpow_neg_two_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  simpa [Real.rpow_natCast] using Real.rpow_neg hx.le (2 : ℝ)

lemma mesh_error_eq {h l CQ CE : ℝ} {N : ℕ} (hN : 1 ≤ N) (hl : 0 < l)
    (hMcast : (N : ℝ) ^ 2 ≠ 0) :
    (h / l) * ((CQ * l ^ (-2 : ℝ) + CE) * (h / (N : ℝ) ^ 2)) =
      CQ * h ^ 2 / ((N : ℝ) ^ 2 * l ^ 3) +
        CE * h ^ 2 / ((N : ℝ) ^ 2 * l) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [rpow_neg_two_eq hl]
  field_simp [hl.ne', hNpos.ne']

lemma sqrt_three_le : Real.sqrt 3 ≤ 7 / 4 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

lemma row_F_dev_bound (row : ScalesRow) (N : ℕ) (j : Fin 2) (hN : 1 ≤ N)
    {C2 Ccap : ℝ} (hC2 : 0 ≤ C2) (hCcap : 0 ≤ Ccap)
    (h4 : (Real.sqrt 3 * Real.sqrt (8 * C2)) *
        lengthScale (3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 -
          (predEta + predDelta) / 2) N ≤ predictionTarget row N j / 32)
    (h5 : (signH row N / predictionRadii row N j) *
        (2 / 3 * (2 * (1 / (N : ℝ)) *
          (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ)))) *
          (N : ℝ) ^ predDelta) ≤ predictionTarget row N j / 32)
    (h11 : (signH row N / predictionRadii row N j) *
        ((1 / (N : ℝ)) * (N : ℝ) ^ predDelta) ≤
        predictionTarget row N j / 2048) :
    (signH row N / predictionRadii row N j) *
        (Real.sqrt 3 * (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) *
            (4 * (((1 / (N : ℝ)) ^ 2) *
              (C2 * (N : ℝ) ^ predEta * signH row N))) *
            ((N : ℝ) ^ predDelta))) +
          2 / 3 * (2 * ((1 / (N : ℝ)) *
              (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ)))) +
            (1 / (N : ℝ))) * ((N : ℝ) ^ predDelta))) ≤
        3 * predictionTarget row N j / 32 := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  let H : ℝ := signH row N
  let L : ℝ := predictionRadii row N j
  let T : ℝ := predictionTarget row N j
  let t : ℝ := (N : ℝ) ^ predDelta
  let B : ℝ := 2 * (1 / (N : ℝ)) * (Ccap * L ^ (-1 + (row.d : ℝ)))
  let sqT : ℝ := Real.sqrt ((2 * ((N - 1 : ℕ) : ℝ) *
    (4 * (((1 / (N : ℝ)) ^ 2) * (C2 * (N : ℝ) ^ predEta * H)))) * t)
  have hTpos : 0 < T := predictionTarget_pos_of_row row N j hN
  have hsq : (1 / (N : ℝ)) ^ 2 = ((N : ℝ) ^ 2)⁻¹ := by
    field_simp
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN]; simp
  have hforce := force_dev1_le row hN j hC2
  have hforce' : (H / L) * (Real.sqrt 3 * sqT) ≤
      (Real.sqrt 3 * Real.sqrt (8 * C2)) *
        lengthScale (3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 -
          (predEta + predDelta) / 2) N := by
    have h := hforce
    rw [← hsq, ← hcast] at h
    simpa only [H, L, sqT, t] using h
  have hX_le : (H / L) * (Real.sqrt 3 * sqT) ≤ T / 32 := by
    have h4' : (Real.sqrt 3 * Real.sqrt (8 * C2)) *
        lengthScale (3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 -
          (predEta + predDelta) / 2) N ≤ T / 32 := by simpa [T] using h4
    exact le_trans hforce' h4'
  have hY1_le : Real.sqrt 3 * ((H / L) * (2 / 3 * B * t)) ≤
      (7 / 4) * (T / 32) := by
    have h5' : (H / L) * (2 / 3 * B * t) ≤ T / 32 := by
      simpa [H, L, B, t, T] using h5
    have hbracket_nonneg : 0 ≤ (H / L) * (2 / 3 * B * t) := by
      have hHLnn : 0 ≤ H / L := div_nonneg (signH_pos row hN).le
        (predictionRadii_pos row hN j).le
      have hBnn : 0 ≤ B := by
        dsimp [B]
        have hp : 0 ≤ L ^ (-1 + (row.d : ℝ)) :=
          Real.rpow_nonneg (predictionRadii_pos row hN j).le _
        positivity
      have ht : 0 ≤ t := Real.rpow_nonneg hNpos.le _
      positivity
    calc Real.sqrt 3 * ((H / L) * (2 / 3 * B * t))
        ≤ (7 / 4) * ((H / L) * (2 / 3 * B * t)) :=
          mul_le_mul_of_nonneg_right sqrt_three_le hbracket_nonneg
      _ ≤ (7 / 4) * (T / 32) :=
          mul_le_mul_of_nonneg_left h5' (by norm_num)
  have hY2_le : (Real.sqrt 3 * (2 / 3)) *
      ((H / L) * ((1 / (N : ℝ)) * t)) ≤ T / 1024 := by
    have h11' : (H / L) * ((1 / (N : ℝ)) * t) ≤ T / 2048 := by
      simpa [H, L, t, T] using h11
    have hbase_nonneg : 0 ≤ (H / L) * ((1 / (N : ℝ)) * t) := by
      have hHLnn : 0 ≤ H / L := div_nonneg (signH_pos row hN).le
        (predictionRadii_pos row hN j).le
      have ht : 0 ≤ t := Real.rpow_nonneg hNpos.le _
      positivity
    have hcoef : Real.sqrt 3 * (2 / 3) ≤ 2 := by
      nlinarith [sqrt_three_le, Real.sqrt_nonneg 3]
    calc (Real.sqrt 3 * (2 / 3)) * ((H / L) * ((1 / (N : ℝ)) * t))
        ≤ 2 * ((H / L) * ((1 / (N : ℝ)) * t)) :=
          mul_le_mul_of_nonneg_right hcoef hbase_nonneg
      _ ≤ 2 * (T / 2048) := mul_le_mul_of_nonneg_left h11' (by norm_num)
      _ = T / 1024 := by ring
  have hdecomp : (H / L) *
        (Real.sqrt 3 * (sqT +
          2 / 3 * (B + 1 / (N : ℝ)) * t)) =
      (H / L) * (Real.sqrt 3 * sqT) +
        Real.sqrt 3 * ((H / L) * (2 / 3 * B * t)) +
        (Real.sqrt 3 * (2 / 3)) * ((H / L) * ((1 / (N : ℝ)) * t)) := by
    ring
  have hfinal : (H / L) *
        (Real.sqrt 3 * (sqT +
          2 / 3 * (B + 1 / (N : ℝ)) * t)) ≤ 3 * T / 32 := by
    rw [hdecomp]
    have h7 : (7 / 4) * (T / 32) = 7 * T / 128 := by ring
    have h2' : T / 1024 = T / 1024 := rfl
    linarith [hX_le, hY1_le, hY2_le, hTpos]
  have hsqrt_eq : Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) *
        (4 * (((1 / (N : ℝ)) ^ 2) * (C2 * (N : ℝ) ^ predEta * signH row N))) *
        ((N : ℝ) ^ predDelta))) = sqT := by
    dsimp [sqT]
    congr 1
    ring
  have hinner_eq : 2 / 3 * (2 * ((1 / (N : ℝ)) *
        (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ)))) +
        (1 / (N : ℝ))) * ((N : ℝ) ^ predDelta) =
      2 / 3 * (B + 1 / (N : ℝ)) * t := by
    dsimp [B, t]
    ring
  rw [hsqrt_eq, hinner_eq]
  change (H / L) * (Real.sqrt 3 * (sqT + 2 / 3 * (B + 1 / (N : ℝ)) * t)) ≤
    3 * T / 32
  exact hfinal

set_option maxHeartbeats 600000 in
/-- Deterministic assembly of one row of `eq:good`: if the full row sum,
the full-row force process on the mesh of size `N^2`, and the omitted
difference are bounded as in the construction, then the `eq:good`
inequality holds after omitting up to two labels. -/
lemma predictionRowGoodAt_of_bounds {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (j : Fin 2) (i j₁ j₂ : Fin N) (Z : Config N)
    {lval CQ Ccap CE : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (hCQ : 0 ≤ CQ) (hCcap : 0 ≤ Ccap) (hCE0 : 0 ≤ CE)
    (hQb : ∀ Y W : Pos,
      ‖predictionQ α χ row N lval Y W‖ ≤ CQ * lval ^ (-2 : ℝ))
    (hcap : ∀ z z' : Phase, ∫ r in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N lval
          (position (independentRel flow.Φ s r z z'))
          (velocity (independentRel flow.Φ s r z z'))‖ ≤
        Ccap * lval ^ (-1 + (row.d : ℝ)))
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ CE)
    (h8 : CQ * (signH row N) ^ 2 / ((N : ℝ) ^ 2 * lval ^ 3) ≤
      predictionTarget row N j / 16)
    (h9 : CE * (signH row N) ^ 2 / ((N : ℝ) ^ 2 * lval) ≤
      predictionTarget row N j / 16)
    (h10 : 2 * ((signH row N / lval) *
        ((1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ))))) ≤
      predictionTarget row N j / 8)
    (hHfull : predictionHSum row N lval flow.Φ s i i i Z ≤
      predictionTarget row N j / 2)
    (hFmesh : ∀ m : Fin (N ^ 2 + 1),
      (signH row N / lval) *
        ‖predictionForceProcess α T χ f row flow s N lval i i i
          (((m : ℕ) : ℝ) * signH row N / ((N ^ 2 : ℕ) : ℝ)) Z‖ ≤
        predictionTarget row N j / 8)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) :
    predictionHSum row N lval flow.Φ s i j₁ j₂ Z +
        (signH row N / lval) *
          ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z‖ ≤
      1 * predictionTarget row N j := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hHpos : 0 < signH row N := signH_pos row hN
  let h : ℝ := signH row N
  let M : ℕ := N ^ 2
  have hMpos : 0 < M := by
    dsimp [M]
    have hN0 : 0 < N := by omega
    positivity
  have hMcast : (M : ℝ) = (N : ℝ) ^ 2 := by
    dsimp [M]
    push_cast
    ring
  have hhlpos : 0 < h / lval := div_pos hHpos hl
  let Cb : ℝ := CQ * lval ^ (-2 : ℝ) + CE
  have hCb : 0 ≤ Cb := by
    dsimp [Cb]
    have hp : 0 ≤ lval ^ (-2 : ℝ) := Real.rpow_nonneg hl.le _
    positivity
  let G : ℝ → Pos := fun r =>
    predictionForceIntegrand α T χ f row flow s N lval i i i r Z
  have hGbound : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ‖G r‖ ≤ Cb := by
    intro r hr
    exact predictionForceIntegrand_norm_le hbase row hrow hN hs hr i Z
      hl hCQ hCE0 hQb hCE
  have hGint : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) (signH row N) →
      b ∈ Set.Icc (0 : ℝ) (signH row N) →
      IntervalIntegrable G volume a b := by
    intro a b ha hb
    exact predictionForceIntegrand_intervalIntegrable hα hbase hχ row hrow hN
      hs i Z hl hCQ hCE0 hQb hCE ha hb
  obtain ⟨m, hmesh⟩ := mesh_approx (G := G) (h := signH row N) (Cb := Cb)
    hHpos hCb hGbound hGint hMpos hu
  let um : ℝ := ((m : ℕ) : ℝ) * signH row N / (M : ℝ)
  have hum : um ∈ Set.Icc (0 : ℝ) (signH row N) :=
    mesh_point_mem hHpos hMpos m
  have hF_u_eq : predictionForceProcess α T χ f row flow s N lval i i i u Z =
      ∫ r in (0 : ℝ)..u, G r := rfl
  -- mesh error bound
  have hmesh_err : (signH row N / lval) * (Cb * (signH row N / (M : ℝ))) ≤
      predictionTarget row N j / 8 := by
    have hsplit : (signH row N / lval) * (Cb * (signH row N / (M : ℝ))) =
        (signH row N / lval) *
          ((CQ * lval ^ (-2 : ℝ) + CE) * (signH row N / (N : ℝ) ^ 2)) := by
      dsimp [Cb]
      rw [hMcast]
    have heq := mesh_error_eq (h := signH row N) (l := lval) (CQ := CQ) (CE := CE)
      hN hl (by positivity)
    rw [hsplit]
    have h8' : CQ * (signH row N) ^ 2 / ((N : ℝ) ^ 2 * lval ^ 3) ≤
        predictionTarget row N j / 16 := h8
    have h9' : CE * (signH row N) ^ 2 / ((N : ℝ) ^ 2 * lval) ≤
        predictionTarget row N j / 16 := h9
    rw [heq]
    linarith
  -- bound at the mesh point
  have hFmesh_m : (signH row N / lval) *
      ‖predictionForceProcess α T χ f row flow s N lval i i i um Z‖ ≤
      predictionTarget row N j / 8 := by
    dsimp [um, M]
    exact hFmesh m
  -- bound for the full force process at u
  have hF_full : (signH row N / lval) *
      ‖predictionForceProcess α T χ f row flow s N lval i i i u Z‖ ≤
      predictionTarget row N j / 4 := by
    have h1 : ‖predictionForceProcess α T χ f row flow s N lval i i i u Z‖ ≤
        ‖predictionForceProcess α T χ f row flow s N lval i i i um Z‖ +
          Cb * (signH row N / (M : ℝ)) := by
      rw [hF_u_eq]
      exact hmesh
    have h2 := mul_le_mul_of_nonneg_left h1 hhlpos.le
    have hsplit : (signH row N / lval) *
          (‖predictionForceProcess α T χ f row flow s N lval i i i um Z‖ +
            Cb * (signH row N / (M : ℝ))) =
        (signH row N / lval) *
            ‖predictionForceProcess α T χ f row flow s N lval i i i um Z‖ +
          (signH row N / lval) * (Cb * (signH row N / (M : ℝ))) := by ring
    rw [hsplit] at h2
    linarith
  -- omitted row sum
  have hHsum : predictionHSum row N lval flow.Φ s i j₁ j₂ Z ≤
      predictionTarget row N j / 2 := by
    exact le_trans (predictionHSum_le_full row N lval flow.Φ s i j₁ j₂ Z hN hl)
      hHfull
  -- omitted force
  have hA_bound : ∀ l : Fin N,
      ‖predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z l)‖ ≤
        (1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ))) := by
    intro l
    exact predictionForcePair_norm_le hχ row hN lval flow hbase.hT hs hu hrow
      (Z i) (Z l) (hcap (Z i) (Z l))
  let D : Finset (Fin N) := Finset.univ.erase i \ predictionOmitIndex i j₁ j₂
  have hcardD : D.card ≤ 2 := card_sdiff_omit_le_two i j₁ j₂
  have hbA_nonneg : 0 ≤ (1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ))) := by
    have hp : 0 ≤ lval ^ (-1 + (row.d : ℝ)) := Real.rpow_nonneg hl.le _
    positivity
  have hsumD : ‖∑ l ∈ D, predictionForcePair α χ row N lval flow.Φ s u
        (Z i) (Z l)‖ ≤ 2 * ((1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ)))) := by
    calc ‖∑ l ∈ D, predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z l)‖
        ≤ ∑ l ∈ D, ‖predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z l)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ l ∈ D, (1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ))) :=
          Finset.sum_le_sum fun l hl => hA_bound l
      _ = (D.card : ℝ) * ((1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ)))) := by
          have hcardR : (D.card : ℝ) ≤ 2 := by exact_mod_cast hcardD
          exact mul_le_mul_of_nonneg_right hcardR hbA_nonneg
  have hFsub := predictionForceProcess_sub_full_eq (flow := flow) hα hbase hχ row
    hrow hN hs hu lval i j₁ j₂ Z
  have hFo_eq : predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z =
      predictionForceProcess α T χ f row flow s N lval i i i u Z -
        ∑ l ∈ D, predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z l) := by
    have h1 := hFsub
    dsimp only [D] at h1 ⊢
    calc predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z
        = (predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z -
            predictionForceProcess α T χ f row flow s N lval i i i u Z) +
            predictionForceProcess α T χ f row flow s N lval i i i u Z := by abel
      _ = (-∑ l ∈ Finset.univ.erase i \ predictionOmitIndex i j₁ j₂,
              predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z l)) +
            predictionForceProcess α T χ f row flow s N lval i i i u Z := by rw [h1]
      _ = predictionForceProcess α T χ f row flow s N lval i i i u Z -
            ∑ l ∈ Finset.univ.erase i \ predictionOmitIndex i j₁ j₂,
              predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z l) := by abel
  have hF_omit : (signH row N / lval) *
      ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z‖ ≤
      3 * predictionTarget row N j / 8 := by
    have hnorm : ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z‖ ≤
        ‖predictionForceProcess α T χ f row flow s N lval i i i u Z‖ +
          2 * ((1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ)))) := by
      rw [hFo_eq]
      calc ‖predictionForceProcess α T χ f row flow s N lval i i i u Z -
              ∑ l ∈ D, predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z l)‖
          ≤ ‖predictionForceProcess α T χ f row flow s N lval i i i u Z‖ +
              ‖∑ l ∈ D, predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z l)‖ :=
            norm_sub_le _ _
        _ ≤ ‖predictionForceProcess α T χ f row flow s N lval i i i u Z‖ +
              2 * ((1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ)))) :=
            add_le_add (le_refl _) hsumD
    have h1 := mul_le_mul_of_nonneg_left hnorm hhlpos.le
    have hsplit : (signH row N / lval) *
          (‖predictionForceProcess α T χ f row flow s N lval i i i u Z‖ +
            2 * ((1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ))))) =
        (signH row N / lval) *
            ‖predictionForceProcess α T χ f row flow s N lval i i i u Z‖ +
          2 * ((signH row N / lval) *
            ((1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ))))) := by ring
    rw [hsplit] at h1
    linarith [hF_full, h10]
  have hfinal : predictionHSum row N lval flow.Φ s i j₁ j₂ Z +
      (signH row N / lval) *
        ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z‖ ≤
      1 * predictionTarget row N j := by
    have hTpos : 0 < predictionTarget row N j := predictionTarget_pos_of_row row N j hN
    linarith
  exact hfinal

lemma position_sub_phase (a b : Phase) : position (a - b) = position a - position b := by
  rfl

lemma velocity_sub_phase (a b : Phase) : velocity (a - b) = velocity a - velocity b := by
  rfl

end RieszChaos
