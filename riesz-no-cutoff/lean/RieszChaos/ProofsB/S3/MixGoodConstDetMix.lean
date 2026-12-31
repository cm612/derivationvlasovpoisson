module

public import RieszChaos.ProofsB.S3.MixGoodRowGoodAt

/-!
# Arbitrary-multiplier deterministic one-row assembly

The accepted deterministic `eq:good` implication is restated with an arbitrary
fixed positive multiplier `lam` on `predictionTarget` on every input and output
bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

set_option maxHeartbeats 600000 in
lemma mix_predictionRowGoodAt_of_bounds_scale {lam : ℝ} (hlam : 0 < lam) {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T f)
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
      (lam * predictionTarget row N j) / 16)
    (h9 : CE * (signH row N) ^ 2 / ((N : ℝ) ^ 2 * lval) ≤
      (lam * predictionTarget row N j) / 16)
    (h10 : 2 * ((signH row N / lval) *
        ((1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ))))) ≤
      (lam * predictionTarget row N j) / 8)
    (hHfull : predictionHSum row N lval flow.Φ s i i i Z ≤
      (lam * predictionTarget row N j) / 2)
    (hFmesh : ∀ m : Fin (N ^ 2 + 1),
      (signH row N / lval) *
        ‖predictionForceProcess α T χ f row flow s N lval i i i
          (((m : ℕ) : ℝ) * signH row N / ((N ^ 2 : ℕ) : ℝ)) Z‖ ≤
        (lam * predictionTarget row N j) / 8)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) :
    predictionHSum row N lval flow.Φ s i j₁ j₂ Z +
        (signH row N / lval) *
          ‖predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z‖ ≤
      lam * predictionTarget row N j := by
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
    exact mix_predictionForceIntegrand_norm_le row hrow hN hs hr i Z
      hl hCQ hCE0 hQb hCE
  have hGint : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) (signH row N) →
      b ∈ Set.Icc (0 : ℝ) (signH row N) →
      IntervalIntegrable G volume a b := by
    intro a b ha hb
    exact mix_predictionForceIntegrand_intervalIntegrable hα hflat hχ row hrow hN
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
      (lam * predictionTarget row N j) / 8 := by
    have hsplit : (signH row N / lval) * (Cb * (signH row N / (M : ℝ))) =
        (signH row N / lval) *
          ((CQ * lval ^ (-2 : ℝ) + CE) * (signH row N / (N : ℝ) ^ 2)) := by
      dsimp [Cb]
      rw [hMcast]
    have heq := mesh_error_eq (h := signH row N) (l := lval) (CQ := CQ) (CE := CE)
      hN hl (by positivity)
    rw [hsplit]
    have h8' : CQ * (signH row N) ^ 2 / ((N : ℝ) ^ 2 * lval ^ 3) ≤
        (lam * predictionTarget row N j) / 16 := h8
    have h9' : CE * (signH row N) ^ 2 / ((N : ℝ) ^ 2 * lval) ≤
        (lam * predictionTarget row N j) / 16 := h9
    rw [heq]
    linarith
  -- bound at the mesh point
  have hFmesh_m : (signH row N / lval) *
      ‖predictionForceProcess α T χ f row flow s N lval i i i um Z‖ ≤
      (lam * predictionTarget row N j) / 8 := by
    dsimp [um, M]
    exact hFmesh m
  -- bound for the full force process at u
  have hF_full : (signH row N / lval) *
      ‖predictionForceProcess α T χ f row flow s N lval i i i u Z‖ ≤
      (lam * predictionTarget row N j) / 4 := by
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
      (lam * predictionTarget row N j) / 2 := by
    exact le_trans (predictionHSum_le_full row N lval flow.Φ s i j₁ j₂ Z hN hl)
      hHfull
  -- omitted force
  have hA_bound : ∀ l : Fin N,
      ‖predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z l)‖ ≤
        (1 / (N : ℝ)) * (Ccap * lval ^ (-1 + (row.d : ℝ))) := by
    intro l
    exact predictionForcePair_norm_le hχ row hN lval flow hflat.hT hs hu hrow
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
  have hFsub := mix_predictionForceProcess_sub_full_eq (flow := flow) hα hflat hχ row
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
      3 * (lam * predictionTarget row N j) / 8 := by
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
      lam * predictionTarget row N j := by
    have hTpos : 0 < (lam * predictionTarget row N j) := mul_pos hlam (predictionTarget_pos_of_row row N j hN)
    linarith
  exact hfinal

end RieszChaos.ProofsB
