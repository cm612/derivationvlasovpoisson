module

public import ChaosF.Section7.Proofs.ArrTubeSlow
public import ChaosF.Section7.Proofs.ArrTubeFastTransfer
public import ChaosF.Section7.Proofs.ArrTubeModerate
public import ChaosF.Section7.Proofs.ArrTubeMass
public import ChaosF.Section7.Proofs.ArrTubeWindow
public import ChaosF.Section7.Proofs.ArrTubeCode
public import ChaosF.Section7.Proofs.ArrTubeSetup

/-! # Uniform measurable covers for a single path-window code -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical
open scoped ENNReal

noncomputable def arr_tube_vol (N : ℕ) (y u : ℝ) :=
  if y ≤ scTau N then scTau N*y^2*min 1 (u^4) else y^3

theorem arr_tube_vol_nonneg {N : ℕ} {y : ℝ} (hy : 0 ≤ y) (u : ℝ) :
    0 ≤ arr_tube_vol N y u := by
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold arr_tube_vol
  split <;> positivity

theorem arr_tube_vol_large {N : ℕ} {y u : ℝ} (hy : 0 ≤ y) (hu : 1/2 ≤ u) :
    scTau N*y^2 + y^3 ≤ 32*arr_tube_vol N y u := by
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold arr_tube_vol
  split
  next h =>
    have hm : (1:ℝ)/16 ≤ min 1 (u^4) :=
      le_min (by norm_num) ((by norm_num : (1:ℝ)/16 ≤ (1/2:ℝ)^4).trans (by gcongr))
    linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg hτ (sq_nonneg y)),
      mul_le_mul_of_nonneg_right h (sq_nonneg y)]
  next h =>
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg y),
      show 0 ≤ y^3 by positivity]

theorem arr_tube_cover (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ y u : ℝ, scRf N ≤ y → y / scTau N ≤ u →
      ∀ g : arr_Code, ∃ U : Set Phase, MeasurableSet U ∧
        RepulsiveChaos.markLaw F.E.f s U ≤
          ENNReal.ofReal (C * logScale N ^ 2 * arr_tube_vol N y u) ∧
        ∀ W : arr_Window, W.Valid F N → W.Code F.E N s g →
          ∀ z, arr_Window.Bounded N z → ∀ v, (v ≤ u ∨ 1 ≤ u) → W.Hit F.E s y v z → z ∈ U := by
  obtain ⟨A,hA,n,hmass⟩ := arr_tube_mass P Bs T pad Cf cf
  obtain ⟨n',hsetup⟩ := arr_window_setup P Bs T pad Cf cf
  let B := 32*375*coarseMassK Cf cf*(1+Cf*T)
  refine ⟨max (64*A) B,lt_of_lt_of_le (by positivity) (le_max_left _ _),n+n',?_⟩
  intro F N s hN h y u hy hu g
  have H := hsetup N (by omega) F s h
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hy₀ : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hn _) hy
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hu₀ := (div_pos hy₀ hτ).trans_le hu
  have hvol := arr_tube_vol_nonneg (N:=N) hy₀.le u
  have hL : 1 ≤ logScale N^2 := one_le_pow₀ (st_logScale_one h.two)
  by_cases he : ∃ W : arr_Window, W.Valid F N ∧ W.Code F.E N s g
  swap
  · exact ⟨∅,MeasurableSet.empty,by simp,fun W hv hw => (he ⟨W,hv,hw⟩).elim⟩
  obtain ⟨W',hv',hg'⟩ := he
  by_cases hs : u < 1/2
  · have hyt : 2*y ≤ scTau N := by
      linarith only [(div_le_iff₀ hτ).mp hu,mul_le_mul_of_nonneg_right hs.le hτ.le]
    obtain ⟨U,hU,hsub,hb⟩ := hmass F N s (by omega) h (2*y) (2*u)
      (by positivity) hyt (by rw [mul_div_assoc]; gcongr) (by linarith)
    refine ⟨{z | (W'.w,z) ∈ U},hU.preimage (measurable_const.prodMk measurable_id),
      (hb W'.w).trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left (64*A) B) (sq_nonneg _)) hvol)
      unfold arr_tube_vol
      rw [if_pos (show y ≤ scTau N by linarith),
        min_eq_right (pow_le_one₀ (show 0 ≤ 2*u by positivity) (by linarith)),
        min_eq_right (pow_le_one₀ hu₀.le (by linarith))]
      exact le_of_eq (by ring)
    · intro W hv hg z hz v hvu hit
      obtain ⟨t,ht,hx,hv₀⟩ := hit
      have hvu' : v ≤ u := hvu.resolve_right (by linarith)
      exact hsub _ _ (arr_tube_slow_transfer H hv hy hu (by linarith) hg hg' hz
        ⟨t,ht,hx,hv₀.trans hvu'⟩)
  have hC := h.env.data.C_pos
  have hT := h.env.data.T_pos
  have hK := coarseMassK_nonneg Cf cf hC.le
  have hc : 1 ≤ 1+Cf*F.E.T := by linarith [mul_pos hC hT]
  obtain ⟨U,hU,hb,hsub⟩ := arr_tube_window h.env (H.in_time h.mem)
    (H.in_time ⟨hv'.1,hv'.2.1.trans hv'.2.2.1⟩)
    (H.in_time ⟨hv'.1.trans hv'.2.1,hv'.2.2.1⟩)
    hv'.2.1 hy₀ (le_mul_of_one_le_right (by positivity) hL) W'.w hv'.2.2.2
  refine ⟨U,hU,hb.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right (64*A) B) (sq_nonneg _)) hvol)
    refine (mul_le_mul_of_nonneg_left (arr_tube_vol_large hy₀.le (le_of_not_gt hs))
      (by positivity)).trans_eq ?_
    dsimp [B]
    rw [h.time]
    ring
  intro W hv hg z hz v _ hit
  apply hsub z (hz.2.trans (le_mul_of_one_le_left (sq_nonneg _) hc))
  rcases hg with ⟨he,hf,hl,hr⟩|⟨he,hf,hl⟩ <;>
    rcases hg' with ⟨he',hf',hl',hr'⟩|⟨he',hf',hl'⟩
  · exact arr_tube_moderate_transfer H hv hv' hy hf hf' hl hl' hr hr' hz hit
  · simp [he] at he'
  · simp [he] at he'
  · exact arr_tube_fast_transfer H hv hv' hy hf hf' hl hl' hz hit

end ChaosF.Proofs
