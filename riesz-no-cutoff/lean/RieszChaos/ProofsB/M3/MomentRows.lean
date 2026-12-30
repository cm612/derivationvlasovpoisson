module

public import RieszChaos.ProofsB.M3.MomentBounds
public import RieszChaos.ProofsB.M3.RowMass
public import RieszChaos.ProofsB.M3.RowSquare
public import RieszChaos.ProofsB.M3.Weighted
public import RieszChaos.ProofsB.M3.WeightedAbsorb
public import RieszChaos.ProofsB.M3.DriftZero

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option maxHeartbeats 450000 in
theorem mthree_moment_rows {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc) {α T C : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    (hC : 0 ≤ C) {η : ℝ} (hη : 0 < η) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ s ∈ Icc (0 : ℝ) T,
      let a := sc z
      mthree_moment_bounds (vlasovMeasure f s) α
        (mthree_moment_envelope α C (a.r N) (a.h N) Φ s) a N (Q * (N : ℝ) ^ η) := by
  obtain ⟨θ, hθ, hθ1, habs⟩ := mthree_weighted_absorb scData hη
  obtain ⟨L, hL, hmass⟩ := mthree_grad_l1 hf hα hχ hΦ hC
  obtain ⟨G, hG, S, hS, hsq⟩ := mthree_grad_l2 hf hα hχ hΦ hC
  obtain ⟨W, hW, B, hB, hweight⟩ := mthree_weighted hf hα hα2 hθ hθ1 hχ hΦ
  let H := min 1 (min G W)
  have hH : 0 < H := lt_min zero_lt_one (lt_min hG hW)
  obtain ⟨Ch, _, hh⟩ := scData.h_little
  have hlim : Tendsto (fun N : ℕ => Ch * (N : ℝ) ^ (-scData.delta)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop scData.delta_pos).comp tendsto_natCast_atTop_atTop))
  have he : ∀ᶠ N : ℕ in atTop, Ch * (N : ℝ) ^ (-scData.delta) < H :=
    hlim.eventually (gt_mem_nhds hH)
  let Q := L + S + C * B
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [habs, hh, he, scData.positive_lengths, scData.r_le_h, eventually_ge_atTop 1] with
    N hNabs hNh hNe hNp hNrh hN1
  intro z hz s hs
  let a := sc z
  let r := a.r N
  let h := a.h N
  let P := (N : ℝ) ^ η
  have hP : 1 ≤ P := Real.one_le_rpow (by exact_mod_cast hN1) hη.le
  have hQp : Q ≤ Q * P := le_mul_of_one_le_right hQ hP
  have hCB : 0 ≤ C * B := mul_nonneg hC hB
  have hLq : L ≤ Q * P := (show L ≤ Q by dsimp [Q]; linarith).trans hQp
  have hSq : S ≤ Q * P := (show S ≤ Q by dsimp [Q]; linarith).trans hQp
  have hBq : C * B ≤ Q := by dsimp [Q]; linarith
  have hr : 0 < r := (hNp z hz).1
  have hrh : r ≤ h := hNrh z hz
  have hhpos := hr.trans_le hrh
  have hhH : h ≤ H := (by simpa using hNh z hz : h ≤ Ch * (N : ℝ) ^ (-scData.delta)).trans hNe.le
  have hrows (i : Phase) :
      (∫⁻ j, ENNReal.ofReal (mthree_moment_envelope α C r h Φ s i j) ∂vlasovMeasure f s) ≤
        ENNReal.ofReal (Q * P * midD a N) := by
    refine (hmass a.d (hd z hz) r h s hr hrh (hhH.trans (min_le_left _ _)) hs i).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc L]
    change L * midD a N ≤ Q * P * midD a N
    exact mul_le_mul_of_nonneg_right hLq (by unfold midD; positivity)
  refine ⟨hrows, ?_, ?_, ?_⟩
  · intro j
    simpa only [mthree_moment_envelope, fun i u => mthree_grad_bound_symm α C r Φ s j i u]
      using hrows j
  · intro i
    refine (hsq a.d (scData.d_nonneg z hz) (hd z hz) r h s hr hrh
      (hhH.trans ((min_le_right _ _).trans (min_le_left G W))) hs i).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hsquare (x : ℝ) (hx : 0 ≤ x) (e : ℝ) :
        (x ^ e) ^ (2 : ℕ) = x ^ (e * 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
    have hGsq : (midG a N) ^ 2 = h ^ 3 * r ^ (2 * (-1 + a.d)) := by
      change (h ^ ((3 : ℝ) / 2) * r ^ (-1 + a.d)) ^ (2 : ℕ) = _
      rw [mul_pow, hsquare h hhpos.le, hsquare r hr.le]
      rw [show (3 : ℝ) / 2 * 2 = 3 by norm_num, Real.rpow_ofNat, mul_comm (-1 + a.d)]
    change S ^ 2 * h ^ 3 * r ^ (2 * (-1 + a.d)) ≤ (Q * P * midG a N) ^ 2
    rw [mul_assoc, ← hGsq, ← mul_pow]
    have hGn : 0 ≤ midG a N := by unfold midG; positivity
    exact pow_le_pow_left₀ (mul_nonneg hS hGn) (mul_le_mul_of_nonneg_right hSq hGn) 2
  · intro i ζ
    refine (hweight C a.d r h s hC (scData.d_nonneg z hz) (hd z hz) hr hrh
      (hhH.trans ((min_le_right _ _).trans (min_le_right G W))) hs i ζ).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hpow : r ^ (a.d - θ) = r ^ a.d * r ^ (-θ) := Real.rpow_add hr _ _
    rw [hpow]
    calc
      _ = (C * B) * r ^ (-θ) * r ^ a.d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hBq (hNabs z hz) (by positivity) hQ) (by positivity)

end RieszChaos.ProofsB
