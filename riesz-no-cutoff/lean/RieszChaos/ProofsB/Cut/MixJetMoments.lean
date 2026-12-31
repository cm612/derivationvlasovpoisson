module

public import RieszChaos.ProofsB.Cut.MixJetSquareRows
public import RieszChaos.ProofsB.Cut.MixJetWeightedRows
public import RieszChaos.ProofsB.M3.MomentRows

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set MeasureTheory
open scoped ENNReal Topology

set_option maxHeartbeats 450000 in
theorem cut_mix_moment_rows (D : CutTrial) {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α ≤ 2)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ t ∈ profileTimeInterval D.T,
      MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t))
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - D.α) {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ s ∈ Icc (0 : ℝ) D.T,
      let a := sc z
      mthree_moment_bounds (vlasovMeasure (D.F N) s) D.α
        (mthree_moment_envelope D.α (C*(N:ℝ)^(η/2)) (a.r N) (a.h N) D.flow.Φ s) a N (Q * (N : ℝ) ^ η) := by
  obtain ⟨θ, hθ, hθ1, habs⟩ := mthree_weighted_absorb scData (half_pos hη)
  obtain ⟨L, hL, hmass⟩ := cut_mix_grad_mass D hm hpush
  obtain ⟨G, hG, S, hS, hsq⟩ := cut_mix_grad_square D hm hpush
  obtain ⟨W, hW, B, hB, hweight⟩ := cut_mix_grad_weighted D hm hα2 hθ hθ1 hpush
  let H := min 1 (min G W)
  have hH : 0 < H := lt_min zero_lt_one (lt_min hG hW)
  obtain ⟨Ch, _, hh⟩ := scData.h_little
  have hlim : Tendsto (fun N : ℕ => Ch * (N : ℝ) ^ (-scData.delta)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop scData.delta_pos).comp tendsto_natCast_atTop_atTop))
  have he : ∀ᶠ N : ℕ in atTop, Ch * (N : ℝ) ^ (-scData.delta) < H :=
    hlim.eventually (gt_mem_nhds hH)
  let Q := L*C + S*C + C*B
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
  let P₀ := (N:ℝ)^(η/2)
  have hP₀ : 1 ≤ P₀ := Real.one_le_rpow (by exact_mod_cast hN1) (by positivity)
  have hP₀P : P₀ ≤ P := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
  have hPower : P₀*P₀ = P := by
    unfold P₀ P
    rw [← Real.rpow_add (by exact_mod_cast (show 0 < N by omega))]
    congr 1
    ring
  have hLq : L*C*P₀ ≤ Q*P := mul_le_mul (by dsimp [Q]; nlinarith) hP₀P (by positivity) hQ
  have hSq : S*C*P₀ ≤ Q*P := mul_le_mul (by dsimp [Q]; nlinarith) hP₀P (by positivity) hQ
  have hBq : C*B ≤ Q := by dsimp [Q]; nlinarith
  have hr : 0 < r := (hNp z hz).1
  have hrh : r ≤ h := hNrh z hz
  have hhpos := hr.trans_le hrh
  have hhH : h ≤ H := (by simpa using hNh z hz : h ≤ Ch * (N : ℝ) ^ (-scData.delta)).trans hNe.le
  have hrows (i : Phase) :
      (∫⁻ j, ENNReal.ofReal (mthree_moment_envelope D.α (C*(N:ℝ)^(η/2)) r h D.flow.Φ s i j) ∂vlasovMeasure (D.F N) s) ≤
        ENNReal.ofReal (Q * P * midD a N) := by
    refine (hmass N hN1 (C*P₀) a.d r h s (by positivity) (hd z hz) hr hrh (hhH.trans (min_le_left _ _)) hs i).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change L * (C*P₀) * h^2*r^a.d ≤ Q * P * midD a N
    rw [show L * (C*P₀) * h^2*r^a.d = (L*C*P₀)*midD a N by unfold midD; ring]
    exact mul_le_mul_of_nonneg_right hLq (by unfold midD; positivity)
  refine ⟨hrows, ?_, ?_, ?_⟩
  · intro j
    simpa only [mthree_moment_envelope, fun i u => mthree_grad_bound_symm D.α (C*(N:ℝ)^(η/2)) r D.flow.Φ s j i u]
      using hrows j
  · intro i
    refine (hsq N hN1 (C*P₀) (by positivity) a.d (scData.d_nonneg z hz) (hd z hz) r h s hr hrh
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
    change (S*(C*P₀)) ^ 2 * h ^ 3 * r ^ (2 * (-1 + a.d)) ≤ (Q * P * midG a N) ^ 2
    rw [mul_assoc, ← hGsq, ← mul_pow,← mul_assoc S C P₀]
    have hGn : 0 ≤ midG a N := by unfold midG; positivity
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) hGn) (mul_le_mul_of_nonneg_right hSq hGn) 2
  · intro i ζ
    refine (hweight N hN1 (C*P₀) a.d r h s (by positivity) (scData.d_nonneg z hz) (hd z hz) hr hrh
      (hhH.trans ((min_le_right _ _).trans (min_le_right G W))) hs i ζ).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hpow : r ^ (a.d - θ) = r ^ a.d * r ^ (-θ) := Real.rpow_add hr _ _
    rw [hpow]
    calc
      _ = (C * B) * P₀ * r ^ (-θ) * r ^ a.d := by ring
      _ ≤ (C*B)*P₀*P₀*r^a.d := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hNabs z hz) (by positivity)) (by positivity)
      _ = (C*B)*P*r^a.d := by rw [mul_assoc (C*B),hPower]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBq (by positivity))
        (by positivity)

end RieszChaos.ProofsB
