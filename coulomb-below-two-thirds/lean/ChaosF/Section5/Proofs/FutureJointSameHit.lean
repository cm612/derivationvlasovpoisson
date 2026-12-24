module
public import ChaosF.Section5.Proofs.FutureJointSame

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S3

/-- Genuine same-pair visits in opposite intervals are covered by the
joint kernel in both future-dwell regimes. Only a past relative
speed bound is needed. -/
theorem future_joint_same_hit {E : Env} {pad Cf cf t₀ h τ y r u a b : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad)
    (hh : 0<h) (hh1 : h≤1) (hτ : h≤τ)
    (hW : ∀ w∈Icc (-(2*h)) (2*τ),t₀+w∈paddedWindow E.T pad)
    (hsm : max 1 Cf*(2*h+2*τ)≤1/21)
    (hy : 0<y) (hr : 0<r) (hu : 0<u) (hyu : y≤h*u) (hru : r≤2*u)
    (ha : a∈Icc 0 h) (hb : b∈Icc 0 τ)
    (k x : Phase)
    (hPastX : ‖(ref E.φ t₀ (-a) x).1-(ref E.φ t₀ (-a) k).1‖≤y)
    (hPastV : ‖(ref E.φ t₀ (-a) x).2-(ref E.φ t₀ (-a) k).2‖≤u)
    (hFutureX : ‖(ref E.φ t₀ b x).1-(ref E.φ t₀ b k).1‖≤r) :
    futureJointSameKernel E t₀ h τ y r u k x=1 := by
  have hyu' : y≤u := hyu.trans (mul_le_of_le_one_left hu.le hh1)
  have hroom : a+y/(4*u)≤2*h := by
    have he : y/(4*u)≤h := (div_le_iff₀ (by positivity : 0<4*u)).mpr (by nlinarith [hyu,mul_nonneg hh.le hu.le])
    linarith [ha.2]
  have hτ0 : 0≤τ := hh.le.trans hτ
  by_cases hlong : r/(8*u)≤τ
  · unfold futureJointSameKernel
    rw [if_pos hlong]
    have ha' : -a∈Icc (-(2*h)) (2*τ) := ⟨by linarith [ha.2],by linarith [ha.1]⟩
    have hb' : b∈Icc (-(2*h)) (2*τ) := ⟨by linarith [hb.1],by linarith [hb.2]⟩
    have hsmall : max 1 Cf*|b-(-a)|≤1/21 := by
      apply le_trans (mul_le_mul_of_nonneg_left _ (zero_le_one.trans (le_max_left _ _))) hsm
      rw [abs_of_nonneg (by linarith [ha.1,hb.1] : 0≤b-(-a))]
      linarith [ha.2,hb.2]
    obtain ⟨_,hvel⟩ := future_relative_drift hE ht₀ (fun w hw=>hW w (uIcc_subset_Icc ha' hb' hw)) hsmall x k y u hy.le hu.le hPastX hPastV
    rw [max_eq_right hyu'] at hvel
    have hFutureV : ‖(ref E.φ t₀ b x).2-(ref E.φ t₀ b k).2‖≤2*u := by
      exact hvel.trans (by nlinarith [mul_le_mul_of_nonneg_left hsmall hu.le])
    have hUb : b+r/(4*(2*u))≤2*τ := by
      rw [show 4*(2*u)=8*u by ring]; linarith [hb.2]
    have h := future_joint_hit hE ht₀ (by positivity : 0≤2*h) (by positivity : 0≤2*τ) hW hsm
      k k x y r u (2*u) a b hy hr hu (by positivity) hyu' hru ha.1 hb.1 hroom hUb hPastX hPastV hFutureX hFutureV
    unfold futureJointKernel
    exact if_pos h
  · unfold futureJointSameKernel
    rw [if_neg hlong]
    have hsm' : max 1 Cf*(2*h)≤1/21 := (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans (le_max_left _ _))).trans hsm
    have hw' (w : ℝ) (hw : w∈Icc (-(2*h)) (2*h)) : t₀+w∈paddedWindow E.T pad :=
      hW w ⟨hw.1,by linarith [hw.2]⟩
    exact future_one_hit hE ht₀ (by positivity) hw' hsm' hy hu hyu' ha.1 hroom true true k x
      (by simpa [norm_sub_rev] using hPastX) (by simpa [norm_sub_rev] using hPastV)
end ChaosF.Proofs
