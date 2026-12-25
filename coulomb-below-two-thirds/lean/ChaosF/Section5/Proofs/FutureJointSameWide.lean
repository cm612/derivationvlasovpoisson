module
public import ChaosF.Section5.Proofs.FutureJointSameHit

@[expose] public section
namespace ChaosF.Proofs
open Set ChaosF.S3

/-- The slow same-pair case needs no bound r≤2u; when the future
dwell fits, τ≤1/4 ensures that bound automatically. -/
theorem future_joint_same_hit_wide {E : Env} {pad Cf cf t₀ h τ y r u a b : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad)
    (hh : 0<h) (hh1 : h≤1) (hτ : h≤τ) (hτ1 : τ≤1/4)
    (hW : ∀ w∈Icc (-(2*h)) (2*τ),t₀+w∈paddedWindow E.T pad)
    (hsm : max 1 Cf*(2*h+2*τ)≤1/21)
    (hy : 0<y) (hr : 0<r) (hu : 0<u) (hyu : y≤h*u)
    (ha : a∈Icc 0 h) (hb : b∈Icc 0 τ)
    (k x : Phase)
    (hPastX : ‖(ref E.φ t₀ (-a) x).1-(ref E.φ t₀ (-a) k).1‖≤y)
    (hPastV : ‖(ref E.φ t₀ (-a) x).2-(ref E.φ t₀ (-a) k).2‖≤u)
    (hFutureX : ‖(ref E.φ t₀ b x).1-(ref E.φ t₀ b k).1‖≤r) :
    futureJointSameKernel E t₀ h τ y r u k x=1 := by
  by_cases hlong : r/(8*u)≤τ
  · have hru : r≤2*u := by
      have h := (div_le_iff₀ (by positivity : 0<8*u)).mp hlong
      nlinarith only [h,mul_le_mul_of_nonneg_right hτ1 hu.le]
    exact future_joint_same_hit hE ht₀ hh hh1 hτ hW hsm hy hr hu hyu hru ha hb k x hPastX hPastV hFutureX
  · unfold futureJointSameKernel
    rw [if_neg hlong]
    have hyu' : y≤u := hyu.trans (mul_le_of_le_one_left hu.le hh1)
    have hroom : a+y/(4*u)≤2*h := by
      have he : y/(4*u)≤h := (div_le_iff₀ (by positivity : 0<4*u)).mpr (by nlinarith [hyu,mul_nonneg hh.le hu.le])
      linarith [ha.2]
    have hsm' : max 1 Cf*(2*h)≤1/21 := (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans (le_max_left _ _))).trans hsm
    have hw' (w : ℝ) (hw : w∈Icc (-(2*h)) (2*h)) : t₀+w∈paddedWindow E.T pad :=
      hW w ⟨hw.1,by linarith [hw.2]⟩
    exact future_one_hit hE ht₀ (by positivity) hw' hsm' hy hu hyu' ha.1 hroom true true k x
      (by simpa [norm_sub_rev] using hPastX) (by simpa [norm_sub_rev] using hPastV)
end ChaosF.Proofs
