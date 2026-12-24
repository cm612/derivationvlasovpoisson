module
public import ChaosF.Section5.Proofs.FutureJointTest

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3
open scoped ENNReal

/-- A pair of genuine encounters implies the double occupation threshold
for the padded past/future test. The same argument allows the two
position centres to be the same mark or different marks. -/
theorem future_joint_hit {E : Env} {pad Cf cf t₀ H U : ℝ} (hE : E.Good pad Cf cf)
    (ht₀ : t₀∈paddedWindow E.T pad) (hH : 0≤H) (hU : 0≤U)
    (hW : ∀ w∈Icc (-H) U,t₀+w∈paddedWindow E.T pad)
    (hsm : max 1 Cf*(H+U)≤1/21)
    (k i x : Phase) (y r u V a b : ℝ) (hy : 0<y) (hr : 0<r) (hu : 0<u) (hV : 0<V)
    (hyu : y≤u) (hrV : r≤V) (ha : 0≤a) (hb : 0≤b)
    (hHa : a+y/(4*u)≤H) (hUb : b+r/(4*V)≤U)
    (hPastX : ‖(ref E.φ t₀ (-a) x).1-(ref E.φ t₀ (-a) k).1‖≤y)
    (hPastV : ‖(ref E.φ t₀ (-a) x).2-(ref E.φ t₀ (-a) k).2‖≤u)
    (hFutureX : ‖(ref E.φ t₀ b x).1-(ref E.φ t₀ b i).1‖≤r)
    (hFutureV : ‖(ref E.φ t₀ b x).2-(ref E.φ t₀ b i).2‖≤V) :
    y/(4*u)*(r/(4*V))≤∫ t in Ioc 0 H,∫ s in Ioc 0 U,
      futureJointIndicator E t₀ H U y r u k i (x,t,s) := by
  have hK : 0≤max 1 Cf := zero_le_one.trans (le_max_left _ _)
  have hsmall (t s : ℝ) (ht : t∈Icc (-H) U) (hs : s∈Icc (-H) U) :
      max 1 Cf*|s-t|≤1/21 := by
    have hh : |s-t|≤H+U := abs_le.mpr ⟨by linarith [ht.1,ht.2,hs.1,hs.2],by linarith [ht.1,ht.2,hs.1,hs.2]⟩
    exact (mul_le_mul_of_nonneg_left hh hK).trans hsm
  have hwindow (t s : ℝ) (ht : t∈Icc (-H) U) (hs : s∈Icc (-H) U) :
      ∀ w∈uIcc t s,t₀+w∈paddedWindow E.T pad := by
    exact fun w hw=>hW w (uIcc_subset_Icc ht hs hw)
  let A := fun p : ℝ×ℝ=>futureJointIndicator E t₀ H U y r u k i (x,p)
  have hAm : Measurable A := (future_joint_indicator_meas hE ht₀ hH hU hW y r u k i).comp
    (measurable_const.prodMk measurable_id)
  have hAb (p : ℝ×ℝ) : 0≤A p ∧ A p≤1 := future_joint_indicator_bounds E t₀ H U y r u k i (x,p)
  apply future_dwell_rectangle A hAm hAb H U a b (y/(4*u)) (r/(4*V)) ha hb (by positivity) (by positivity) hHa hUb
  intro t ht s hs
  have ha' : -a∈Icc (-H) U := ⟨by linarith [show 0≤y/(4*u) by positivity],by linarith⟩
  have ht' : -t∈Icc (-H) U := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hb' : b∈Icc (-H) U := ⟨by linarith,by linarith [show 0≤r/(4*V) by positivity]⟩
  have hs' : s∈Icc (-H) U := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hδt : |-t-(-a)|≤y/(4*u) := by
    rw [abs_of_nonpos (by linarith [ht.1] : -t-(-a)≤0)]; linarith [ht.2]
  have hδs : |s-b|≤r/(4*V) := by
    rw [abs_of_nonneg (by linarith [hs.1] : 0≤s-b)]; linarith [hs.2]
  obtain ⟨hpx,hpv⟩ := future_hit_persists hE ht₀ (hwindow _ _ ha' ht') (hsmall _ _ ha' ht')
    hy hu hyu hδt x k hPastX hPastV
  obtain ⟨hfx,_⟩ := future_hit_persists hE ht₀ (hwindow _ _ hb' hs') (hsmall _ _ hb' hs')
    hr hV hrV hδs x i hFutureX hFutureV
  obtain ⟨_,hfv⟩ := future_relative_drift hE ht₀ (hwindow _ _ ha' hs') (hsmall _ _ ha' hs')
    x k y u hy.le hu.le hPastX hPastV
  rw [max_eq_right hyu] at hfv
  have hfv' : ‖(ref E.φ t₀ s x).2-(ref E.φ t₀ s k).2‖≤2*u := by
    refine hfv.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (hsmall _ _ ha' hs') hu.le]
  have htcl : t∈Icc 0 H := ⟨ha.trans ht.1,ht.2.trans hHa⟩
  have hscl : s∈Icc 0 U := ⟨hb.trans hs.1,hs.2.trans hUb⟩
  dsimp only [A,futureJointIndicator]
  rw [RepulsiveChaos.tpClamp_of_mem htcl,RepulsiveChaos.tpClamp_of_mem hscl]
  exact if_pos ⟨hpx,hpv,hfx,hfv'⟩

end ChaosF.Proofs
