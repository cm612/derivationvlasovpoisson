module
public import ChaosF.Section5.Proofs.FutureOneMean

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3
open scoped ENNReal

/-- The one-encounter occupation test contains genuine past or future hits.
For a hit on the first half of the time window, use the later lags in
that orientation for its dwell interval. -/
theorem future_one_hit {E : Env} {pad Cf cf t₀ H r v a : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad) (hH : 0≤H)
    (hW : ∀ w∈Icc (-H) H,t₀+w∈paddedWindow E.T pad)
    (hsm : max 1 Cf*H≤1/21)
    (hr : 0<r) (hv : 0<v) (hrv : r≤v) (ha : 0≤a) (haH : a+r/(4*v)≤H)
    (back vel : Bool) (x y : Phase)
    (hX : ‖(ref E.φ t₀ ((if back then -1 else 1)*a) x).1-(ref E.φ t₀ ((if back then -1 else 1)*a) y).1‖≤r)
    (hV : ‖(ref E.φ t₀ ((if back then -1 else 1)*a) x).2-(ref E.φ t₀ ((if back then -1 else 1)*a) y).2‖≤v) :
    futureOneKernel E t₀ H r v back vel x y=1 := by
  let d := r/(4*v)
  have hd : 0<d := by unfold d; positivity
  let g := fun t=>futureOneIndicator E t₀ H r v back vel ((x,y),t)
  have hgm : Measurable g := (future_one_indicator_meas hE ht₀ hH hW r v back vel).comp
    (measurable_const.prodMk measurable_id)
  have hgb (t : ℝ) : 0≤g t ∧ g t≤1 := by dsimp only [g,futureOneIndicator]; split <;> split <;> norm_num
  have hh (t : ℝ) (ht : t∈Icc a (a+d)) : g t=1 := by
    let ε : ℝ := if back then -1 else 1
    have ht' : t∈Icc 0 H := ⟨ha.trans ht.1,ht.2.trans haH⟩
    have ha' : a∈Icc 0 H := ⟨ha,by linarith⟩
    have hd' : |ε*t-ε*a|≤d := by
      have he : |ε|=1 := by unfold ε; split <;> norm_num
      rw [← mul_sub,abs_mul,he,one_mul,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    have he' : (ε*a)∈Icc (-H) H ∧ (ε*t)∈Icc (-H) H := by
      cases back <;> dsimp [ε] <;> norm_num <;> exact
        ⟨⟨by linarith [ha'.1,ha'.2],by linarith [ha'.1,ha'.2]⟩,⟨by linarith [ht'.1,ht'.2],by linarith [ht'.1,ht'.2]⟩⟩
    have hsmall : max 1 Cf*|ε*t-ε*a|≤1/21 := by
      have Hd : d≤H := by linarith
      exact (mul_le_mul_of_nonneg_left (hd'.trans Hd) (zero_le_one.trans (le_max_left _ _))).trans hsm
    obtain ⟨h₁,h₂⟩ := future_hit_persists hE ht₀
      (fun w hw=>hW w (uIcc_subset_Icc he'.1 he'.2 hw)) hsmall hr hv hrv hd'
      x y hX hV
    dsimp only [g,futureOneIndicator]
    rw [RepulsiveChaos.tpClamp_of_mem ht']
    exact if_pos ⟨h₁,fun _=>h₂⟩
  let ν := volume.restrict (Ioc (0:ℝ) H)
  letI : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  have hInt : Integrable g ν := visit_integrable_bounded ν g hgm 1 hgb
  have hSub : Ioc a (a+d)⊆Ioc 0 H := Ioc_subset_Ioc ha haH
  have hDom (t : ℝ) : (Ioc a (a+d)).indicator (fun _=>(1:ℝ)) t≤g t := by
    by_cases ht : t∈Ioc a (a+d)
    · rw [Set.indicator_of_mem ht,hh t (Ioc_subset_Icc_self ht)]
    · rw [Set.indicator_of_notMem ht]; exact (hgb t).1
  have hInt' := integral_mono ((integrable_const (1:ℝ)).indicator measurableSet_Ioc) hInt hDom
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mul_one,Measure.real_def] at hInt'
  have hvol : (ν (Ioc a (a+d))).toReal=d := by
    dsimp only [ν]
    rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hSub,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤a+d-a)]
    ring
  rw [hvol] at hInt'
  unfold futureOneKernel futureOneOccupation
  exact if_pos hInt'

end ChaosF.Proofs
