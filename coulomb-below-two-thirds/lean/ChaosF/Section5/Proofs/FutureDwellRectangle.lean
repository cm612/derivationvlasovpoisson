module
public import ChaosF.Section5.Proofs.FutureRelative

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3
open scoped ENNReal

/-- Rectangular persistence of a bounded test implies its double-occupation
threshold. Endpoints are harmless because the time measures have no atoms. -/
theorem future_dwell_rectangle (A : ℝ×ℝ→ℝ) (hA : Measurable A)
    (hAb : ∀ p,0≤A p ∧ A p≤1)
    (H T a b d e : ℝ) (ha : 0≤a) (hb : 0≤b) (hd : 0≤d) (he : 0≤e)
    (hHa : a+d≤H) (hTb : b+e≤T)
    (hHit : ∀ t∈Icc a (a+d),∀ s∈Icc b (b+e),A (t,s)=1) :
    d*e≤∫ t in Ioc 0 H,∫ s in Ioc 0 T,A (t,s) := by
  let ν := volume.restrict (Ioc (0:ℝ) H)
  let σ := volume.restrict (Ioc (0:ℝ) T)
  letI : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  letI : IsFiniteMeasure σ := Real.isFiniteMeasure_restrict_Ioc _ _
  have hI : Integrable A (ν.prod σ) := by
    refine (integrable_const (1:ℝ)).mono' hA.aestronglyMeasurable ?_
    exact Eventually.of_forall fun p=>by rw [Real.norm_of_nonneg (hAb p).1]; exact (hAb p).2
  have hsub₁ : Ioc a (a+d)⊆Ioc 0 H := Ioc_subset_Ioc ha hHa
  have hsub₂ : Ioc b (b+e)⊆Ioc 0 T := Ioc_subset_Ioc hb hTb
  let U := Ioc a (a+d) ×ˢ Ioc b (b+e)
  have hUm : MeasurableSet U := measurableSet_Ioc.prod measurableSet_Ioc
  have hM : ∀ p,U.indicator (fun _=>(1:ℝ)) p≤A p := by
    intro p
    by_cases hp : p∈U
    · rw [Set.indicator_of_mem hp,hHit p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ioc_subset_Icc_self hp.2)]
    · rw [Set.indicator_of_notMem hp]; exact (hAb p).1
  have h := integral_mono ((integrable_const (1:ℝ)).indicator hUm) hI hM
  rw [integral_indicator hUm,setIntegral_const,smul_eq_mul,mul_one,Measure.real_def] at h
  have hvol : ((ν.prod σ) U).toReal=d*e := by
    rw [Measure.prod_prod]
    have hν : ν (Ioc a (a+d))=ENNReal.ofReal d := by
      dsimp [ν]
      rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hsub₁,Real.volume_Ioc]
      ring_nf
    have hσ : σ (Ioc b (b+e))=ENNReal.ofReal e := by
      dsimp [σ]
      rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hsub₂,Real.volume_Ioc]
      ring_nf
    rw [hν,hσ,ENNReal.toReal_mul,ENNReal.toReal_ofReal hd,ENNReal.toReal_ofReal he]
  rw [hvol,integral_prod _ hI] at h
  exact h

/-- An encounter at a time in a short window persists on a one-sided
interval with length radius divided by relative-speed cap. -/
theorem future_hit_persists {E : Env} {pad Cf cf t₀ t s r v : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad)
    (hW : ∀ w∈uIcc t s,t₀+w∈paddedWindow E.T pad)
    (hsm : max 1 Cf*|s-t|≤1/21)
    (hr : 0<r) (hv : 0<v) (hrv : r≤v) (hδ : |s-t|≤r/(4*v))
    (x y : Phase) (hX : ‖(ref E.φ t₀ t x).1-(ref E.φ t₀ t y).1‖≤r)
    (hV : ‖(ref E.φ t₀ t x).2-(ref E.φ t₀ t y).2‖≤v) :
    ‖(ref E.φ t₀ s x).1-(ref E.φ t₀ s y).1‖≤2*r ∧
    ‖(ref E.φ t₀ s x).2-(ref E.φ t₀ s y).2‖≤2*v := by
  obtain ⟨h₁,h₂⟩ := future_relative_drift hE ht₀ hW hsm x y r v hr.le hv.le hX hV
  rw [max_eq_right hrv] at h₁ h₂
  have hδ' := (le_div_iff₀ (show 0<4*v by positivity)).mp hδ
  constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hsm hv.le]

end ChaosF.Proofs
