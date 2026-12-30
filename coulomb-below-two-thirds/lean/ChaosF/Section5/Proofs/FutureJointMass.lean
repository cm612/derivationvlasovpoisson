module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.FutureJointDwell
public import ChaosF.Section3.Proofs.VisitTwo

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S3
open scoped ENNReal

/-- Two phase-box tests at opposite times. Either ball supplies the
velocity-volume restriction; the two-time estimate uses only the two
position centres, which may come from different prescribed paths. -/
theorem future_joint_mass (T pad Cf cf : ℝ) (hp : 0<pad) (hT : 0<T) :
    ∃ C d₀ : ℝ, 0<C ∧ 0<d₀ ∧ ∀ (E : Env),E.Good pad Cf cf → E.T=T →
      ∀ t₀∈Icc 0 T,∀ t s : ℝ,0≤t → 0≤s → 0<t+s → t+s≤d₀ →
        t₀-t∈paddedWindow T (pad/2) → t₀+s∈paddedWindow T (pad/2) →
        ∀ (p p' : Phase) (y r u : ℝ),0<y → 0<r → 0<u →
      let J := {x : Phase | ‖(ref E.φ t₀ (-t) x).1-p.1‖≤y ∧
          ‖(ref E.φ t₀ (-t) x).2-p.2‖≤u ∧
          ‖(ref E.φ t₀ s x).1-p'.1‖≤r ∧ ‖(ref E.φ t₀ s x).2-p'.2‖≤u}
      (markLaw E.f t₀ J).toReal≤C*(min y r)^3*min (u^3) ((max y r)^3/(t+s)^3) := by
  obtain ⟨D,d₀,hD,hd₀,hDmass⟩ := vp_tm_const T pad Cf cf hp hT
  let C := |Cf| *sp_C0^2+64*D+1
  have hC : 0<C := by positivity
  refine ⟨C,d₀,hC,hd₀,?_⟩
  intro E hE hET t₀ ht₀ t s ht hs hts htd htW hsW p p' y r u hy hr hu
  have hf : BaseData T pad Cf cf E.f := by rw [← hET]; exact hE.data
  have hφ : ReferenceFlow T pad E.f E.φ := by rw [← hET]; exact hE.flow
  have ht' : t₀+(-t)∈Icc (-pad/2) (T+pad/2) := by
    exact ⟨by linarith [htW.1],by linarith [htW.2]⟩
  have hs' : t₀+s∈Icc (-pad/2) (T+pad/2) := ⟨by linarith [hsW.1],hsW.2.le⟩
  let μ := markLaw E.f t₀
  have ht₀W : t₀∈paddedWindow T pad := ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData t₀ ht₀W).1
  let J := {x : Phase | ‖(ref E.φ t₀ (-t) x).1-p.1‖≤y ∧
          ‖(ref E.φ t₀ (-t) x).2-p.2‖≤u ∧
          ‖(ref E.φ t₀ s x).1-p'.1‖≤r ∧ ‖(ref E.φ t₀ s x).2-p'.2‖≤u}
  change (μ J).toReal≤_
  have hbox₁ := vp_box_mass T pad Cf cf E.f hf E.φ hφ hp hT t₀ ht₀ (-t) ht' p y u hy.le hu.le
  have hbox₂ := vp_box_mass T pad Cf cf E.f hf E.φ hφ hp hT t₀ ht₀ s hs' p' r u hr.le hu.le
  have h₁ := (measure_mono (show J⊆{x : Phase | ‖(ref E.φ t₀ (-t) x).1-p.1‖≤y ∧
      ‖(ref E.φ t₀ (-t) x).2-p.2‖≤u} from fun x hx=>⟨hx.1,hx.2.1⟩)).trans hbox₁
  have h₂ := (measure_mono (show J⊆{x : Phase | ‖(ref E.φ t₀ s x).1-p'.1‖≤r ∧
      ‖(ref E.φ t₀ s x).2-p'.2‖≤u} from fun x hx=>⟨hx.2.2.1,hx.2.2.2⟩)).trans hbox₂
  have htW' : t₀+(-t)∈paddedWindow T (pad/2) := by simpa only [sub_eq_add_neg] using htW
  have hsep : (-t:ℝ)≠s := by linarith
  have hsep' : |-t-s|=t+s := by rw [abs_of_neg (by linarith : -t-s<0)]; ring
  have hpair := vp_pair_any T pad Cf cf E.f hf E.φ hφ hp hT D d₀ (hDmass E.f hf E.φ hφ) t₀ ht₀ (-t) s htW' hsW hsep
    (by rw [hsep']; exact htd) p.1 p'.1 y r hy hr
  have h₃ := (measure_mono (show J⊆{x : Phase | ‖(ref E.φ t₀ (-t) x).1-p.1‖≤y}∩
      {x : Phase | ‖(ref E.φ t₀ s x).1-p'.1‖≤r} from fun x hx=>⟨hx.1,hx.2.2.1⟩)).trans hpair
  have hreal (A : ℝ) (hA : 0≤A) (h : μ J≤ENNReal.ofReal A) : (μ J).toReal≤A := by
    simpa only [ENNReal.toReal_ofReal hA] using (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h
  have hCf := hf.C_pos.le
  have hcfC : Cf*sp_C0^2≤C := by unfold C; rw [abs_of_nonneg hCf]; linarith
  have hDC : 64*D≤C := by unfold C; linarith [show 0≤|Cf| *sp_C0^2 by positivity]
  have hh₁ := hreal _ (by positivity [sp_C0_nonneg]) h₁
  have hh₂ := hreal _ (by positivity [sp_C0_nonneg]) h₂
  have hh₃ := hreal _ (by positivity) h₃
  rw [hsep'] at hh₃
  rw [mul_min_of_nonneg _ _ (by positivity : 0≤C*(min y r)^3)]
  apply le_min
  · by_cases hyr : y≤r
    · rw [min_eq_left hyr]
      exact hh₁.trans (by calc
        _ = (Cf*sp_C0^2)*y^3*u^3 := by ring
        _ ≤ _ := by gcongr)
    · rw [min_eq_right (le_of_not_ge hyr)]
      exact hh₂.trans (by calc
        _ = (Cf*sp_C0^2)*r^3*u^3 := by ring
        _ ≤ _ := by gcongr)
  · refine hh₃.trans ?_
    have hprod : (min y r)^3*(max y r)^3=y^3*r^3 := by
      by_cases hyr : y≤r
      · rw [min_eq_left hyr,max_eq_right hyr]
      · rw [min_eq_right (le_of_not_ge hyr),max_eq_left (le_of_not_ge hyr),mul_comm]
    calc
      _ = (64*D)*(y^3*r^3/(t+s)^3) := by ring
      _ ≤ C*(y^3*r^3/(t+s)^3) := mul_le_mul_of_nonneg_right hDC (by positivity)
      _ = _ := by rw [← hprod]; ring

end ChaosF.Proofs
