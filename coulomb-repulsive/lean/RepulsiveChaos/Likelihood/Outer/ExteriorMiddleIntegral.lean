module
public import RepulsiveChaos.Likelihood.Outer.ExteriorPolynomial
public import RepulsiveChaos.Likelihood.Outer.ExteriorMiddleTest

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- A measurable extension and a uniform cap on the actual closed interval
suffice for integrability on that interval. -/
theorem outer_integrable_on_cap {s M : ℝ} (F V : ℝ → ℝ) (hV : Measurable V)
    (he : ∀ t ∈ Icc 0 s, V t = F t) (hb : ∀ t ∈ Icc 0 s, |F t| ≤ M) :
    IntegrableOn F (Icc 0 s) volume := by
  let ν := volume.restrict (Icc (0:ℝ) s)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Icc]⟩
  have hI : Integrable V ν := Integrable.of_bound hV.aestronglyMeasurable M (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
    rw [he t ht,Real.norm_eq_abs]
    exact hb t ht)
  exact hI.congr (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht; exact he t ht)

/-- Deterministic integration of the middle chain with a single initial
good time and a short common exceptional set. -/
theorem outer_middle_integral_det {S T m b M e : ℝ} (hS : 0 ≤ S) (hST : S ≤ T)
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hM : 0 ≤ M) (he : 0 < e)
    (P F B E : ℝ → ℝ) (A : Set ℝ) (hA : MeasurableSet A)
    (hAs : A ⊆ Icc 0 S) (hAv : volume A ≤ ENNReal.ofReal e)
    (hFI : IntegrableOn F (Icc 0 S) volume) (hBI : IntegrableOn B (Icc 0 S) volume)
    (hEI : IntegrableOn E (Icc 0 S) volume)
    (hchain : ∀ u ∈ Icc 0 S, HasDerivAt P (-F u+B u+E u) u)
    (hcap : ∀ u ∈ Icc 0 S, |F u| ≤ M ∧ |B u| ≤ M ∧ |E u| ≤ M)
    (hzero : |P 0| ≤ m)
    (hgood : ∀ u ∈ Icc 0 S, u ∉ A → |P u| ≤ m ∧ |B u| ≤ b ∧ |E u| ≤ 2*b) :
    ∀ t ∈ Icc 0 S, |∫ u in Icc 0 t, F u| ≤ 2*m+3*T*b+8*M*e := by
  intro t ht
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have hD (u : ℝ) (hu : u ∈ Icc 0 S) : |-F u+B u+E u| ≤ 3*M := by
    have hh := hcap u hu
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (by simpa using hh.1) hh.2.1)) hh.2.2)).trans_eq (by ring)
  have hP := outer_primitive_endpoint he (show 0 ≤ 3*M by positivity) P
    (fun u => -F u+B u+E u) A hAv hchain hD hzero (fun u hu huA => (hgood u hu huA).1) t ht
  let A' := A ∩ Icc 0 t
  have hA'm : MeasurableSet A' := hA.inter measurableSet_Icc
  have hA's : A' ⊆ Icc 0 t := inter_subset_right
  have hA'v : volume A' ≤ ENNReal.ofReal e := (measure_mono inter_subset_left).trans hAv
  have hB' := hBI.mono_set hsub
  have hE' := hEI.mono_set hsub
  have hF' := hFI.mono_set hsub
  have hBbound := outer_integral_exception ht.1 hM he.le B (fun _ => b) hB'
    (integrableOn_const (hs:=by simp [Real.volume_Icc])) A' hA'm hA's hA'v (fun _ _ => hb)
    (fun u hu huA => (hgood u (hsub hu) (fun hh => huA ⟨hh,hu⟩)).2.1)
    (fun u hu => (hcap u (hsub hu.2)).2.1)
  have hEbound := outer_integral_exception ht.1 hM he.le E (fun _ => 2*b) hE'
    (integrableOn_const (hs:=by simp [Real.volume_Icc])) A' hA'm hA's hA'v (fun _ _ => by positivity)
    (fun u hu huA => (hgood u (hsub hu) (fun hh => huA ⟨hh,hu⟩)).2.2)
    (fun u hu => (hcap u (hsub hu.2)).2.2)
  have hconst (r : ℝ) : (∫ _u in Icc 0 t, r) = t*r := by
    rw [integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal ht.1,smul_eq_mul]
  rw [hconst] at hBbound hEbound
  have hchain' := outer_integrated_chain ht.1 P F B E hF' hB' hE' (fun u hu => hchain u (hsub hu))
  refine hchain'.trans ?_
  have htb := mul_le_mul_of_nonneg_right (ht.2.trans hST) hb
  linarith only [hP,hzero,hBbound,hEbound,htb]

end RepulsiveChaos
