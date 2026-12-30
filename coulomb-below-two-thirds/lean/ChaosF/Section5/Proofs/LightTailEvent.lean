module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.LightBoundedRows
public import ChaosF.Section5.Proofs.LightTailRates

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S5
open scoped ENNReal

/-- Bounded outermost tail is tested directly as a centred
reference-pair impulse. No slow truncation or spatial cover is
needed at radius one. -/
theorem light_tail_event (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→∀ I : Step N,
      I.Inner→I.InTime T→I.h<pad→∀ back,
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f I.b N) G ∧
        ∀ w∈G,∀ i,
          let K := outForce χ E.ζ (E.ε N) 4
          let U := lightKernelImpulse K E I back
          ‖∑ j∈univ.erase i,(U (w i) (w j)-∫ z,U (w i) z ∂(RepulsiveChaos.markLaw E.f I.b))‖≤tStar N := by
  let D := Real.sqrt 3*(Real.sqrt (8*(a+4))+4/3*(a+4))
  obtain ⟨Nt,hNt⟩ := light_tail_rates D (by unfold D; positivity)
  obtain ⟨Nr,hNr⟩ := light_far_catalogue_rates
  refine ⟨max Nt Nr,?_⟩
  intro E hE hET N hN h2 I hI ht hpad back
  have hNR : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hh,_,_,hq,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N h2
  have hh' : 0<I.h := hI.1.symm ▸ hh
  have hp1 : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hNR _
  have hbW : I.b∈paddedWindow E.T pad := by rw [hET]; exact ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have ht' : I.InTime E.T := hET.symm ▸ ht
  let μ := RepulsiveChaos.markLaw E.f I.b
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData I.b hbW).1
  let K := outForce χ E.ζ (E.ε N) 4
  let U := lightKernelImpulse K E I back
  have hK0 := pointwise_core_cont hE.cut hε
  have hK : Continuous K := hK0.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK0)
  have hcap (x : Pos) : ‖K x‖≤1 := (xt_out_le hχ hE.cut hε (by norm_num : 0<(4:ℝ)) x).2.trans_eq (by norm_num)
  have hUm := light_kernel_impulse_meas hE I ht' K hK back
  have hUcap (z z' : Phase) : ‖U z z'‖≤charge N*I.h := by
    simpa using light_kernel_impulse_cap hE I ht' hh' hpad K hK 1 zero_le_one hcap back z z'
  let t := (a+4)*likelihoodScale N
  obtain ⟨G,hG,hprob,hrows⟩ := light_bounded_phase_rows μ N U hUm (charge N*I.h) t (by positivity) (by positivity) hUcap
  refine ⟨G,⟨hG,?_⟩,?_⟩
  · change (Measure.pi fun _ : Fin N=>μ) Gᶜ≤_
    refine hprob.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [one_mul]
    have hpaid := (hNr N (by omega) h2).2.2
    have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hNexp : (N:ℝ)≤Real.exp (likelihoodScale N) :=
      (by nlinarith [mul_nonneg hNR.le (sub_nonneg.mpr hn1)] : (N:ℝ)≤(N:ℝ)^2).trans hpaid
    have h12 : (12:ℝ)≤Real.exp (3*likelihoodScale N) := by
      have he := Real.sum_le_exp_of_nonneg (by norm_num : 0≤(3:ℝ)) 4
      norm_num [Finset.sum_range_succ] at he
      exact (by linarith : (12:ℝ)≤Real.exp 3).trans (Real.exp_le_exp.mpr (by linarith))
    calc
      _ ≤ (Real.exp (3*likelihoodScale N)*Real.exp (likelihoodScale N))*Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h12 hNexp (by positivity) (by positivity)) (by positivity)
      _ = _ := by rw [←Real.exp_add,←Real.exp_add]; congr 1; unfold t; ring
  intro w hw i
  have hXq : (N:ℝ)*charge N=1 := by unfold charge; field_simp
  have h := light_tail_bernstein_scale a (charge N) (likelihoodScale N) I.h N ha hq hp hh' hNR hXq
  have he := hrows w hw i
  refine he.trans (h.trans ?_)
  change I.h*D*(Real.sqrt (likelihoodScale N*charge N)+likelihoodScale N*charge N)≤_
  calc
    _ = I.h*(D*(Real.sqrt (likelihoodScale N*charge N)+likelihoodScale N*charge N)) := by ring
    _ ≤ I.h*aTh N := mul_le_mul_of_nonneg_left (hNt N (by omega) h2) hh'.le
    _ = tStar N := by rw [hI.1]; unfold aTh; field_simp [hh.ne']

end ChaosF.Proofs
