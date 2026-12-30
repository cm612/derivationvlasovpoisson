module
public import ChaosF.Section4.Proofs.FrameOmitIntegrable
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelTime

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

theorem frame_omit_step_integral {N : ℕ} (I : Step N) (E : Env) (χ : ℝ→ℝ) (Z : ℝ→Config N) (S : Finset (Fin N))
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hN : 2≤N) (hχ : RadialCutoff χ)
    (hZ : E.Solution Z) (ht : I.InTime E.T) {Λ : ℝ} {m : ℕ} (hList : I.IsList Z Λ m S)
    (hdm : S9.dm N≤I.d) (hdτ : I.d≤2*scTau N) (hdmτ : S9.dm N≤scTau N)
    (Cp Cs : ℝ) (hCp : 0≤Cp) (hCs : 0≤Cs)
    (hProj : ∀ u∈Icc I.a I.b,∀ z z' : Phase,|centredS E.s E.f (nearK E χ N) u z z'-pairS E.s (nearK E χ N) u z z'|≤
      Cp*scTau N*(1+‖z.2‖+‖z'.2‖))
    (hScore : ∀ u∈Icc I.a I.b,∀ z z' : Phase,‖E.s u z-E.s u z'‖≤Cs*min 1 (‖z.1-z'.1‖+‖z.2-z'.2‖)) :
    |(∫ u in I.a..I.b,scoreSumS E.s E.f (nearK E χ N) u (Z u))-I.work E (nearK E χ N) S Z-
      (∫ u in I.a..I.b,frameOmitInner E (Z u) I.J u)|≤
      Cp*scTau N*(∫ u in I.a..I.b,frameOmitProjRow (Z u) S)+
      Cs*((∫ u in I.a..I.b,frameOmitFarRow E (Z u) S)+
        (∫ u in I.a..I.b,frameOmitMixedRow E (Z u) I.J)+(∫ u in I.a..I.b,frameOmitRegular E (Z u) S I.J)) ∧
    (∫ u in I.a..I.b,frameOmitAbs I E (Z u) S)≤
      (∫ u in I.a..I.b,frameOmitFarRow E (Z u) S)+
      (∫ u in I.a..I.b,frameOmitMixedRow E (Z u) I.J)+(∫ u in I.a..I.b,frameOmitRegular E (Z u) S I.J) := by
  obtain ⟨hfull,hret,hinner,hproj,hfar,hmixed,hreg,habs⟩ := frame_omit_int_data I E χ Z S hE hN hχ hZ ht
  let f := fun u=>scoreSumS E.s E.f (nearK E χ N) u (Z u)-charge N*pairSum S (centredS E.s E.f (nearK E χ N) u) (Z u)-
      frameOmitInner E (Z u) I.J u
  have hf : IntervalIntegrable f volume I.a I.b := (hfull.sub hret).sub hinner
  have hτ : 0 < scTau N := by unfold scTau powScale; positivity
  have hMaj : IntervalIntegrable (fun u=>Cp*scTau N*frameOmitProjRow (Z u) S+
      Cs*(frameOmitFarRow E (Z u) S+frameOmitMixedRow E (Z u) I.J+frameOmitRegular E (Z u) S I.J)) volume I.a I.b :=
    (hproj.const_mul (Cp*scTau N)).add (((hfar.add hmixed).add hreg).const_mul Cs)
  refine ⟨?_,?_⟩
  · rw [Step.work_eq_vel]
    rw [←intervalIntegral.integral_sub hfull hret,←intervalIntegral.integral_sub (hfull.sub hret) hinner]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.order).trans ?_
    have hm := intervalIntegral.integral_mono_on ht.order hf.abs hMaj
      (fun u hu=>frame_omit_pointwise I E Z S χ hχ u hu hList hτ hdm hdτ hdmτ Cp Cs hCp hCs (hProj u hu) (hScore u hu))
    rw [intervalIntegral.integral_add (hproj.const_mul (Cp*scTau N)) (((hfar.add hmixed).add hreg).const_mul Cs),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hfar.add hmixed) hreg,intervalIntegral.integral_add hfar hmixed] at hm
    exact hm
  · have hm := intervalIntegral.integral_mono_on ht.order habs ((hfar.add hmixed).add hreg)
      (fun u _=>frame_omit_abs_pointwise I E (Z u) S hdτ)
    rwa [intervalIntegral.integral_add (hfar.add hmixed) hreg,intervalIntegral.integral_add hfar hmixed] at hm

/-- Far pressure is summed only over omitted receiver labels. Use the
actual row test on each physical step, including its mesh-length term. -/
theorem frame_omit_far_integral {N : ℕ} (I : Step N) (E : Env) (Z : ℝ→Config N) (S : Finset (Fin N))
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hN : 2≤N) (hZ : E.Solution Z) (ht : I.InTime E.T)
    (Λ : ℝ)
    (hrow : ∀ i,(∫ u in I.a..I.b,∑ j∈Finset.univ.filter (fun j=>j≠i ∧ S9.dm N≤frameOmitDist (Z u) i j ∧
      frameOmitDist (Z u) i j≤2*scTau N),frameOmitForce E (Z u) i j)≤
      Λ*(I.b-I.a+(N:ℝ)^(-10:ℝ))*(scTau N+likelihoodScale N*charge N/S9.dm N^2)) :
    (∫ u in I.a..I.b,frameOmitFarRow E (Z u) S)≤
      (Sᶜ.card:ℝ)*Λ*(I.b-I.a+(N:ℝ)^(-10:ℝ))*(scTau N+likelihoodScale N*charge N/S9.dm N^2) := by
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun t=>(hZ.2 t).continuousAt
  have hz (i : Fin N) : Continuous (fun u=>Z u i) := (continuous_apply i).comp hZc
  have he : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hcore : Continuous (E.K N) := pointwise_core_cont hE.cut he
  have hdist (i j : Fin N) : Continuous (fun u=>frameOmitDist (Z u) i j) := ((hz i).fst.sub (hz j).fst).norm
  have hforce (i j : Fin N) : Continuous (fun u=>frameOmitForce E (Z u) i j) :=
    continuous_const.mul (hcore.comp ((hz i).fst.sub (hz j).fst)).norm
  let R := fun i u=>∑ j∈Finset.univ.erase i,frameOmitFarW E (Z u) i j
  have hi (i : Fin N) (u : ℝ) :
      R i u=∑ j∈Finset.univ.filter (fun j=>j≠i ∧ S9.dm N≤frameOmitDist (Z u) i j ∧
        frameOmitDist (Z u) i j≤2*scTau N),frameOmitForce E (Z u) i j := by
    unfold R frameOmitFarW
    rw [←sum_filter]
    congr 1
    ext j
    simp only [mem_filter,mem_erase,Finset.mem_univ,and_true,true_and]
  have hRi (i : Fin N) : IntervalIntegrable (R i) volume I.a I.b := by
    have heq : R i=fun u=>∑ j∈Finset.univ.filter (fun j=>j≠i ∧
        S9.dm N≤frameOmitDist (Z u) i j ∧ frameOmitDist (Z u) i j≤2*scTau N),
        frameOmitForce E (Z u) i j := funext (hi i)
    rw [heq]
    refine frame_omit_int_filter Finset.univ I.a I.b ht.order
      (fun j u=>frameOmitForce E (Z u) i j)
      (fun j u=>j≠i ∧ S9.dm N≤frameOmitDist (Z u) i j ∧ frameOmitDist (Z u) i j≤2*scTau N)
      (fun j _=>(hforce i j).intervalIntegrable _ _) ?_
    intro j _
    by_cases hj : j=i
    · simp [hj]
    · have hm : MeasurableSet {u : ℝ | S9.dm N≤frameOmitDist (Z u) i j ∧
          frameOmitDist (Z u) i j≤2*scTau N} :=
        (measurableSet_le measurable_const (hdist i j).measurable).inter
          (measurableSet_le (hdist i j).measurable measurable_const)
      have heq : {u : ℝ | j≠i ∧ S9.dm N≤frameOmitDist (Z u) i j ∧
          frameOmitDist (Z u) i j≤2*scTau N} =
          {u : ℝ | S9.dm N≤frameOmitDist (Z u) i j ∧
          frameOmitDist (Z u) i j≤2*scTau N} := by
        ext u
        exact ⟨fun h=>h.2,fun h=>⟨hj,h⟩⟩
      rw [heq]
      exact hm
  change (∫ u in I.a..I.b,∑ i∈Sᶜ,R i u)≤_
  rw [intervalIntegral.integral_finsetSum (fun i _=>hRi i)]
  calc
    _ ≤ ∑ i∈Sᶜ,Λ*(I.b-I.a+(N:ℝ)^(-10:ℝ))*(scTau N+likelihoodScale N*charge N/S9.dm N^2) :=
      sum_le_sum fun i _=>by simpa only [hi] using hrow i
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end ChaosF.Proofs
