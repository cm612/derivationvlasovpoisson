module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.FrameOmitIntegralCore
public import ChaosF.Section4.Proofs.FrameOmitPointwise
public import ChaosF.Section4.Proofs.PointwiseContinuity
public import RepulsiveChaos.Likelihood.PrimitiveProof
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelTime

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S9
open scoped RealInnerProductSpace

structure FrameOmitIntData {N : ℕ} (I : Step N) (E : Env) (χ : ℝ→ℝ) (Z : ℝ→Config N) (S : Finset (Fin N)) : Prop where
  full : IntervalIntegrable (fun u=>scoreSumS E.s E.f (nearK E χ N) u (Z u)) volume I.a I.b
  retained : IntervalIntegrable (fun u=>charge N*pairSum S (centredS E.s E.f (nearK E χ N) u) (Z u)) volume I.a I.b
  inner : IntervalIntegrable (fun u=>frameOmitInner E (Z u) I.J u) volume I.a I.b
  proj : IntervalIntegrable (fun u=>frameOmitProjRow (Z u) S) volume I.a I.b
  far : IntervalIntegrable (fun u=>frameOmitFarRow E (Z u) S) volume I.a I.b
  mixed : IntervalIntegrable (fun u=>frameOmitMixedRow E (Z u) I.J) volume I.a I.b
  regular : IntervalIntegrable (fun u=>frameOmitRegular E (Z u) S I.J) volume I.a I.b
  abs : IntervalIntegrable (fun u=>frameOmitAbs I E (Z u) S) volume I.a I.b

set_option maxHeartbeats 700000 in
theorem frame_omit_int_data {N : ℕ} (I : Step N) (E : Env) (χ : ℝ→ℝ) (Z : ℝ→Config N) (S : Finset (Fin N))
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hN : 2≤N) (hχ : RadialCutoff χ)
    (hZ : E.Solution Z) (ht : I.InTime E.T) : FrameOmitIntData I E χ Z S := by
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun t=>(hZ.2 t).continuousAt
  have hz (i : Fin N) : Continuous (fun u=>Z u i) := (continuous_apply i).comp hZc
  have he : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hcore : Continuous (E.K N) := pointwise_core_cont hE.cut he
  have hnear : Continuous (nearK E χ N) := by
    unfold nearK radialForce
    exact (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hcore
  have hodd (x : Pos) : nearK E χ N (-x)= -nearK E χ N x := by
    unfold nearK radialForce Env.K
    rw [norm_neg,coreForce_neg,smul_neg]
  have hMb : ∀ x,‖nearK E χ N x‖≤4/(E.ε N)^2 :=
    fun x=>(omi_radial_norm hχ (E.K N) (scTau N) x).trans (omi_core_bound hE.cut he x)
  have hsub : Icc I.a I.b⊆Icc 0 E.T := fun _ hu=>⟨ht.start.trans hu.1,hu.2.trans ht.stop⟩
  have hpad : Icc I.a I.b⊆paddedWindow E.T pad :=
    fun _ hu=>dns_stop_padded hE.data.toDensData (hsub hu)
  have hscore (i : Fin N) : ContinuousOn (fun u=>E.s u (Z u i)) (Icc I.a I.b) :=
    (hE.vel.cont).comp
      (continuousOn_id.prodMk (hz i).continuousOn) (fun u hu=>⟨hpad hu,Set.mem_univ _⟩)
  have hraw (i j : Fin N) : IntervalIntegrable (fun u=>pairS E.s (E.K N) u (Z u i) (Z u j)) volume I.a I.b := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht.order
    unfold pairS
    exact ((hscore i).sub (hscore j)).inner
      (hcore.comp_continuousOn ((hz i).fst.sub (hz j).fst).continuousOn)
  have hdist (i j : Fin N) : Continuous (fun u=>frameOmitDist (Z u) i j) := ((hz i).fst.sub (hz j).fst).norm
  have hforce (i j : Fin N) : Continuous (fun u=>frameOmitForce E (Z u) i j) :=
    continuous_const.mul (hcore.comp ((hz i).fst.sub (hz j).fst)).norm
  have hω (i j : Fin N) : Continuous (fun u=>Fω E (Z u) i j) :=
    (hforce i j).mul (continuous_const.min ((hdist i j).add (((hz i).snd.sub (hz j).snd).norm)))
  have hc := gen_centred_jointCont hE.data.toDensData hE.vel hnear hodd hMb
  have hcent (i j : Fin N) : ContinuousOn
      (fun u=>centredS E.s E.f (nearK E χ N) u (Z u i) (Z u j)) (Icc I.a I.b) := by
    let g : ℝ→ℝ×Phase×Phase := fun u=>(u,Z u i,Z u j)
    have hg : ContinuousOn g (Icc I.a I.b) :=
      continuousOn_id.prodMk ((hz i).continuousOn.prodMk (hz j).continuousOn)
    have hmaps : MapsTo g (Icc I.a I.b) (paddedWindow E.T pad ×ˢ (Set.univ ×ˢ Set.univ : Set (Phase×Phase))) :=
      fun u hu=>⟨hpad hu,Set.mem_univ _,Set.mem_univ _⟩
    change ContinuousOn ((fun q : ℝ×Phase×Phase=>centredS E.s E.f (nearK E χ N) q.1 q.2.1 q.2.2) ∘ g) (Icc I.a I.b)
    exact hc.comp hg hmaps
  have hbase (R : Finset (Fin N)) : IntervalIntegrable
      (fun u=>charge N*pairSum R (centredS E.s E.f (nearK E χ N) u) (Z u)) volume I.a I.b := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht.order
    unfold pairSum
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _=>continuousOn_finsetSum _ fun j _=>hcent i j)
  refine ⟨by simpa only [scoreSumS] using hbase Finset.univ,hbase S,?_,?_,?_,?_,?_,?_⟩
  · unfold frameOmitInner
    apply IntervalIntegrable.const_mul
    apply frame_omit_int_sum I.J I.a I.b ht.order
    intro i _
    exact frame_omit_int_filter I.J I.a I.b ht.order (fun j u=>pairS E.s (E.K N) u (Z u i) (Z u j))
      (fun j u=>i < j ∧ frameOmitDist (Z u) i j < dm N) (fun j _=>hraw i j)
      (fun j _=>by by_cases hij : i < j <;> simp [hij,measurableSet_lt (hdist i j).measurable measurable_const])
  · apply Continuous.intervalIntegrable
    unfold frameOmitProjRow frameOmitProjW
    exact continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>
      continuous_const.mul ((continuous_const.add (hz i).snd.norm).add (hz j).snd.norm)
  · unfold frameOmitFarRow
    apply frame_omit_int_sum Sᶜ I.a I.b ht.order
    intro i _
    have he : (fun u=>∑ j∈Finset.univ.erase i,frameOmitFarW E (Z u) i j)=
        fun u=>∑ j∈(Finset.univ.erase i).filter (fun j=>dm N≤frameOmitDist (Z u) i j ∧ frameOmitDist (Z u) i j≤2*scTau N),frameOmitForce E (Z u) i j := by
      funext u; simp only [frameOmitFarW,sum_filter]
    rw [he]
    refine frame_omit_int_filter (Finset.univ.erase i) I.a I.b ht.order
      (fun j u=>frameOmitForce E (Z u) i j)
      (fun j u=>dm N≤frameOmitDist (Z u) i j ∧ frameOmitDist (Z u) i j≤2*scTau N)
      (fun j _=>(hforce i j).intervalIntegrable _ _) ?_
    intro j _
    exact (measurableSet_le measurable_const (hdist i j).measurable).inter
      (measurableSet_le (hdist i j).measurable measurable_const)
  · unfold frameOmitMixedRow
    apply frame_omit_int_sum I.J I.a I.b ht.order
    intro i _
    refine frame_omit_int_filter Finset.univ I.a I.b ht.order
      (fun j u=>frameOmitForce E (Z u) i j)
      (fun j u=>j∉I.J ∧ frameOmitDist (Z u) i j≤dm N)
      (fun j _=>(hforce i j).intervalIntegrable _ _) ?_
    intro j _
    by_cases hj : j∈I.J
    · simp [hj]
    · simpa only [hj,not_false_eq_true,true_and] using
        (measurableSet_le (hdist i j).measurable (measurable_const : Measurable (fun _ : ℝ=>dm N)))
  · unfold frameOmitRegular
    apply frame_omit_int_sum (Sᶜ\I.J) I.a I.b ht.order
    intro i _
    refine frame_omit_int_filter (Sᶜ\I.J) I.a I.b ht.order
      (fun j u=>Fω E (Z u) i j) (fun j u=>i < j ∧ frameOmitDist (Z u) i j < dm N)
      (fun j _=>(hω i j).intervalIntegrable _ _) ?_
    intro j _
    by_cases hij : i < j
    · simpa only [hij,true_and] using
        (measurableSet_lt (hdist i j).measurable (measurable_const : Measurable (fun _ : ℝ=>dm N)))
    · simp [hij]
  · unfold frameOmitAbs
    apply frame_omit_int_sum Sᶜ I.a I.b ht.order
    intro i _
    refine frame_omit_int_filter Sᶜ I.a I.b ht.order
      (fun j u=>Fω E (Z u) i j)
      (fun j u=>i < j ∧ frameOmitDist (Z u) i j < I.d ∧ ¬(i∈I.J ∧ j∈I.J))
      (fun j _=>(hω i j).intervalIntegrable _ _) ?_
    intro j _
    by_cases hij : i < j <;> by_cases hJ : i∈I.J ∧ j∈I.J <;>
      simp [hij,hJ,measurableSet_lt (hdist i j).measurable measurable_const]

end ChaosF.Proofs
