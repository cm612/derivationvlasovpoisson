module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.RatioSupport
public import ChaosF.Section4.Proofs.MissContinuous

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical Filter Topology
set_option backward.isDefEq.respectTransparency false

/-- The true core is continuous off the collision point; no bound on its
spatial derivatives is used. -/
theorem ratio_core_contAt {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0<ε)
    {x : Pos} (hx : x≠0) : ContinuousAt (coreForce ζ ε) x := by
  have hr : 0<‖x‖/ε := div_pos (norm_pos_iff.mpr hx) hε
  have hζc : ContinuousAt ζ (‖x‖/ε) := hζ.smooth.continuousOn.continuousAt (Ici_mem_nhds hr)
  have hg : ContinuousAt (coreProfile ζ) (‖x‖/ε) := by
    unfold coreProfile
    exact (hζc.mul (continuousAt_id.rpow_const (Or.inl hr.ne'))).add
      ((continuousAt_const.sub hζc).mul (continuousAt_id.rpow_const (Or.inl hr.ne')))
  have hprof : ContinuousAt (fun y : Pos => coreProfile ζ (‖y‖/ε)) x :=
    ContinuousAt.comp (f := fun y : Pos => ‖y‖/ε) hg (continuous_norm.div_const ε).continuousAt
  have hc : ContinuousAt (fun y : Pos => (ε^(-2:ℝ)*coreProfile ζ (‖y‖/ε)) • (‖y‖⁻¹•y)) x :=
    (continuousAt_const.mul hprof).smul ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id)
  refine hc.congr ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp [coreForce,hy]

theorem ratio_physical_core_cont {N : ℕ} (E : Env) (Z : ℝ → Config N) (hZ : E.Solution Z)
    (hζ : Cutoff E.ζ) (hε : 0<E.ε N) (i k : Fin N) (hik : i≠k) :
    Continuous (fun t => E.K N ((Z t i).1-(Z t k).1)) := by
  have hZc := continuous_iff_continuousAt.mpr fun t => (hZ.2 t).continuousAt
  rw [continuous_iff_continuousAt]
  intro t
  have hx : (Z t i).1-(Z t k).1≠0 := sub_ne_zero.mpr (hZ.1 t i k hik)
  exact ContinuousAt.comp (f:=fun t => (Z t i).1-(Z t k).1) (ratio_core_contAt hζ hε hx) (((continuous_fst.comp ((continuous_apply i).comp hZc)).sub
    (continuous_fst.comp ((continuous_apply k).comp hZc))).continuousAt)

theorem ratio_inner_cont {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) (hZ : E.Solution Z)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hζ : Cutoff E.ζ) (he : 0<E.ε N) (i k : Fin N) (hik : i≠k) :
    Continuous (fun t => ratioInnerForce χ I E ((Z t i).1-(Z t k).1)) := by
  have hZc := continuous_iff_continuousAt.mpr fun t => (hZ.2 t).continuousAt
  have hc : Continuous (fun t => ‖(Z t i).1-(Z t k).1‖) :=
    (((continuous_fst.comp ((continuous_apply i).comp hZc)).sub
      (continuous_fst.comp ((continuous_apply k).comp hZc))).norm)
  exact (hχ.smooth.continuous.comp (hc.div_const _)).smul (ratio_physical_core_cont E Z hZ hζ he i k hik)

theorem ratio_ref_field_cont {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) (pad Cf cf : ℝ)
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (back : Bool) (i : Fin N) :
    ContinuousOn (fun t => RepulsiveChaos.E E.f t (I.ref E Z back t i).1) (Icc I.a I.b) := by
  let k := fun t : ℝ => max I.a (min t I.b)
  have hkc : Continuous k := continuous_const.max (continuous_id.min continuous_const)
  have hkm (t : ℝ) : k t∈Icc I.a I.b := ⟨le_max_left _ _,max_le ht.order (min_le_right _ _)⟩
  have hclamp := dns_reference_clamped_field hE.data k hkc (fun t => miss_padded hE ht (hkm t))
  have hc := hclamp.comp_continuousOn (continuousOn_id.prodMk (miss_ref_cont I E Z hE ht back i).fst)
  apply hc.congr
  intro t ht₁
  have heq : k t=t := by simp [k,min_eq_left ht₁.2,max_eq_right ht₁.1]
  change RepulsiveChaos.E E.f t (I.ref E Z back t i).1 = RepulsiveChaos.E E.f (k t) (I.ref E Z back t i).1
  rw [heq]

set_option maxHeartbeats 600000 in
/-- Duhamel formula for a single target, separated into exterior
displacement and the individual inner-force contributions. -/
theorem ratio_target_duhamel {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (pad Cf cf : ℝ) (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (he : 0<E.ε N) (hd : 0<I.d) (back : Bool)
    (i : Fin N) (t : ℝ) (ht₁ : t∈Icc I.a I.b) :
    (Z t i).1-(I.ref E Z back t i).1 =
      (∫ v in (I.from' back)..t, (t-v) • (∑ k ∈ univ.erase i, charge N •
        outForce χ E.ζ (E.ε N) I.d ((Z v i).1-(Z v k).1) - RepulsiveChaos.E E.f v (I.ref E Z back v i).1)) +
      ∑ k∈univ.erase i, ∫ v in (I.from' back)..t, (t-v) •
        (charge N • ratioInnerForce χ I E ((Z v i).1-(Z v k).1)) := by
  let s := I.from' back
  let X := fun v => (Z v i).1-(I.ref E Z back v i).1
  let V := fun v => (Z v i).2-(I.ref E Z back v i).2
  let A := fun v => ∑ k∈univ.erase i, charge N • E.K N ((Z v i).1-(Z v k).1)-RepulsiveChaos.E E.f v (I.ref E Z back v i).1
  have hs := miss_from_mem ht back
  have hwin := miss_padded hE ht
  have hzD (v : ℝ) : HasDerivAt (fun w => Z w i) (newtonField E.ζ E.β (Z v) i) v :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N => Phase) i).hasFDerivAt.comp_hasDerivAt v (hZ.2 v)
  have hXd (v : ℝ) (hv : v∈Icc I.a I.b) : HasDerivAt X (V v) v :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hzD v)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hE.flow.deriv s (hwin hs) v (hwin hv) (Z s i)))
  have hVd (v : ℝ) (hv : v∈Icc I.a I.b) : HasDerivAt V (A v) v := by
    have h := ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hzD v)).sub
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hE.flow.deriv s (hwin hs) v (hwin hv) (Z s i)))
    change HasDerivAt V (newtonForce E.ζ E.β (Z v) i-RepulsiveChaos.E E.f v (I.ref E Z back v i).1) v at h
    rw [newtonForce, CoulombCutoff.particleForce, Finset.smul_sum] at h
    exact h
  have hAc : ContinuousOn A (Icc I.a I.b) := by
    apply ContinuousOn.sub _ (ratio_ref_field_cont I E Z pad Cf cf hE ht back i)
    apply continuousOn_finsetSum
    intro k hk
    exact ((ratio_physical_core_cont E Z hZ hE.cut he i k (ne_of_mem_erase hk).symm).const_smul (charge N)).continuousOn
  let B := fun v => X v+(t-v)•V v
  have hBd (v : ℝ) (hv : v∈Icc I.a I.b) : HasDerivAt B ((t-v)•A v) v := by
    have h1 : HasDerivAt (fun w : ℝ => t-w) (-1) v := by simpa [Pi.sub_def,id_def] using (hasDerivAt_const v t).sub (hasDerivAt_id v)
    simpa [B,Pi.add_def,Pi.smul_def,add_assoc,add_left_comm,add_comm] using (hXd v hv).add (h1.smul (hVd v hv))
  have hsub : uIcc s t ⊆ Icc I.a I.b := uIcc_subset_Icc hs ht₁
  have hc : ContinuousOn (fun v => (t-v)•A v) (Icc I.a I.b) := (continuousOn_const.sub continuousOn_id).smul hAc
  have hi : (∫ v in s..t, (t-v)•A v) = B t-B s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv => hBd v (hsub hv)) ((hc.mono hsub).intervalIntegrable)
  have hself : I.ref E Z back s i=Z s i := hE.flow.self s (hwin hs) (Z s i)
  have h0 : X s=0 ∧ V s=0 := by simp [X,V,hself]
  have htB : B t=X t := by simp [B]
  have hsB : B s=0 := by simp [B,h0.1,h0.2]
  rw [htB,hsB,sub_zero] at hi
  change X t=_
  rw [←hi]
  let ext := fun v => ∑ k∈univ.erase i,charge N•outForce χ E.ζ (E.ε N) I.d ((Z v i).1-(Z v k).1)-RepulsiveChaos.E E.f v (I.ref E Z back v i).1
  let inner := fun k v => (t-v)•(charge N•ratioInnerForce χ I E ((Z v i).1-(Z v k).1))
  have heq (v : ℝ) : (t-v)•A v = (t-v)•ext v + ∑ k∈univ.erase i,inner k v := by
    unfold A ext inner outForce ratioInnerForce Env.K
    simp only [smul_sub,Finset.smul_sum,Finset.sum_sub_distrib]
    abel
  have hi_inner (k : Fin N) (hk : k∈univ.erase i) : IntervalIntegrable (inner k) volume s t :=
    (((continuous_const.sub continuous_id).smul ((ratio_inner_cont I E Z hZ χ hχ hE.cut he i k (ne_of_mem_erase hk).symm).const_smul (charge N))).intervalIntegrable _ _)
  have hExt : ContinuousOn (fun v => (t-v)•ext v) (Icc I.a I.b) := by
    have hZc := continuous_iff_continuousAt.mpr fun v => (hZ.2 v).continuousAt
    have hk := miss_out_cont χ E.ζ hχ hE.cut (E.ε N) I.d he hd
    apply (continuousOn_const.sub continuousOn_id).smul
    apply ContinuousOn.sub _ (ratio_ref_field_cont I E Z pad Cf cf hE ht back i)
    apply continuousOn_finsetSum
    intro k hk'
    have hcont : Continuous (fun v => (Z v i).1-(Z v k).1) := (continuous_fst.comp ((continuous_apply i).comp hZc)).sub (continuous_fst.comp ((continuous_apply k).comp hZc))
    exact ((hk.comp hcont).const_smul (charge N)).continuousOn
  have hSum : IntervalIntegrable (fun v => ∑ k∈univ.erase i,inner k v) volume s t := by
    convert IntervalIntegrable.sum (Finset.univ.erase i) hi_inner using 1
    funext v
    simp only [Finset.sum_apply]
  simp_rw [heq]
  rw [intervalIntegral.integral_add ((hExt.mono hsub).intervalIntegrable) hSum,
    intervalIntegral.integral_finsetSum hi_inner]
end ChaosF.Proofs
