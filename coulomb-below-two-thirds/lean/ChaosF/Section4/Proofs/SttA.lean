module

public import ChaosF.Section4.Proofs.SttDefs
public import ChaosF.Section4.Proofs.PointwiseContinuity
public import ChaosF.Section4.Proofs.MissContinuous
public import ChaosF.Section6.Proofs.RestoreCoreRegular
public import RepulsiveChaos.Likelihood.TransportProof
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelTime

/-! # `signed_to_triple`, P1: the exact identity (Taylor's formula with integral remainder for `X_i - \bar X_i`) -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S4

variable {N : ℕ}

theorem stt_nearK_cont {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (hε : 0 < E.ε N) :
    Continuous (nearK E χ N) := by
  unfold nearK radialForce
  exact (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul (pointwise_core_cont hE.cut hε)

theorem stt_nearK_contDiffAt {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (hε : 0 < E.ε N)
    {x : Pos} (hx : x ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (nearK E χ N) x := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => ‖z‖ / scTau N) x := (contDiffAt_norm ℝ hx).div_const _
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => χ (‖z‖ / scTau N)) x :=
    ContDiffAt.comp x (hχ.smooth.contDiffAt) h1
  exact h2.smul (ChaosF.S6.restore_core_contDiffAt hE.cut hε hx)

/-- The cut derivative `D^♯K` is continuous everywhere. -/
theorem stt_sharp_cont {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (hε : 0 < E.ε N)
    {r : ℝ} (hr : 0 < r) : Continuous (fun y : Pos => (1 - χ (‖y‖ / r)) • fderiv ℝ (nearK E χ N) y) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y = 0
  · have h : (fun y : Pos => (1 - χ (‖y‖ / r)) • fderiv ℝ (nearK E χ N) y) =ᶠ[nhds y] fun _ => 0 := by
      have h1 : ∀ᶠ z in nhds y, ‖z‖ < r := by
        subst hy
        exact (continuous_norm.tendsto (0 : Pos)).eventually_lt_const (by simpa using hr)
      filter_upwards [h1] with z hz
      rw [hχ.inner _ ((div_le_one hr).2 hz.le), sub_self]
      ext v
      simp
    exact continuousAt_const.congr h.symm
  · have h1 : ContinuousAt (fun y : Pos => 1 - χ (‖y‖ / r)) y :=
      (continuous_const.sub (hχ.smooth.continuous.comp (continuous_norm.div_const _))).continuousAt
    have h2 : ContinuousAt (fderiv ℝ (nearK E χ N)) y :=
      (stt_nearK_contDiffAt hE hχ hε hy).continuousAt_fderiv (by simp)
    exact h1.smul h2

theorem stt_ref_cont {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (Z : ℝ → Config N) (I : Step N) (ht : I.InTime E.T)
    (back : Bool) (i : Fin N) : ContinuousOn (fun u => I.ref E Z back u i) (Icc I.a I.b) :=
  miss_ref_cont I E Z hE ht back i

theorem stt_sub_window {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T) :
    Icc I.a I.b ⊆ paddedWindow E.T pad := by
  intro u hu
  have hp := hE.data.pad_pos
  exact ⟨by linarith [hu.1, ht.start], by linarith [hu.2, ht.stop]⟩

theorem stt_from_mem {E : Env} (I : Step N) (ht : I.InTime E.T) (back : Bool) : I.from' back ∈ Icc I.a I.b := by
  cases back <;> simp [Step.from', ht.order]

/-- The integrand of `∑∫H·W` is continuous when `W` is. -/
theorem stt_H_cont {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (hε : 0 < E.ε N)
    (hN : 2 ≤ N) (Z : ℝ → Config N) (I : Step N) (ht : I.InTime E.T) (back : Bool) (i j : Fin N) (w : ℝ → Pos)
    (hw : ContinuousOn w (Icc I.a I.b)) :
    ContinuousOn (fun t => Step.Hform N E χ (nearK E χ N) (stt_r E N) t
      (I.path E back t (Z (I.from' back) i)) (I.path E back t (Z (I.from' back) j)) (w t)) (Icc I.a I.b) := by
  have hr : 0 < stt_r E N := by
    unfold stt_r powScale
    exact mul_pos hε (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _)
  have hz (k : Fin N) : ContinuousOn (fun t => I.path E back t (Z (I.from' back) k)) (Icc I.a I.b) := stt_ref_cont hE Z I ht back k
  have hs (k : Fin N) : ContinuousOn (fun t => E.s t (I.path E back t (Z (I.from' back) k))) (Icc I.a I.b) := by
    have h := hE.vel.cont
    exact h.comp (continuousOn_id.prodMk (hz k)) fun t ht' => ⟨stt_sub_window hE I ht ht', mem_univ _⟩
  have hy : ContinuousOn (fun t => (I.path E back t (Z (I.from' back) i)).1 - (I.path E back t (Z (I.from' back) j)).1) (Icc I.a I.b) :=
    (hz i).fst.sub (hz j).fst
  have hD := (stt_sharp_cont hE hχ hε hr).comp_continuousOn hy
  have h := ((hs i).sub (hs j)).inner (𝕜 := ℝ) (hD.clm_apply hw)
  simp only [Step.Hform_eq_vel]
  refine (continuousOn_const (c := charge N)).mul (h.congr fun t _ => ?_)
  simp only [Function.comp_apply, Pi.sub_apply]
  rw [show ((1 - χ (‖(I.path E back t (Z (I.from' back) i)).1 - (I.path E back t (Z (I.from' back) j)).1‖ / stt_r E N)) •
      fderiv ℝ (nearK E χ N) ((I.path E back t (Z (I.from' back) i)).1 - (I.path E back t (Z (I.from' back) j)).1)) (w t) =
    (1 - χ (‖(I.path E back t (Z (I.from' back) i)).1 - (I.path E back t (Z (I.from' back) j)).1‖ / stt_r E N)) •
      (fderiv ℝ (nearK E χ N) ((I.path E back t (Z (I.from' back) i)).1 - (I.path E back t (Z (I.from' back) j)).1) (w t)) from rfl,
    real_inner_smul_right]

theorem stt_duh_cont (I : Step N) {E : Env} (ht : I.InTime E.T) (back : Bool) (F : ℝ → Pos) (hF : ContinuousOn F (Icc I.a I.b)) :
    ContinuousOn (stt_duh I back F) (Icc I.a I.b) := by
  have hu : uIcc I.a I.b = Icc I.a I.b := uIcc_of_le ht.order
  have hf : I.from' back ∈ uIcc I.a I.b := hu ▸ stt_from_mem I ht back
  have hF' : ContinuousOn (fun v => v • F v) (Icc I.a I.b) := continuousOn_id.smul hF
  have h1 := intervalIntegral.continuousOn_primitive_interval' (hF.intervalIntegrable_of_Icc (μ := volume) ht.order) hf
  have h2 := intervalIntegral.continuousOn_primitive_interval' (hF'.intervalIntegrable_of_Icc (μ := volume) ht.order) hf
  rw [hu] at h1 h2
  refine ((continuousOn_id.smul h1).sub h2).congr fun t htm => ?_
  have hsub : uIcc (I.from' back) t ⊆ Icc I.a I.b := hu ▸ uIcc_subset_uIcc hf (hu.symm ▸ htm)
  unfold stt_duh
  simp only [Pi.sub_apply, Pi.smul_apply', id]
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub]
  · exact intervalIntegral.integral_congr fun v _ => sub_smul _ _ _
  · exact ((hF.mono hsub).intervalIntegrable).smul t
  · exact (hF'.mono hsub).intervalIntegrable

/-- Taylor's formula with integral remainder. -/
theorem stt_taylor_two (y y' y'' : ℝ → Pos) (t₀ t : ℝ) (h0 : y t₀ = 0) (h0' : y' t₀ = 0)
    (h1 : ∀ v ∈ uIcc t₀ t, HasDerivAt y (y' v) v) (h2 : ∀ v ∈ uIcc t₀ t, HasDerivAt y' (y'' v) v)
    (hc : ContinuousOn y'' (uIcc t₀ t)) : y t = ∫ v in t₀..t, (t - v) • y'' v := by
  have hd : ∀ v ∈ uIcc t₀ t, HasDerivAt (fun v => y v + (t - v) • y' v) ((t - v) • y'' v) v := by
    intro v hv
    have h := (h1 v hv).add (((hasDerivAt_const v t).sub (hasDerivAt_id v)).smul (h2 v hv))
    refine h.congr_deriv ?_
    simp only [zero_sub, Pi.sub_apply, id, neg_smul, one_smul]
    abel
  have hi : IntervalIntegrable (fun v => (t - v) • y'' v) volume t₀ t :=
    ((continuousOn_const.sub continuousOn_id).smul hc).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, sub_self, zero_smul, add_zero, h0, h0', smul_zero, add_zero, sub_zero]

/-- The row of the exterior impulse used in the triple sum. -/
noncomputable def stt_Fout (E : Env) (χ : ℝ → ℝ) (Z : ℝ → Config N) (I : Step N) (back : Bool) (i j : Fin N) (v : ℝ) : Pos :=
  outRow (outForce χ E.ζ (E.ε N) (Step.dFlat N)) E.f v (fun k => I.path E back v (Z (I.from' back) k)) ((univ.erase i).erase j) i

theorem stt_split (E : Env) (χ : ℝ → ℝ) (Z : ℝ → Config N) (I : Step N) (back : Bool) (hN : 2 ≤ N) (i j : Fin N) (hij : j ≠ i) (v : ℝ) :
    charge N • (∑ k ∈ univ.erase i, E.K N ((Z v i).1 - (Z v k).1)) - ChaosF.E E.f v (I.ref E Z back v i).1 =
      stt_Fsrc E Z i j v + stt_Fin E χ Z i j v + stt_Fext E χ Z I back i j v + stt_Fout E χ Z I back i j v -
        stt_Fmean E Z I back i v := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij, mem_univ _⟩
  have hi : i ∉ (univ.erase i).erase j := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
  have hcard : (((univ.erase i).erase j).card : ℝ) = (N : ℝ) - 2 := by
    rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.sub_sub, Nat.cast_sub hN]
    norm_num
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hrow : stt_Fout E χ Z I back i j v = (∑ k ∈ (univ.erase i).erase j, charge N •
        outForce χ E.ζ (E.ε N) (Step.dFlat N) ((I.ref E Z back v i).1 - (I.ref E Z back v k).1)) -
      ((N : ℝ) - 2) • stt_Fmean E Z I back i v := by
    unfold stt_Fout outRow
    rw [erase_eq_of_notMem hi, sum_sub_distrib, sum_const, ← hcard, Nat.cast_smul_eq_nsmul]
    rfl
  have hmean : ChaosF.E E.f v (I.ref E Z back v i).1 = ((N : ℝ) - 2) • stt_Fmean E Z I back i v + stt_Fmean E Z I back i v := by
    unfold stt_Fmean
    rw [smul_smul, ← add_smul]
    have h : ((N : ℝ) - 2) * ((N : ℝ) - 1)⁻¹ + ((N : ℝ) - 1)⁻¹ = 1 := by
      field_simp
      ring
    rw [h, one_smul]
  have hsum : ∑ k ∈ (univ.erase i).erase j, charge N • E.K N ((Z v i).1 - (Z v k).1) =
      stt_Fin E χ Z i j v + stt_Fext E χ Z I back i j v +
        ∑ k ∈ (univ.erase i).erase j, charge N •
          outForce χ E.ζ (E.ε N) (Step.dFlat N) ((I.ref E Z back v i).1 - (I.ref E Z back v k).1) := by
    unfold stt_Fin stt_Fext
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← smul_add, ← smul_add]
    congr 1
    have h : radialForce χ (E.K N) (Step.dFlat N / 4) ((Z v i).1 - (Z v k).1) +
        outForce χ E.ζ (E.ε N) (Step.dFlat N) ((Z v i).1 - (Z v k).1) = E.K N ((Z v i).1 - (Z v k).1) :=
      add_sub_cancel _ _
    rw [← h]
    abel
  rw [smul_sum, ← sum_erase_add _ _ hj, hsum, hrow, hmean]
  unfold stt_Fsrc
  abel

/-- **P1**. -/
theorem stt_identity (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (pad Cf cf : ℝ) : stt_Identity χ pad Cf cf := by
  intro N E hE I ht hh hN hε Z hZ back S
  have hw : Icc I.a I.b ⊆ paddedWindow E.T pad := stt_sub_window hE I ht
  have hfm : I.from' back ∈ Icc I.a I.b := stt_from_mem I ht back
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZ.2 t).continuousAt
  have hzc (k : Fin N) : Continuous (fun v => (Z v k).1) := ((continuous_apply k).comp hZc).fst
  have hrc (k : Fin N) : ContinuousOn (fun v => (I.ref E Z back v k).1) (Icc I.a I.b) := (stt_ref_cont hE Z I ht back k).fst
  have hK : Continuous (E.K N) := pointwise_core_cont hE.cut hε
  have hKin : Continuous (radialForce χ (E.K N) (Step.dFlat N / 4)) := by
    unfold radialForce
    exact (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK
  have hKout : Continuous (outForce χ E.ζ (E.ε N) (Step.dFlat N)) := by
    change Continuous (fun x => E.K N x - radialForce χ (E.K N) (Step.dFlat N / 4) x)
    exact hK.sub hKin
  have hmc (i : Fin N) : ContinuousOn (stt_Fmean E Z I back i) (Icc I.a I.b) :=
    by
      intro v hv
      exact (pointwise_field_cont hE I ht back Z i v hv).const_smul (((N : ℝ) - 1)⁻¹)
  have hsc (i j : Fin N) : ContinuousOn (stt_Fsrc E Z i j) (Icc I.a I.b) :=
    ((hK.comp ((hzc i).sub (hzc j))).const_smul (charge N)).continuousOn
  have hic (i j : Fin N) : ContinuousOn (stt_Fin E χ Z i j) (Icc I.a I.b) :=
    (continuous_finsetSum _ fun k _ => (hKin.comp ((hzc i).sub (hzc k))).const_smul (charge N)).continuousOn
  have hec (i j : Fin N) : ContinuousOn (stt_Fext E χ Z I back i j) (Icc I.a I.b) :=
    continuousOn_finsetSum _ fun k _ => ((hKout.comp ((hzc i).sub (hzc k))).continuousOn.sub
      (hKout.comp_continuousOn ((hrc i).sub (hrc k)))).const_smul (charge N)
  have hoc (i j : Fin N) : ContinuousOn (stt_Fout E χ Z I back i j) (Icc I.a I.b) := by
    unfold stt_Fout outRow
    refine continuousOn_finsetSum _ fun k _ => ?_
    refine ContinuousOn.sub ?_ (hmc i)
    exact (hKout.comp_continuousOn ((hrc i).sub (hrc k))).const_smul (charge N)
  -- the deviation of the positions
  have hdev (i j : Fin N) (hij : j ≠ i) (t : ℝ) (htm : t ∈ Icc I.a I.b) :
      (Z t i).1 - (I.ref E Z back t i).1 = stt_duh I back (stt_Fsrc E Z i j) t + stt_duh I back (stt_Fin E χ Z i j) t +
        stt_duh I back (stt_Fext E χ Z I back i j) t + stt_duh I back (stt_Fout E χ Z I back i j) t -
        stt_duh I back (stt_Fmean E Z I back i) t := by
    have hsub : uIcc (I.from' back) t ⊆ Icc I.a I.b := uIcc_subset_Icc hfm htm
    let F := fun v => charge N • (∑ k ∈ univ.erase i, E.K N ((Z v i).1 - (Z v k).1)) - ChaosF.E E.f v (I.ref E Z back v i).1
    have hFc : ContinuousOn F (uIcc (I.from' back) t) :=
      ((continuous_finsetSum _ fun k _ => hK.comp ((hzc i).sub (hzc k))).const_smul (charge N)).continuousOn.sub
        ((pointwise_field_cont hE I ht back Z i).mono hsub)
    have hZd (v : ℝ) := hasDerivAt_pi.1 (hZ.2 v) i
    have hrd (v : ℝ) (hv : v ∈ uIcc (I.from' back) t) := hE.flow.deriv (I.from' back) (hw hfm) v (hw (hsub hv)) (Z (I.from' back) i)
    have hself : I.ref E Z back (I.from' back) i = Z (I.from' back) i := hE.flow.self _ (hw hfm) _
    have hT := stt_taylor_two (fun v => (Z v i).1 - (I.ref E Z back v i).1) (fun v => (Z v i).2 - (I.ref E Z back v i).2) F
      (I.from' back) t (by rw [hself, sub_self]) (by rw [hself, sub_self])
      (fun v hv => ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hZd v)).sub
        ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hrd v hv)))
      (fun v hv => ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hZd v)).sub
        ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hrd v hv))) hFc
    rw [hT]
    have hI (G : ℝ → Pos) (hG : ContinuousOn G (Icc I.a I.b)) :
        IntervalIntegrable (fun v => (t - v) • G v) volume (I.from' back) t :=
      ((continuousOn_const.sub continuousOn_id).smul (hG.mono hsub)).intervalIntegrable
    unfold stt_duh
    have h1 := hI _ (hsc i j)
    have h2 := hI _ (hic i j)
    have h3 := hI _ (hec i j)
    have h4 := hI _ (hoc i j)
    have h5 := hI _ (hmc i)
    rw [← intervalIntegral.integral_add h1 h2, ← intervalIntegral.integral_add (h1.add h2) h3,
      ← intervalIntegral.integral_add ((h1.add h2).add h3) h4, ← intervalIntegral.integral_sub (((h1.add h2).add h3).add h4) h5]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hs := stt_split E χ Z I back hN i j hij v
    change (t - v) • F v = _
    rw [show F v = _ from hs]
    simp only [smul_sub, smul_add]
  -- the triple sum
  have htri : I.tripleSum E χ (nearK E χ N) (E.ε N * powScale (-10350) N) (Step.dFlat N) back (fun _ _ => 1) (Z (I.from' back)) S =
      stt_sumH E χ Z I back S (fun i j => stt_duh I back (stt_Fout E χ Z I back i j)) := by
    unfold Step.tripleSum stt_sumH
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [one_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have he : I.h • (I.extImp E χ (Step.dFlat N) back (Z (I.from' back)) ((univ.erase i).erase j) t i).1 =
        stt_duh I back (stt_Fout E χ Z I back i j) t := by
      change I.h • (∫ u in (I.from' back)..t, ((t - u) / I.h) • stt_Fout E χ Z I back i j u) = _
      rw [← intervalIntegral.integral_smul]
      unfold stt_duh
      refine intervalIntegral.integral_congr fun u _ => ?_
      change I.h • (((t - u) / I.h) • stt_Fout E χ Z I back i j u) = _
      rw [smul_smul, mul_div_cancel₀ _ hh.ne']
    change I.h * _ = Step.Hform N E χ (nearK E χ N) (stt_r E N) t _ _ (stt_duh I back (stt_Fout E χ Z I back i j) t)
    rw [← he]
    simp only [Step.Hform_eq_vel]
    rw [map_smul, real_inner_smul_right]
    unfold stt_r
    ring
  -- linearity
  have hlin : stt_sumH E χ Z I back S (fun i _ t => (Z t i).1 - (I.ref E Z back t i).1) =
      stt_tSrc χ N E Z I back S + stt_tInn χ N E Z I back S + stt_tExt χ N E Z I back S +
        stt_sumH E χ Z I back S (fun i j => stt_duh I back (stt_Fout E χ Z I back i j)) - stt_tMean χ N E Z I back S := by
    unfold stt_tSrc stt_tInn stt_tExt stt_tMean stt_sumH
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (mem_erase.mp hj).1
    have hH (G : ℝ → Pos) (hG : ContinuousOn G (Icc I.a I.b)) :=
      (stt_H_cont hE hχ hε hN Z I ht back i j (stt_duh I back G)
        (stt_duh_cont I ht back G hG)).intervalIntegrable_of_Icc (μ := volume) ht.order
    have h1 := hH _ (hsc i j)
    have h2 := hH _ (hic i j)
    have h3 := hH _ (hec i j)
    have h4 := hH _ (hoc i j)
    have h5 := hH _ (hmc i)
    rw [← intervalIntegral.integral_add h1 h2, ← intervalIntegral.integral_add (h1.add h2) h3,
      ← intervalIntegral.integral_add ((h1.add h2).add h3) h4, ← intervalIntegral.integral_sub (((h1.add h2).add h3).add h4) h5]
    refine intervalIntegral.integral_congr fun t htm => ?_
    rw [uIcc_of_le ht.order] at htm
    rw [hdev i j hji t htm]
    simp only [Step.Hform_eq_vel]
    simp only [map_add, map_sub, inner_add_right, inner_sub_right]
    ring
  unfold stt_tAll stt_tLin
  rw [htri, hlin]
  ring

end ChaosF.Proofs
