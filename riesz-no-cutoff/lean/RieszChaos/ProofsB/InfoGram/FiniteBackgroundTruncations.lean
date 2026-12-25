module

public import RieszChaos.ProofsB.InfoGram.FiniteAmplitudeEnvelope
public import RieszChaos.ProofsB.InfoGram.FiniteDyadicAmplitudes
public import RieszChaos.ProofsB.Dense.ProfilePicardInput

/-! # Uniform smooth approximants for a finite-order perturbation background -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped ContDiff Topology

noncomputable def finiteGridTruncation (R : ℝ) (m : ℕ→ℕ) (hm : ∀ j,2≤m j) (a : ℕ→ℝ)
    (p : DenseGridParams R m) (n : ℕ) : CbSmoothProfile :=
  ∑ j∈Finset.range n,denseClippedGridBlock R (m j) (by have := hm j; omega) (a j) (p j)

noncomputable def finiteCoulombSine : CbSmoothProfile := by
  let P := denseSineProjection
  refine ⟨Real.sin ∘ P,Real.contDiff_sin.comp P.contDiff,fun d=>?_⟩
  refine ⟨(max 1 ‖P‖)^d,by positivity,fun z=>?_⟩
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right P Real.contDiff_sin z le_rfl]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_mul ((w1_trig_iterated_bound d).1 _) (pow_le_pow_left₀
      (norm_nonneg _) (le_max_right _ _) d) (by positivity) (by norm_num)).trans_eq (one_mul _))

theorem finite_coulomb_sine_jet_bound (d : ℕ) (z : Phase) :
    ‖iteratedFDeriv ℝ d (finiteCoulombSine : Phase→ℝ) z‖≤(max 1 ‖denseSineProjection‖)^d := by
  let P := denseSineProjection
  change ‖iteratedFDeriv ℝ d (Real.sin ∘ P) z‖≤_
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right P Real.contDiff_sin z le_rfl]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_mul ((w1_trig_iterated_bound d).1 _) (pow_le_pow_left₀
      (norm_nonneg _) (le_max_right _ _) d) (by positivity) (by norm_num)).trans_eq (one_mul _))

noncomputable def finiteCoulombProfileBallRadius : ℝ :=
  1+∑ d∈Finset.range 17,(2*denseGridBumpBound d+(max 1 ‖denseSineProjection‖)^d)

theorem finite_coulomb_profile_ball_radius_pos : 0<finiteCoulombProfileBallRadius := by
  unfold finiteCoulombProfileBallRadius
  exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun d _=>by positivity [dense_grid_bump_bound_nonneg d])

set_option maxHeartbeats 900000 in
theorem finite_grid_truncation_bounds {M : ℕ} (hM : 6≤M) (R : ℝ) (m : ℕ→ℕ)
    (hm : ∀ j,2^(j+1)≤m j) :
    let hm' (j : ℕ) : 2≤m j := (Nat.pow_le_pow_right (by norm_num) (show 1≤j+1 by omega)).trans (hm j)
    let a (j : ℕ) := (m j:ℝ)^(-(M+25:ℝ))
    ∃ e : ℕ→ℝ,(∀ n,0≤e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ p n,
        (finiteGridTruncation R m hm' a p n+finiteCoulombSine)∈profileOA finiteCoulombProfileBallRadius ∧
        ∀ z,|finiteGridBackground R m hm' a p z-(finiteGridTruncation R m hm' a p n : Phase→ℝ) z|≤e n := by
  intro hm' a
  let W (d j : ℕ) := 2*a j*denseGridBumpBound d*(m j:ℝ)^(3+d)
  have hW d j : 0≤W d j := by
    unfold W
    have hmp : 0<(m j:ℝ) := by exact_mod_cast (show 0<m j from zero_lt_two.trans_le (hm' j))
    positivity [dense_grid_bump_bound_nonneg d]
  have hs (d : ℕ) (hd : d≤M+10) : Summable (W d) := finite_dyadic_amplitudes_summable M m hm d hd
  let e (n : ℕ) := (∑' j,W 0 j)-(∑ j∈Finset.range n,W 0 j)
  have he (n : ℕ) : 0≤e n := sub_nonneg_of_le
    ((hs 0 (by omega)).sum_le_tsum _ (fun j _=>hW 0 j))
  have helim : Tendsto e atTop (𝓝 0) := by
    have H : Tendsto (fun _ : ℕ=>(∑' j,W 0 j)) atTop (𝓝 (∑' j,W 0 j)) := tendsto_const_nhds
    simpa only [sub_self,e] using H.sub (hs 0 (by omega)).hasSum.tendsto_sum_nat
  refine ⟨e,he,helim,?_⟩
  intro p n
  let b (j : ℕ) := denseClippedGridBlock R (m j) (by have := hm' j; omega) (a j) (p j)
  have hB (d j : ℕ) : ‖dense_profile_jets (b j) d‖ ≤ W d j :=
    dense_clipped_grid_jet R (m j) (by have := hm' j; omega) (by positivity) (p j) d
  have hh (d : ℕ) (hd : d≤16) :
      cbDerivSup d (finiteGridTruncation R m hm' a p n+finiteCoulombSine) ≤
        2*denseGridBumpBound d+(max 1 ‖denseSineProjection‖)^d := by
    apply (cbDerivSup_add_le _ _ _).trans
    refine add_le_add ?_ (cbDerivSup_le (finite_coulomb_sine_jet_bound d))
    apply cbDerivSup_le
    intro z
    have hz := BoundedContinuousFunction.norm_coe_le_norm
      (dense_profile_jets (finiteGridTruncation R m hm' a p n) d) z
    refine hz.trans ?_
    change ‖dense_profile_jet_hom d (∑ j∈Finset.range n,b j)‖≤_
    rw [map_sum]
    have H := norm_sum_le (Finset.range n) (fun j=>dense_profile_jet_hom d (b j))
    refine (H.trans (Finset.sum_le_sum (fun j _=>hB d j))).trans ?_
    exact ((hs d (by omega)).sum_le_tsum _ (fun j _=>hW d j)).trans
      (finite_dyadic_envelope_sum M m hm d (by omega))
  refine ⟨?_,?_⟩
  · change cbNorm16 _ < finiteCoulombProfileBallRadius
    change (∑ d∈Finset.range 17, cbDerivSup d _) <
      1+∑ d∈Finset.range 17,(2*denseGridBumpBound d+(max 1 ‖denseSineProjection‖)^d)
    have H := Finset.sum_le_sum (fun d (hd : d∈Finset.range 17)=>hh d (by have := Finset.mem_range.mp hd; omega))
    exact H.trans_lt (by linarith)
  · intro z
    let f (j : ℕ) := (b j : Phase→ℝ) z
    have hN j : ‖f j‖≤W 0 j := by
      have h := (BoundedContinuousFunction.norm_coe_le_norm (dense_profile_jets (b j) 0) z).trans (hB 0 j)
      simpa only [dense_profile_jets_apply,norm_iteratedFDeriv_zero] using h
    have hF : Summable f := ((hs 0 (by omega)).of_nonneg_of_le (fun _=>norm_nonneg _) hN).of_norm
    have H := hF.sum_add_tsum_compl (s:=Finset.range n)
    have H' := (hs 0 (by omega)).sum_add_tsum_compl (s:=Finset.range n)
    have hEq : (finiteGridTruncation R m hm' a p n : Phase→ℝ) z=∑ j∈Finset.range n,f j := by
      unfold finiteGridTruncation
      have H (I : Finset ℕ) : (↑(∑ j∈I,b j) : Phase→ℝ) z=∑ j∈I,f j := by
        classical
        induction I using Finset.induction_on with
        | empty => rfl
        | @insert j I hj ih =>
          rw [Finset.sum_insert hj,Finset.sum_insert hj]
          change f j+(↑(∑ j∈I,b j) : Phase→ℝ) z=_
          rw [ih]
      exact H _
    rw [hEq]
    change |(∑' j,f j)-(∑ j∈Finset.range n,f j)|≤e n
    rw [←H,add_sub_cancel_left]
    let I : Set ℕ := (↑(Finset.range n):Set ℕ)ᶜ
    have heq : e n=∑' j : I,W 0 j.1 := by
      unfold e
      rw [←H',add_sub_cancel_left]
    rw [heq,←Real.norm_eq_abs]
    have hs' : Summable (fun j : I=>W 0 j.1) := (hs 0 (by omega)).subtype (fun j => j ∈ I)
    have hf' : Summable (fun j : I=>‖f j.1‖) :=
      hs'.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>hN j.1)
    exact (norm_tsum_le_tsum_norm hf').trans (hf'.tsum_le_tsum (fun j=>hN j.1) hs')

theorem finite_coulomb_truncation_initial {b : CbSmoothProfile} :
    w1PerturbDatum 1 (b:Phase→ℝ) (fun _ _=>0) (0:ParameterSpace 0) =
      normalizedExpDensity (b+finiteCoulombSine) := by
  rw [←dense_picard_initial (b+finiteCoulombSine) (0:ParameterSpace 0)]
  congr 1
  funext z
  change (b:Phase→ℝ) z=(b:Phase→ℝ) z+Real.sin (denseSineProjection z)-Real.sin (denseSineProjection z)
  ring

end RieszChaos.ProofsB
