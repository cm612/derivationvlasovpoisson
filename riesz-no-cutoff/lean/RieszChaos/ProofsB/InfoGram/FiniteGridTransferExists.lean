module

public import RieszChaos.ProofsB.InfoGram.FiniteGridTransfer
public import RieszChaos.ProofsB.InfoGram.FiniteBackgroundLogModulus
public import RieszChaos.ProofsB.VariantSub.GridBlockPosterior
public import RieszChaos.ProofsB.VariantSub.RestrictSmoothDatum
public import RieszChaos.ProofsB.VariantSub.FrameProfileContinuity

/-! # Finite regularity and smooth truncations on a common physical horizon -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped Topology ContDiff

set_option maxHeartbeats 2400000 in
theorem fixed_finite_grid_transfer_exists {M : ℕ} (hM : 6≤M)
    (S : ∀ N : ℕ, ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N)) :
    let A := finiteCoulombProfileBallRadius
    ∃ (T : ℝ) (X₀ : CbSmoothProfile → FixedDatumRaw), 0<T ∧ T≤1 ∧
      (∀ u∈profileOA A,fixedDatumInitial (X₀ u)=normalizedExpDensity u) ∧
      (∀ u∈profileOA A,IsSmoothFixedDatum T (X₀ u)) ∧
      ∀ (R : ℝ) (m : ℕ → ℕ), (∀ j,(2:ℕ)^(j+1) ≤ m j) →
      ∃ (X : DenseGridParams R m → FixedDatumRaw) (Y : ℕ → DenseGridParams R m → FixedDatumRaw)
        (v : ℕ → DenseGridParams R m → CbSmoothProfile),
        (∀ n p,v n p∈profileOA A) ∧ (∀ n p,Y n p=X₀ (v n p)) ∧ (∀ p,fixedDatumFlows (X p)=S) ∧
        Nonempty (FiniteGridTransfer M T R m (fun j=>(m j:ℝ)^(-(M+25:ℝ))) X Y) := by
  classical
  obtain ⟨χ,hχ⟩ := exists_variantTailCutoff
  obtain ⟨K,hK,hStab⟩ := variant_chart_stability
  let A := finiteCoulombProfileBallRadius
  have hA : 0<A := finite_coulomb_profile_ball_radius_pos
  obtain ⟨F,D,C₀,hD,hC₀,anchor,hAnchor,hActive⟩ :=
    fixed_finite_anchor_family hM hK hA.le hχ 1 finiteGridBounds
  let X₀ (u : CbSmoothProfile) : FixedDatumRaw := if hu : u∈profileOA (A+1) then
    (normalizedExpDensity u,(F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl ⟨u,hu⟩).density,S)
    else (normalizedExpDensity u,fun _=>normalizedExpDensity u,S)
  have inc (u : CbSmoothProfile) (hu : u∈profileOA A) : u∈profileOA (A+1) :=
    (show cbNorm16 u<A from hu).trans (lt_add_of_pos_right _ one_pos)
  have hX₀ (u : CbSmoothProfile) (hu : u∈profileOA (A+1)) : X₀ u=
    (normalizedExpDensity u,(F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl ⟨u,hu⟩).density,S) := dif_pos hu
  have hXd u (hu : u∈profileOA A) : IsSmoothFixedDatum F.T (X₀ u) := by
    rw [hX₀ u (inc u hu)]
    exact variant_smooth_fixed_of_constant (variant_frame_coulomb_smooth F S hS ⟨u,inc u hu⟩) hS
  refine ⟨F.T,X₀,F.T_pos,F.T_le_one,fun u hu=>congrArg fixedDatumInitial (hX₀ u (inc u hu)),hXd,?_⟩
  intro R m hm
  let hm' (j : ℕ) : (2:ℕ) ≤ m j := (Nat.pow_le_pow_right (by norm_num) (show 1≤j+1 by omega)).trans (hm j)
  let a (j : ℕ) := (m j:ℝ)^(-(M+25:ℝ))
  have ha (j : ℕ) : 0<a j := by
    unfold a
    positivity [show 0 < (m j:ℝ) by exact_mod_cast (zero_lt_two.trans_le (hm' j))]
  let B (p : DenseGridParams R m) := finiteGridBackground R m hm' a p
  let b (n : ℕ) (p : DenseGridParams R m) := finiteGridTruncation R m hm' a p n
  obtain ⟨hB,hBact⟩ := finite_dyadic_background_input M hM R m hm
  obtain ⟨hb,hbact⟩ := fixed_finite_truncation_w1_input M hM R m hm
  obtain ⟨e,he,he0,hApp⟩ := finite_grid_truncation_bounds hM R m hm
  let W (v : Phase → ℝ) := w1PerturbDatum 1 v (fun _ _=>0) (0:ParameterSpace 0)
  let P (p : DenseGridParams R m) := anchor (B p) (hB p)
  let Q (n : ℕ) (p : DenseGridParams R m) := anchor (b n p) (hb p n)
  let X (p : DenseGridParams R m) : FixedDatumRaw := (W (B p),(P p).density,S)
  let Y (n : ℕ) (p : DenseGridParams R m) : FixedDatumRaw := (W (b n p),(Q n p).density,S)
  have hX p : IsFiniteFixedDatum M F.T (X p) := (hAnchor (B p) (hB p)).2.2.2 S hS
  have hv (n : ℕ) (p : DenseGridParams R m) : b n p+finiteCoulombSine∈profileOA (A+1) := by
    exact inc _ (hApp p n).1
  let v (n : ℕ) (p : DenseGridParams R m) : profileOA (A+1) := ⟨b n p+finiteCoulombSine,hv n p⟩
  let Q' (n : ℕ) (p : DenseGridParams R m) :=
    F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl (v n p)
  have hbW n p : W (b n p)=normalizedExpDensity (v n p) := finite_coulomb_truncation_initial
  have hQ n p : (Q n p).density=(Q' n p).density := by
    have H := variant_picard_fiber_uniqueness (Q n p).picard (Q' n p).picard
      (mem_univ (0:ParameterSpace 0)) (mem_univ (0:ParameterSpace 0)) (hbW n p) F.R_nonneg
    funext t z
    change W (b n p) ((Q n p).picard.inverse 0 t z)=normalizedExpDensity (v n p) ((Q' n p).picard.inverse 0 t z)
    rw [H,hbW]
  have hYeq n p : Y n p=X₀ (b n p+finiteCoulombSine) := by
    rw [hX₀ _ (hv n p)]
    unfold Y; rw [hbW,hQ]
  have hY n p : IsSmoothFixedDatum F.T (Y n p) := hYeq n p ▸ hXd _ (hApp p n).1
  have hYc n t : Continuous (fun q : DenseGridParams R m × Phase => fixedDatumProfile (Y n q.1) t q.2) := by
    have hvc : Continuous (v n) := by
      apply Continuous.subtype_mk
      apply Continuous.add _ continuous_const
      change Continuous (fun p : DenseGridParams R m => ∑ j∈Finset.range n,
        denseClippedGridBlock R (m j) (by have := hm' j; omega) (a j) (p j))
      exact continuous_finsetSum _ (fun j _=>
        (dense_clipped_grid_block_continuous R (m j) (by have := hm' j; omega) (a j)).comp
          (continuous_apply j))
    exact ((variant_frame_profile_continuity hχ F hStab (by norm_num : (1:ℝ)<2) le_rfl le_rfl t).comp
      ((hvc.comp continuous_fst).prodMk continuous_snd)).congr (fun q=>congrFun (congrFun (hQ n q.1).symm t) q.2)
  obtain ⟨C₁,hC₁,Hlog⟩ := fixed_finite_chart_log_stability hStab
  let Aflow := Real.exp (max 1 F.R*F.T)*F.T
  let Err (n : ℕ) := 2*e n+F.B*(2*Aflow*(C₁*(F.B*(21:ℝ)^10)*(Real.exp (2*e n)-1)))
  have hErr0 : Tendsto Err atTop (𝓝 0) := by
    have he2 := he0.const_mul (2:ℝ)
    have H := he2.add (((((Real.continuous_exp.tendsto (2*0)).comp he2).sub_const 1).const_mul
      (C₁*(F.B*(21:ℝ)^10))).const_mul (2*Aflow) |>.const_mul F.B)
    simpa [Err] using H
  have hErr (n : ℕ) (p : DenseGridParams R m) (t : ℝ) (z : Phase) :
      |Real.log (fixedDatumProfile (X p) t z)-Real.log (fixedDatumProfile (Y n p) t z)|≤Err n :=
    Hlog F.T_pos.le F.R_nonneg F.B_nonneg (by positivity [he n]) hχ
      (hAnchor (B p) (hB p)).1 (hAnchor (b n p) (hb p n)).1.continuous
      (hAnchor (B p) (hB p)).2.1 (hAnchor (b n p) (hb p n)).2.1
      (hAnchor (B p) (hB p)).2.2.1 (fun z=>((hAnchor (b n p) (hb p n)).2.2.1 z).1)
      (fixed_bounded_background_log_modulus (hB p) (hb p n) (he n) (hApp p n).2)
      (P p) (Q n p) F.stability_budget t z
  have hXp p t z : 0<fixedDatumProfile (X p) t z := (hAnchor (B p) (hB p)).2.1 _
  have hYp n p t z : 0<fixedDatumProfile (Y n p) t z := (hAnchor (b n p) (hb p n)).2.1 _
  have hUni ε (hε : 0<ε) : ∀ᶠ n in atTop,Err n<ε := hErr0.eventually (gt_mem_nhds hε)
  have hXc t : Continuous (fun q : DenseGridParams R m × Phase => fixedDatumProfile (X q.1) t q.2) := by
    let g (q : DenseGridParams R m × Phase) := Real.log (fixedDatumProfile (X q.1) t q.2)
    let f (n : ℕ) (q : DenseGridParams R m × Phase) := Real.log (fixedDatumProfile (Y n q.1) t q.2)
    have hCon : TendstoUniformly f g atTop := Metric.tendstoUniformly_iff.mpr (by
      intro ε hε
      filter_upwards [hUni ε hε] with n hn q
      rw [Real.dist_eq]
      exact (hErr n q.1 t q.2).trans_lt hn)
    have hc := hCon.continuous ((Eventually.of_forall fun n=>(hYc n t).log (fun q=>(hYp n q.1 t q.2).ne')).frequently)
    exact (Real.continuous_exp.comp hc).congr (fun q=>Real.exp_log (hXp q.1 t q.2))
  refine ⟨X,Y,fun n p=>b n p+finiteCoulombSine,fun n p=>(hApp p n).1,hYeq,fun _=>rfl,⟨⟨C₀+6*D^3,by positivity,hX,hY,hXc,hYc,?_,?_,?_,?_⟩⟩⟩
  · intro ε hε
    filter_upwards [hUni ε hε] with n hn
    exact fun p t z=>(hErr n p t z).trans hn.le
  · intro j p N t choice hN
    obtain ⟨hI,hEq⟩ := hBact j (fun l=>p l.1)
    let p' := finiteGridActive j p
    obtain ⟨h₀,hJet⟩ := hActive _ _ _ _ _ hI (fun η=>W (B (p' η))) (fun η=>P (p' η)) (by
      intro η hη
      change W (B (p' η)) = _
      rw [show p' η=infoGram_patch_block j (fun l=>p l.1,η) from fixed_finite_active_eq_patch j p η]
      exact (hEq 1 η hη).symm)
    have hInit η : fixedDatumProfile (X (p' η)) 0=W (B (p' η)) := (hX _).initial_eq
    exact fixed_finite_grid_chart_regularity (ha j) hD hC₀.le _ (fun η=>hXp (p' η))
      (by simpa only [hInit] using h₀) hJet N t choice hN
  · intro j n p N t choice hj hN
    obtain ⟨hI,hEq⟩ := hbact j n hj (fun l=>p l.1)
    let p' := finiteGridActive j p
    obtain ⟨h₀,hJet⟩ := hActive _ _ _ _ _ hI (fun η=>W (b n (p' η))) (fun η=>Q n (p' η)) (by
      intro η hη
      change W (b n (p' η)) = _
      rw [show p' η=infoGram_patch_block j (fun l=>p l.1,η) from fixed_finite_active_eq_patch j p η]
      exact (hEq 1 η hη).symm)
    have hInit η : fixedDatumProfile (Y n (p' η)) 0=W (b n (p' η)) := (hY _ _).initial_eq
    exact fixed_finite_grid_chart_regularity (ha j) hD hC₀.le _ (fun η=>hYp n (p' η))
      (by simpa only [hInit] using h₀) hJet N t choice hN
  · intro j n p hj g η hη i z
    obtain ⟨hI,hEq⟩ := hbact j n hj (fun l=>p l.1)
    have hg ξ (hξ : ξ∈doubledParameterBox (a j) _) : g ξ=w1PerturbDatum 1
      (b n (infoGram_patch_block j (fun l=>p l.1,0)))
      (fun i=>bumpAt (m j) (tbCen R (m j) i)) ξ := by
      have E : g ξ=W (b n (finiteGridActive j p ξ)) := (hY _ _).initial_eq
      rw [E,fixed_finite_active_eq_patch]
      exact (hEq 1 ξ hξ).symm
    have hS := infoGram_active_initial_score hI 1 η hη (w1_doubled_uniqueDiff (ha j) _ η hη) i z
    unfold fisherScore at hS ⊢
    rw [fderivWithin_congr (fun ξ hξ=>congrArg (fun v : Phase→ℝ=>Real.log (v z)) (hg ξ hξ))
      (congrArg (fun v : Phase→ℝ=>Real.log (v z)) (hg η hη)),hg η hη]
    exact hS

end RieszChaos.ProofsB
