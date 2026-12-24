module
public import RepulsiveChaos.Likelihood.Outer.ChainPath
public import RepulsiveChaos.Likelihood.Outer.GradBounds

/-! A05: exact derivative of the middle primitive on actual particle paths. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

theorem middle_primitive_chain_proof (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ t ∈ Icc 0 T,
      let K := middleForce χ δ σ N
      let Zt := particleFlow δ σ t Z
      HasDerivAt (fun u => pairSum Finset.univ
        (primitiveP f φ K N (avgTau δ N) u) (particleFlow δ σ u Z))
        (-scoreSum f K t Zt +
          pairSum Finset.univ (primitiveB f φ K N (avgTau δ N) t) Zt +
          tripleForceError χ δ σ f φ t Zt) t := by
  by_cases hp : 0 < pad
  swap
  · exact ⟨0,fun f hf => False.elim (hp hf.pad_pos)⟩
  obtain ⟨N₀,hN₀⟩ := outer_avgTau_eventually δ hδ' (pad/4) (by positivity)
  obtain ⟨B,hB,hDb⟩ := outer_middle_deriv χ hχ
  refine ⟨N₀,?_⟩
  intro f hf φ hφ N hN hN2 Z hZ t ht
  let τ := avgTau δ N
  let R := radiusR δ N
  let q := charge N
  let K := middleForce χ δ σ N
  have hn : (0:ℝ)<N := by positivity
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1 ≤ N by omega)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn _
  have hτp : τ ≤ pad/4 := hN₀ N hN
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  have hRτ : R ≤ τ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hεR : coreRadius δ N < R := Real.rpow_lt_rpow_of_exponent_lt
    (by exact_mod_cast (show 1 < N by omega)) (by linarith)
  have hsm := outer_middle_smooth (σ:=σ) hχ (show 1 ≤ N by omega) hRτ hεR
  have hK : ContDiff ℝ 1 K := hsm.1
  have hodd : ∀ x, K (-x) = -K x := hsm.2.1
  obtain ⟨hKsup,hDsup⟩ := outer_middle_caps hχ (show 1 ≤ N by omega)
    hRτ hεR hB.le (hDb δ σ N (by omega) hRτ hεR)
  let a := -pad/2
  let b := T+pad/2
  have ha : a ∈ paddedWindow T pad := ⟨by dsimp [a]; linarith,by dsimp [a]; linarith [hf.T_pos]⟩
  have hb : b ∈ paddedWindow T pad := ⟨by dsimp [b]; linarith [hf.T_pos],by dsimp [b]; linarith⟩
  have hab : a < b := by dsimp [a,b]; linarith [hf.T_pos]
  have hsub : Ioo a b ⊆ paddedWindow T pad := fun _ hu => ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
  have hti : t ∈ Ioo a b := ⟨by dsimp [a]; linarith [ht.1],by dsimp [b]; linarith [ht.2]⟩
  have htW := hsub hti
  have htJ : t ∈ Ioo a (b-τ) := ⟨hti.1,by dsimp [b]; linarith [ht.2]⟩
  obtain ⟨G,ψ,hGc,hGd,hGD,hGK,hψ,hagree⟩ := outer_reference_extension hf hφ.1 ha hb hab
  let LK : NNReal := ⟨1+Cdata,by positivity [hf.C_pos]⟩
  have hψC := outer_global_joint_C1 (K:=LK) hGc hGd hGD hGK hψ
  let k : ℝ → ℝ := fun s => max a (min b s)
  have hk : Continuous k := continuous_const.max (continuous_const.min continuous_id)
  have hkI (s : ℝ) : k s ∈ Icc a b :=
    ⟨le_max_left _ _,max_le hab.le (min_le_left _ _)⟩
  have hkW (s : ℝ) : k s ∈ paddedWindow T pad := ⟨ha.1.trans_le (hkI s).1,(hkI s).2.trans_lt hb.2⟩
  have hke (s : ℝ) (hs : s ∈ Ioo a b) : k s = s := by
    dsimp [k]; rw [min_eq_right hs.2.le,max_eq_right hs.1.le]
  let U := fun (s : ℝ) (p : PairPhase) => pairScore f K (k s) (ψ (k s) t p.1) (ψ (k s) t p.2)
  let D := fun s p => fderiv ℝ (U s) p
  have hraw := outer_base_raw_continuous hf hK hψC t hk hkW
  let M := 1/R^2
  let B' := B/R^3
  let L := Real.exp ((1+Cdata)*(b-a))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  have hL : 0 < L := Real.exp_pos _
  let Dmax := 2*Cdata*L*M+4*Cdata*B'*L
  have hUL (s : ℝ) : (∀ p, ‖U s p‖ ≤ 2*Cdata*M) ∧ (∀ p, ‖D s p‖ ≤ Dmax) := by
    have hS := outer_score_spatial_bounds hf (hkW s)
    let Cnn : NNReal := ⟨Cdata,hf.C_pos.le⟩
    have hSl : LipschitzWith Cnn (score f (k s)) :=
      lipschitzWith_of_nnNorm_fderiv_le (hS.1.differentiable one_ne_zero) (fun p => hS.2.2.1 p)
    let Bnn : NNReal := ⟨B',hB'⟩
    have hKl : LipschitzWith Bnn K :=
      lipschitzWith_of_nnNorm_fderiv_le (hK.differentiable one_ne_zero) hDsup
    have hF := flow_fderiv_continuous_bound (K:=LK) hGc hGd hGD hGK hψ (k s) t
    let Lnn : NNReal := ⟨L,hL.le⟩
    have hΦl : LipschitzWith Lnn (ψ (k s) t) := by
      apply lipschitzWith_of_nnNorm_fderiv_le hF.1
      intro p
      exact (hF.2.2 p).trans (Real.exp_le_exp.mpr (by
        change (1+Cdata)*|k s-t| ≤ (1+Cdata)*(b-a)
        apply mul_le_mul_of_nonneg_left _ (by positivity [hf.C_pos])
        rw [abs_le]
        exact ⟨by linarith [(hkI s).1,hti.2],by linarith [(hkI s).2,hti.1]⟩))
    exact outer_pair_raw_bound (score f (k s)) K (ψ (k s) t)
      hf.C_pos.le hM hB' hL.le hS.2.1 hKsup
      (fun x y => hSl.norm_sub_le x y) (fun x y => hKl.norm_sub_le x y)
      (fun x y => hΦl.norm_sub_le x y)
  let μ := markLaw f t
  haveI : IsProbabilityMeasure μ := (markLaw_facts hf t htW).1
  let C := fun (s : ℝ) (p : PairPhase) => centreKernel μ (fun x y => U s (x,y)) p.1 p.2
  let Dc := outerCenterD μ D
  have hcent := outer_pair_center μ U D hraw.1 hraw.2.1
    (fun s p => (hUL s).1 p) (fun s p => (hUL s).2 p) hraw.2.2
  have hroll := outer_roll_diff C Dc hcent.1 hcent.2.1
    hcent.2.2.2.1 hcent.2.2.2.2 hcent.2.2.1 q hτ
  let P := outerRoll C q τ
  let PD := outerRollD Dc q τ
  let PT := outerRollTime C q τ
  have hCeq (s : ℝ) (hs : s ∈ Ioo a b) (p : PairPhase) :
      C s p = centredScore f K s (φ s t p.1) (φ s t p.2) := by
    have hsW := hsub hs
    haveI : IsProbabilityMeasure (markLaw f s) := (markLaw_facts hf s hsW).1
    have hφm : Measurable (φ s t) := (tp_phi_continuous hφ.1 hsW htW).measurable
    have hm := hφ.2 t htW s hsW
    have hu : (fun x y => U s (x,y)) = fun x y => pairScore f K s (φ s t x) (φ s t y) := by
      funext x y
      dsimp [U]; rw [hke s hs,hagree s hs t hti]
    unfold C centredScore
    rw [hu,outer_centerKernel_map _ _ _ hφm hm (pairScore f K s) (tp_pairScore_continuous_phase hK.continuous hf hsW).measurable]
  have hPeq (u : ℝ) (hu : u ∈ Ioo a (b-τ)) (p : PairPhase) :
      P u p = primitiveP f φ K N τ u (φ u t p.1) (φ u t p.2) := by
    have hui : u ∈ Ioo a b := ⟨hu.1,by linarith [hu.2]⟩
    unfold P outerRoll primitiveP
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    have hri : u+r ∈ Ioo a b := ⟨by linarith [hu.1,hr.1],by linarith [hu.2,hr.2]⟩
    change (1-r/τ)*C (u+r) p = (1-r/τ)*centredScore f K (u+r)
      (φ (u+r) u (φ u t p.1)) (φ (u+r) u (φ u t p.2))
    rw [hCeq _ hri, hφ.1.comp _ (hsub hri) u (hsub hui) t htW p.1,
      hφ.1.comp _ (hsub hri) u (hsub hui) t htW p.2]
  have hPt (p : PairPhase) : P t p = primitiveP f φ K N τ t p.1 p.2 := by
    rw [hPeq t htJ,hφ.1.self t htW p.1,hφ.1.self t htW p.2]
  have hsymm (z z' : Phase) : P t (z,z') = P t (z',z) := by
    unfold P outerRoll
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    have hri : t+r ∈ Ioo a b := ⟨by linarith [htJ.1,hr.1],by linarith [htJ.2,hr.2]⟩
    change (1-r/τ)*C (t+r) (z,z') = (1-r/τ)*C (t+r) (z',z)
    rw [hCeq _ hri,hCeq _ hri,tp_centredScore_symm hf hodd (hsub hri)]
  have hPT (z z' : Phase) :
      PT t (z,z') = -q*centredScore f K t z z' + primitiveB f φ K N τ t z z' := by
    have he : (∫ r in Icc 0 τ, C (t+r) (z,z')) =
      ∫ r in Icc 0 τ, centredScore f K (t+r) (φ (t+r) t z) (φ (t+r) t z') := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      exact hCeq _ ⟨by linarith [htJ.1,hr.1],by linarith [htJ.2,hr.2]⟩ _
    unfold PT outerRollTime primitiveB
    rw [he,hCeq _ hti,hφ.1.self t htW z,hφ.1.self t htW z',integral_const_mul]
    ring
  have hparticle := (particleFlow_facts (δ:=δ) (σ:=σ) (show 1 ≤ N by omega) hσ (by linarith : σ < 1)).2.1 Z hZ
  let z := particleFlow δ σ t Z
  let Δ := fun i : Fin N => force δ σ z i - E f t (z i).1
  have hw (i : Fin N) : HasDerivAt (fun u => particleFlow δ σ u Z i) ((z i).2,force δ σ z i) t := by
    exact (hasDerivAt_pi.1 (hparticle.2.2 t) i)
  have hmark (i : Fin N) :
      HasDerivAt (fun u => φ t u (particleFlow δ σ u Z i)) (0,Δ i) t :=
    outer_base_path_deriv (L:=LK) hφ.1 hti hsub hagree hGc hGd hGD hGK hψ (hw i)
  apply outer_actual_chain_assemble hN2 χ δ σ t f φ Z
  intro i j hij
  dsimp only
  let X : ℝ → PairPhase := fun u => (φ t u (particleFlow δ σ u Z i),φ t u (particleFlow δ σ u Z j))
  have hX : HasDerivAt X ((0,Δ i),(0,Δ j)) t := (hmark i).prodMk (hmark j)
  have hXt : X t = (z i,z j) := by simp [X,z,hφ.1.self t htW]
  have hchain := outer_chain_joint P PD PT hX
    (Eventually.of_forall fun p => hroll.1 p.1 p.2)
    hroll.2.1.continuousAt
    (Eventually.of_forall fun p => hroll.2.2.1 p.1 p.2)
    hroll.2.2.2.continuousAt
  have hev : (fun u => primitiveP f φ K N τ u (particleFlow δ σ u Z i) (particleFlow δ σ u Z j))
      =ᶠ[𝓝 t] (fun u => P u (X u)) := by
    filter_upwards [isOpen_Ioo.mem_nhds htJ] with u hu
    have hui : u ∈ Ioo a b := ⟨hu.1,by linarith [hu.2]⟩
    rw [hPeq u hu]
    dsimp [X]
    rw [hφ.1.comp u (hsub hui) t htW u (hsub hui),
      hφ.1.comp u (hsub hui) t htW u (hsub hui),
      hφ.1.self u (hsub hui),hφ.1.self u (hsub hui)]
  have hchain' := hchain.congr_of_eventuallyEq hev
  rw [hXt,hPT] at hchain'
  have hgrad := outer_pair_gradient_eval hsymm (hroll.1 t (z i,z j)) (Δ i) (Δ j)
  have hfirst : (fun w : Pos => P t (((z i).1,w),z j)) =
      fun w : Pos => primitiveP f φ K N τ t ((z i).1,w) (z j) := funext fun w => hPt _
  have hsecond : (fun w : Pos => P t (((z j).1,w),z i)) =
      fun w : Pos => primitiveP f φ K N τ t ((z j).1,w) (z i) := funext fun w => hPt _
  rw [hfirst,hsecond] at hgrad
  change PD t (z i,z j) ((0,Δ i),(0,Δ j)) =
    inner ℝ (middleGrad χ δ σ N f φ t (z i) (z j)) (Δ i) +
    inner ℝ (middleGrad χ δ σ N f φ t (z j) (z i)) (Δ j) at hgrad
  rw [hgrad] at hchain'
  exact hchain'

end RepulsiveChaos
