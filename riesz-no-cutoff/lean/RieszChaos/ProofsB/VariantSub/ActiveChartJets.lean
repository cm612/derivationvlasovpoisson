module

public import RieszChaos.ProofsB.VariantSub.ActiveInitialCaps
public import RieszChaos.ProofsB.VariantSub.CommonFrame
public import RieszChaos.ProofsB.VariantSub.PicardFiberUniqueness
public import RieszChaos.ProofsB.Dense.CanonicalActiveParameters

/-! # Canonical active blocks on the same physical family as the smooth data -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

set_option maxHeartbeats 1400000 in
theorem variant_active_chart_jets {A K : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (hA : 0≤A) (F : VariantCommonFrame A K χ)
    (hCaps : ∀ (m ell : ℕ) (a : ℝ) (v : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput 6 m ell a (denseActivePicardBounds A) v h →
      ∀ η∈w1ReserveBox a ell 0,
        let g := w1PerturbDatum 1 v h η
        ContDiff ℝ 1 g ∧ ∀ z,‖g z‖ ≤ F.B*w1PhaseWeight z ∧
          ‖fderiv ℝ g z‖ ≤ F.B*w1PhaseWeight z) :
    ∃ D C₀ : ℝ,1≤D ∧ 0≤C₀ ∧
      ∀ {a r : ℝ} (ha : 1<a) (ha₂ : a≤2) (hr : 0≤r)
        {R : ℝ} {u : CbSmoothProfile} {V : Set CbSmoothProfile} {k : ℕ→ℕ} {s : ℕ→ℝ}
        (G : DenseLocalGridConstruction A R u V k s 31)
        (j : ℕ) (bg : (l : {l : ℕ // l≠j})→ParameterSpace (Fintype.card {z // z∈tbCentres R (G.m l.1)})),
      let P (η : ParameterSpace (Fintype.card {z // z∈tbCentres R (G.m j)})) : profileOA (A+1) :=
        ⟨u+G.perturb (infoGram_patch_block j (bg,η)),
          (show cbNorm16 (u+G.perturb (infoGram_patch_block j (bg,η))) < A from
            G.stays _ (G.perturb_mem _)).trans (by linarith)⟩
      paramLogDerivativeBound (fun η=>normalizedExpDensity (P η)) (G.a j) (G.m j) C₀ ∧
      ∀ t, W1ParameterLogJets (fun η=>(F.chart ha ha₂ hr (P η)).density t) (G.a j) (D*(G.m j:ℝ)^9) := by
  let C := denseActivePicardBounds A
  obtain ⟨D,hD,H⟩ := variant_joint_family_parameter_limit F.T_pos.le F.R_nonneg 6 C 1
  obtain ⟨C₀,hC₀,H₀⟩ := w1_perturb_initial_param (M:=6) C
  refine ⟨D,C₀,hD,hC₀.le,?_⟩
  intro a r ha ha₂ hr R u V k s G j bg P
  obtain ⟨u₀,_,hInput,hInitial⟩ := dense_local_active_block G hA (le_rfl : (31:ℝ)≤31) j bg
  let m := G.m j
  let b := G.a j
  let ell := Fintype.card {z // z∈tbCentres R m}
  let v := densePicardBackground u₀
  let h (i : Fin ell) := bumpAt m (tbCen R m i)
  let c : ℝ := (m:ℝ)^9
  let scale : ParameterSpace ell→L[ℝ] ParameterSpace ell :=
    c⁻¹ • ContinuousLinearMap.id ℝ (ParameterSpace ell)
  let S := scale ⁻¹' w1ReserveBox b ell 0
  let g (η : ParameterSpace ell) := w1PerturbDatum 1 v h (scale η)
  have hc : 0<c := by dsimp [c]; exact pow_pos (by exact_mod_cast (show 0 < m by linarith [hInput.m_ge])) _
  have hSmall (η : ParameterSpace ell) (hη : η∈doubledParameterBox b ell) : c • η ∈ S := by
    have he : scale (c • η)=η := by
      simp [scale,smul_smul,mul_inv_cancel₀ hc.ne']
    change scale (c • η) ∈ w1ReserveBox b ell 0
    rw [he]
    intro i
    have hi := hη i
    change |η i| ≤ 2*b at hi
    simp only [Nat.cast_zero,sub_zero]
    linarith [hInput.a_pos]
  have hB η (hη : η∈S) := hCaps m ell b v h hInput (scale η) hη
  obtain ⟨Q⟩ := F.allFamilies ha ha₂ hr S g (fun η hη=>(hB η hη).1)
    (fun η hη z=>((hB η hη).2 z).1) (fun η hη z=>((hB η hη).2 z).2)
  refine ⟨(infoGram_active_derivative_transfer _ _ (fun η hη=>(hInitial η hη).symm) (H₀ 1 m ell b v h hInput)).1,?_⟩
  intro t z
  have hj := H hχ ha ha₂ hr m ell b v h hInput Q t z
  have he : EqOn (fun η=>Real.log ((F.chart ha ha₂ hr (P η)).density t z))
      (fun η=>Real.log (w1PerturbDatum 1 v h η (Q.inverse (c • η) t z))) (doubledParameterBox b ell) := by
    intro η hη
    have hscale : scale (c • η)=η := by
      simp [scale,smul_smul,mul_inv_cancel₀ hc.ne']
    have hfib : g (c • η)=normalizedExpDensity (P η) := by
      dsimp only [g]
      rw [hscale]
      exact hInitial η hη
    have hx := variant_picard_fiber_uniqueness Q (F.chart ha ha₂ hr (P η)).picard
      (hSmall η hη) (mem_univ 0) hfib F.R_nonneg
    exact congrArg Real.log ((congrFun (hInitial η hη) _).symm.trans
      (congrArg (w1PerturbDatum 1 v h η) (congrFun (congrFun hx t) z).symm))
  refine ⟨hj.1.congr he,?_⟩
  intro l hl hl' η hη
  rw [iteratedFDerivWithin_congr he hη l]
  exact hj.2 l hl hl' η hη

end RieszChaos.ProofsB
