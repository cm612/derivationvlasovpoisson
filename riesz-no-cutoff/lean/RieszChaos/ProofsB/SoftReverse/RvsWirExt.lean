module

public import RieszChaos.ProofsB.SoftReverse.RvsFinN
public import RieszChaos.ProofsB.SoftReverse.RvsKerOp
public import RieszChaos.ProofsB.SoftReverse.RvsKerMass
public import RieszChaos.ProofsB.SoftReverse.RvsKerForm
public import RieszChaos.ProofsB.SoftReverse.RvsKerInv
public import RieszChaos.ProofsB.SoftReverse.RvsSoftInput

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProduct

namespace RieszChaos.ProofsB

/-- Inverse of `1 + h` for a symmetric `h` of norm `< 1`: a symmetric `d` with
`(1+h)(1+d) = 1 = (1+d)(1+h)`. -/
lemma rvsWir_inv_exists {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (hh : h.toLinearMap.IsSymmetric) (hn : ‖h‖ < 1) :
    ∃ d : RvsV m →L[ℝ] RvsV m, d.toLinearMap.IsSymmetric ∧
      (1 + h) * (1 + d) = 1 ∧ (1 + d) * (1 + h) = 1 := by
  have hneg : ‖-h‖ < 1 := by rw [norm_neg]; exact hn
  set u : (RvsV m →L[ℝ] RvsV m)ˣ := Units.oneSub (-h) hneg with hu
  have hval : ((u : (RvsV m →L[ℝ] RvsV m))) = 1 + h := by
    rw [hu, Units.val_oneSub, sub_neg_eq_add]
  set B : RvsV m →L[ℝ] RvsV m := ((u⁻¹ : (RvsV m →L[ℝ] RvsV m)ˣ) : RvsV m →L[ℝ] RvsV m)
    with hB
  have hA : (1 + h) * B = 1 := by
    rw [← hval]; exact u.mul_inv
  have hB' : B * (1 + h) = 1 := by
    rw [← hval]; exact u.inv_mul
  have hh' : ∀ x y : RvsV m, inner ℝ (h x) y = inner ℝ x (h y) := fun x y => hh x y
  have hsA : ∀ x y : RvsV m, inner ℝ ((1 + h) x) y = inner ℝ x ((1 + h) y) := by
    intro x y
    show inner ℝ (x + h x) y = inner ℝ x (y + h y)
    rw [inner_add_left, inner_add_right, hh' x y]
  have hBy : ∀ y : RvsV m, (1 + h) (B y) = y := fun y => by
    have := congrArg (fun T : RvsV m →L[ℝ] RvsV m => T y) hA
    simpa using this
  have hBsym : ∀ x y : RvsV m, inner ℝ (B x) y = inner ℝ x (B y) := by
    intro x y
    calc inner ℝ (B x) y = inner ℝ (B x) ((1 + h) (B y)) := by rw [hBy]
      _ = inner ℝ ((1 + h) (B x)) (B y) := (hsA _ _).symm
      _ = inner ℝ x (B y) := by rw [hBy x]
  refine ⟨B - 1, ?_, ?_, ?_⟩
  · intro x y
    show inner ℝ (B x - x) y = inner ℝ x (B y - y)
    rw [inner_sub_left, inner_sub_right, hBsym x y]
  · have e : 1 + (B - 1) = B := by abel
    rw [e]; exact hA
  · have e : 1 + (B - 1) = B := by abel
    rw [e]; exact hB'

/-- Pair statistic in the symmetric form `(1/2) N⁻¹ ∑_i ∑_{j ≠ i} P(Z i, Z j)`. -/
lemma rvsWir_pair_eq {N : ℕ} (P : Phase → Phase → ℝ) (hP : ∀ x y, P x y = P y x)
    (Z : Config N) :
    pairKernelAverage P Z
      = (1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i, P (Z i) (Z j)) := by
  classical
  have hsplit : ∀ i : Fin N, ∑ j ∈ univ.erase i, P (Z i) (Z j)
      = ∑ j : Fin N, ((if i < j then P (Z i) (Z j) else 0)
          + (if j < i then P (Z i) (Z j) else 0)) := by
    intro i
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i)]
    have h0 : (if i < i then P (Z i) (Z i) else 0) + (if i < i then P (Z i) (Z i) else 0) = 0 := by
      simp
    rw [h0, zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne hji with h | h
    · simp [h, lt_asymm h]
    · simp [h, lt_asymm h]
  have hswap : ∑ i : Fin N, ∑ j : Fin N, (if j < i then P (Z i) (Z j) else 0)
      = ∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> first | rfl | exact hP _ _
  unfold pairKernelAverage
  simp only [hsplit, Finset.sum_add_distrib, hswap]
  ring

/-- Congruence of the Hilbert–Schmidt norm in the operator. -/
lemma rvsWir_hsNorm_congr {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B)
    (h : A = B) : hsNorm A hA = hsNorm B hB := by
  subst h; rfl

/-- Hilbert–Schmidt norm of `T` bounded by `(1 + ‖T‖)‖D‖_HS` when `(1+T)(1+D) = 1`. -/
lemma rvsWir_hs_T_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (T D : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hTD : (1 + T) * (1 + D) = 1)
    (hD : IsHilbertSchmidt D) (hT : IsHilbertSchmidt T) :
    hsNorm T hT ≤ (1 + ‖T‖) * hsNorm D hD := by
  have e1 : (1 + T) * (1 + D) = (1 + T) + (1 + T) * D := by rw [mul_add, mul_one]
  have h4 : (1 + T) * D + (1 + T) = 1 := by rw [add_comm, ← e1, hTD]
  have e2 : (1 + T) * D = -T := by
    calc (1 + T) * D = ((1 + T) * D + (1 + T)) - (1 + T) := by abel
      _ = 1 - (1 + T) := by rw [h4]
      _ = -T := by abel
  obtain ⟨hX, hXb⟩ := hs_sandwich (1 + T) (-1) hD
  have heq : (1 + T) * D * (-1) = T := by
    have e3 : (1 + T) * D * (-1) = -((1 + T) * D) := by
      ext x
      simp [add_comm]
    rw [e3, e2, neg_neg]
  have hTX : hsNorm T hT = hsNorm ((1 + T) * D * (-1)) hX :=
    rvsWir_hsNorm_congr hT hX heq.symm
  have hone : ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
  have hm1 : ‖(-1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ ≤ 1 := by rw [norm_neg]; exact hone
  have hP : ‖1 + T‖ ≤ 1 + ‖T‖ := (norm_add_le _ _).trans (by linarith)
  have hD0 : 0 ≤ hsNorm D hD := hsNorm_nonneg _ _
  have hnD : ‖(-1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * hsNorm D hD ≤ hsNorm D hD :=
    mul_le_of_le_one_left hD0 hm1
  calc hsNorm T hT = hsNorm ((1 + T) * D * (-1)) hX := hTX
    _ ≤ ‖1 + T‖ * (‖(-1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * hsNorm D hD) := hXb
    _ ≤ ‖1 + T‖ * hsNorm D hD := mul_le_mul_of_nonneg_left hnD (norm_nonneg _)
    _ ≤ (1 + ‖T‖) * hsNorm D hD := mul_le_mul_of_nonneg_right hP hD0

/-- Every eigenvalue of a spectral resolution of `T` is bounded by `‖T‖`. -/
lemma rvsWir_lam_abs_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (res : RieszChaos.HasSpectralResolution T) (i : res.ι) :
    |res.lam i| ≤ ‖T‖ := by
  have h1 : ‖T (res.b i)‖ = |res.lam i| := by
    rw [res.eigen i, norm_smul, res.b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
  rw [← h1]
  calc ‖T (res.b i)‖ ≤ ‖T‖ * ‖res.b i‖ := T.le_opNorm _
    _ = ‖T‖ := by rw [res.b.orthonormal.1 i, mul_one]

/-- **Step (1): finite-rank index.** For a reversed kernel `r` with `θ ≤ 1/9`, and `δ ∈ (0, 1/100]`,
there are a dimension `m`, a feature map `F`, and symmetric `h`, `d` with `(1+h)(1+d) = 1`, the
norm and feature bounds, the approximation of `H` by `⟪e,h e⟫`, the mass and Hilbert–Schmidt
closeness, and the pair-form approximation. -/
theorem rvs_wir_ext {μ : Measure Phase} [IsProbabilityMeasure μ] {ℓ Csup Crow θ : ℝ}
    (r : RvsRevKernel μ ℓ Csup Crow θ) (hθ : θ ≤ 1 / 9) (hC : 0 ≤ Csup) (hR : 0 ≤ Crow * ℓ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    ∃ (m : ℕ) (F : RvsFeat μ m) (h d : RvsV m →L[ℝ] RvsV m),
      h.toLinearMap.IsSymmetric ∧ d.toLinearMap.IsSymmetric ∧
      (1 + h) * (1 + d) = 1 ∧ (1 + d) * (1 + h) = 1 ∧
      (∀ x, ‖h x‖ ≤ 1 / 8 * ‖x‖) ∧ ‖h‖ ≤ max θ 0 + δ ∧
      (∀ z, ‖h (F.e z)‖ ≤ Real.sqrt (Crow * ℓ)) ∧
      (∀ z w, |inner ℝ (F.e z) (h (F.e w))| ≤ Csup) ∧
      (∫ p, (r.H p.1 p.2 - inner ℝ (F.e p.1) (h (F.e p.2))) ^ 2 ∂(μ.prod μ) ≤ δ ^ 2) ∧
      |rvsM h - RieszChaos.m r.𝒞| ≤ δ ∧
      |Real.sqrt (rvsHS d) - hsNorm r.D r.hsD| ≤ δ ∧
      Real.sqrt (rvsHS h) ≤ 2 * hsNorm r.D r.hsD + δ ∧
      (∀ N : ℕ, 0 < N → ∫ Z : Config N,
          (pairKernelAverage r.H Z - rvsForm h Finset.univ (fun i => F.e (Z i))) ^ 2
            ∂(Measure.pi fun _ : Fin N => μ) ≤ δ ^ 2) := by
  have hθ0 : 0 ≤ θ := le_trans (norm_nonneg _) r.norm_le
  have hK : IsHilbertSchmidtKernel μ r.H := by
    refine MemLp.of_bound r.meas.aestronglyMeasurable Csup (Eventually.of_forall fun p => ?_)
    simpa [Function.uncurry, Real.norm_eq_abs] using r.bdd p.1 p.2
  have hHS : IsHilbertSchmidt r.𝒞 :=
    RieszChaos.Proofs.isHilbertSchmidt_of_representsIntegralOperator_proof hK r.rep
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = hsNorm r.𝒞 hHS := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hsdef ▸ hsNorm_nonneg _ _
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = δ / (10 * (1 + s)) := ⟨_, rfl⟩
  have hpos : 0 < 10 * (1 + s) := by linarith
  have hεmul : ε * (10 * (1 + s)) = δ := by rw [hεdef]; exact div_mul_cancel₀ δ hpos.ne'
  have hε0 : 0 < ε := by rw [hεdef]; exact div_pos hδ hpos
  have hεδ : ε ≤ δ / 10 := by nlinarith [mul_nonneg hε0.le hs0]
  have hε1 : ε ≤ 1 / 1000 := by linarith
  have hεδ' : ε ≤ δ := by linarith
  -- finite-rank representation of the kernel
  obtain ⟨m, e, hem, ⟨C0, hC0⟩, hmean, hcov, hl, hsymA, happ, hnormA, hinnerA⟩ :=
    rvs_finite_rank μ (fun _ : Fin 1 => fun q : Phase × Phase => r.H q.1 q.2) hC
      (Real.sqrt_nonneg (Crow * ℓ)) (fun _ => r.meas) (fun _ q => r.bdd q.1 q.2)
      (fun _ p => (r.symm p.1 p.2).symm) (fun _ z => r.centred z)
      (fun _ z => by
        show ∫ w, r.H z w ^ 2 ∂μ ≤ Real.sqrt (Crow * ℓ) ^ 2
        rw [Real.sq_sqrt hR]
        exact r.rowL2 z) ε hε0
  let F : RvsFeat μ m :=
    { e := e, meas := hem
      bdd := ⟨max C0 0, le_max_right _ _, fun z => (hC0 z).trans (le_max_left _ _)⟩
      mean := hmean, cov := hcov }
  obtain ⟨hM, hMdef⟩ : ∃ hM : RvsV m →L[ℝ] RvsV m, hM = LinearMap.toContinuousLinearMap (hl 0) :=
    ⟨_, rfl⟩
  have hMsymm : hM.toLinearMap.IsSymmetric := by
    rw [hMdef]
    intro x y
    exact hsymA 0 x y
  have happM : ∫ p, (r.H p.1 p.2 - F.Kh hM p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ε ^ 2 := by
    rw [hMdef]
    exact happ 0
  have hbound : ∀ x, ‖hM x‖ ≤ (θ + ε) * ‖x‖ := fun x =>
    F.rvs_ker_opnorm hM hMsymm hK r.rep hε0.le happM r.norm_le x
  have hx8 : ∀ x, ‖hM x‖ ≤ 1 / 8 * ‖x‖ := fun x =>
    (hbound x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
  have hMn : ‖hM‖ ≤ 1 / 8 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hx8
  have hMop : ‖hM‖ ≤ θ + ε := ContinuousLinearMap.opNorm_le_bound _ (by linarith) hbound
  obtain ⟨d, hdsym, hd1, hd2⟩ := rvsWir_inv_exists hM hMsymm (by linarith)
  -- spectral resolution of `𝒞`
  obtain ⟨res⟩ := r.res
  have hres : ∀ i, 1 / 2 ≤ 1 + res.lam i := fun i => by
    have h1 := rvsWir_lam_abs_le r.𝒞 res i
    have h2 : ‖r.𝒞‖ ≤ 1 / 9 := r.norm_le.trans hθ
    have h3 := (abs_le.1 (h1.trans h2)).1
    linarith
  have hnorm2 : ∀ x, ‖hM x‖ ≤ 1 / 2 * ‖x‖ := fun x =>
    (hx8 x).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg x))
  have hmass := F.rvs_ker_mass hM hMsymm hK r.rep hHS hε0.le happM res hres hnorm2
  rw [← hsdef] at hmass
  have hnorm7 : ∀ x, ‖hM x‖ ≤ 1 / 7 * ‖x‖ := fun x =>
    (hx8 x).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg x))
  have hT8 : ‖r.𝒞‖ ≤ 1 / 8 := (r.norm_le.trans hθ).trans (by norm_num)
  obtain ⟨hDS, hDb⟩ := F.rvs_ker_inverse hM hMsymm hnorm7 d hdsym hd1 hK r.rep hT8
    r.inv_left r.inv_right hε0.le happM
  have hD0 : 0 ≤ hsNorm r.D r.hsD := hsNorm_nonneg _ _
  have hsT : s ≤ 10 / 9 * hsNorm r.D r.hsD := by
    have h1 := rvsWir_hs_T_le r.𝒞 r.D r.inv_left r.hsD hHS
    have h2 : 1 + ‖r.𝒞‖ ≤ 10 / 9 := by linarith [r.norm_le, hθ]
    have h3 := mul_le_mul_of_nonneg_right h2 hD0
    rw [hsdef]
    linarith
  have hsq := F.rvs_ker_hs hM hMsymm hK r.rep hHS hε0.le happM
  rw [← hsdef] at hsq
  refine ⟨m, F, hM, d, hMsymm, hdsym, hd1, hd2, hx8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hMop.trans (by linarith [le_max_left θ 0])
  · intro z
    rw [hMdef]
    exact hnormA 0 z
  · intro z w
    rw [hMdef]
    exact hinnerA 0 z w
  · exact le_trans happM (by nlinarith)
  · exact le_trans hmass (by nlinarith [mul_nonneg hε0.le hs0])
  · exact le_trans hDb (by linarith)
  · have h1 := (abs_le.1 hsq).2
    linarith
  · intro N hN
    have hform := F.rvs_ker_form hM hMsymm r.meas ⟨Csup, r.bdd⟩ r.symm r.centred hε0.le happM hN
    simp only [rvsWir_pair_eq r.H r.symm]
    exact le_trans hform (by nlinarith)

end RieszChaos.ProofsB
