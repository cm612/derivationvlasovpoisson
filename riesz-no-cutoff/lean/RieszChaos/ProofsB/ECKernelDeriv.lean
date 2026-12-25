module

public import RieszChaos.ProofsB.ECKernelRep

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

private abbrev DerivDom := (ℝ × ℝ) × (Phase × Phase)

open RieszChaos RieszChaos.Proofs
open RieszChaos.ProofsB.M6

/-! ## Explicit initial-time derivative of the canonical weak-chain kernel -/

/-- Explicit derivative in the initial time of `M6.kp10P` for a weak kernel
family and continuous bounded generator. -/
lemma kp10P_hasDerivAt_s_formula {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Kx : ℝ → Phase → Phase → ℝ}
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} {M : ℝ}
    (hK : WKernel μ Kx) (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (t s : ℝ) (z z' : Phase) :
    HasDerivAt (fun r => M6.kp10P hK Tx r t z z')
      (-((Kx s z z' - ∫ r in s..t, M6.kpB hK Tx r s z z') +
         (Kx s z' z - ∫ r in s..t, M6.kpB hK Tx r s z' z) +
         ∫ w, ((Kx s w z - ∫ r in s..t, M6.kpB hK Tx r s w z) * M6.kpC hK Tx t s w z' +
               M6.kpC hK Tx t s w z * (Kx s w z' - ∫ r in s..t, M6.kpB hK Tx r s w z')) ∂μ)) s := by
  exact (((M6.kpC_hasDerivAt_s hK hTc hM t s z z').add
    (M6.kpC_hasDerivAt_s hK hTc hM t s z' z)).add
    (M6.kp11_J_hasDerivAt_s hK hTc hM t s z z')).neg

/-- The explicit derivative formula, as a function of `(t,s,z,z')`. -/
noncomputable def kp10PDerivS {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Kx : ℝ → Phase → Phase → ℝ}
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} {M : ℝ}
    (hK : WKernel μ Kx) (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (t s : ℝ) (z z' : Phase) : ℝ :=
  -((Kx s z z' - ∫ r in s..t, M6.kpB hK Tx r s z z') +
    (Kx s z' z - ∫ r in s..t, M6.kpB hK Tx r s z' z) +
    ∫ w, ((Kx s w z - ∫ r in s..t, M6.kpB hK Tx r s w z) * M6.kpC hK Tx t s w z' +
          M6.kpC hK Tx t s w z * (Kx s w z' - ∫ r in s..t, M6.kpB hK Tx r s w z')) ∂μ)

set_option maxHeartbeats 790000 in
/-- Joint continuity of the explicit initial-time derivative of `M6.kp10P` on
compact time boxes. -/
lemma continuousOn_kp10PDerivS {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Kx : ℝ → Phase → Phase → ℝ}
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} {M : ℝ}
    (hK : WKernel μ Kx) (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    {T0 : ℝ} (hT0 : 0 ≤ T0) :
    ContinuousOn (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      kp10PDerivS hK hTc hM q.1.1 q.1.2 q.2.1 q.2.2)
      ((Set.Icc (0 : ℝ) T0 ×ˢ Set.Icc (0 : ℝ) T0) ×ˢ
        (Set.univ : Set (Phase × Phase))) := by
  let R : ℝ := T0 + 1
  have hR0 : 0 ≤ R := by dsimp [R]; linarith
  have hsubI : ∀ x ∈ Set.Icc (0 : ℝ) T0, x ∈ Set.Icc (-R) R := by
    intro x hx
    dsimp [R]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨Bk, hBk0, hBk⟩ := M6.kp9_kpB_bound hK hTc hM (-R) R
  obtain ⟨B, hB0, hB⟩ := M6.kp10_kpC_bdd_R hK hTc hM hR0
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  -- basic continuous functions
  have hKcont : Continuous (fun p : ℝ × Phase × Phase => Kx p.1 p.2.1 p.2.2) := hK.cont
  have hBcont : Continuous (fun p : ℝ × ℝ × Phase × Phase =>
      M6.kpB hK Tx p.1 p.2.1 p.2.2.1 p.2.2.2) := M6.kpB_continuous hK hTc hM
  have hCcont : Continuous (fun p : ℝ × ℝ × Phase × Phase =>
      M6.kpC hK Tx p.1 p.2.1 p.2.2.1 p.2.2.2) := M6.kpC_continuous hK hTc hM
  -- functions of q : (ℝ×ℝ)×(Phase×Phase)
  have hKq : Continuous (fun q : DerivDom => Kx q.1.2 q.2.1 q.2.2) :=
    hKcont.comp (f := fun q : DerivDom => (q.1.2, q.2.1, q.2.2)) (by fun_prop)
  have hKq' : Continuous (fun q : DerivDom => Kx q.1.2 q.2.2 q.2.1) :=
    hKcont.comp (f := fun q : DerivDom => (q.1.2, q.2.2, q.2.1)) (by fun_prop)
  -- interval-integral primitives
  let IK : DerivDom → ℝ := fun q => ∫ r in q.1.2..q.1.1,
    M6.kpB hK Tx r q.1.2 q.2.1 q.2.2
  have hIKcont : Continuous IK := by
    have hF : Continuous (fun p : DerivDom × ℝ =>
        M6.kpB hK Tx p.2 p.1.1.2 p.1.2.1 p.1.2.2) :=
      hBcont.comp (f := fun p : DerivDom × ℝ =>
        (p.2, p.1.1.2, p.1.2.1, p.1.2.2)) (by fun_prop)
    have ha : Continuous (fun q : DerivDom => q.1.2) := continuous_snd.comp continuous_fst
    have hb : Continuous (fun q : DerivDom => q.1.1) := continuous_fst.comp continuous_fst
    exact M6.kp7_cont_var (F := fun (q : DerivDom) (r : ℝ) =>
      M6.kpB hK Tx r q.1.2 q.2.1 q.2.2) hF ha hb
  let IK' : DerivDom → ℝ := fun q => ∫ r in q.1.2..q.1.1,
    M6.kpB hK Tx r q.1.2 q.2.2 q.2.1
  have hIKcont' : Continuous IK' := by
    have hF : Continuous (fun p : DerivDom × ℝ =>
        M6.kpB hK Tx p.2 p.1.1.2 p.1.2.2 p.1.2.1) :=
      hBcont.comp (f := fun p : DerivDom × ℝ =>
        (p.2, p.1.1.2, p.1.2.2, p.1.2.1)) (by fun_prop)
    have ha : Continuous (fun q : DerivDom => q.1.2) := continuous_snd.comp continuous_fst
    have hb : Continuous (fun q : DerivDom => q.1.1) := continuous_fst.comp continuous_fst
    exact M6.kp7_cont_var (F := fun (q : DerivDom) (r : ℝ) =>
      M6.kpB hK Tx r q.1.2 q.2.2 q.2.1) hF ha hb
  -- derivative-difference factors
  have hDK1 : Continuous (fun q : DerivDom => Kx q.1.2 q.2.1 q.2.2 - IK q) := hKq.sub hIKcont
  have hDK2 : Continuous (fun q : DerivDom => Kx q.1.2 q.2.2 q.2.1 - IK' q) := hKq'.sub hIKcont'
  -- the outer integral integrand as a continuous function of (q,w)
  have hkpCw : Continuous (fun q : DerivDom × Phase =>
      M6.kpC hK Tx q.1.1.1 q.1.1.2 q.2 q.1.2.2) :=
    hCcont.comp (f := fun q : DerivDom × Phase =>
      (q.1.1.1, q.1.1.2, q.2, q.1.2.2)) (by fun_prop)
  have hkpCw' : Continuous (fun q : DerivDom × Phase =>
      M6.kpC hK Tx q.1.1.1 q.1.1.2 q.2 q.1.2.1) :=
    hCcont.comp (f := fun q : DerivDom × Phase =>
      (q.1.1.1, q.1.1.2, q.2, q.1.2.1)) (by fun_prop)
  let IK1w : DerivDom × Phase → ℝ := fun p => ∫ r in p.1.1.2..p.1.1.1,
    M6.kpB hK Tx r p.1.1.2 p.2 p.1.2.1
  have hIK1w : Continuous IK1w := by
    have hF : Continuous (fun q : (DerivDom × Phase) × ℝ =>
        M6.kpB hK Tx q.2 q.1.1.1.2 q.1.2 q.1.1.2.1) :=
      hBcont.comp (f := fun q : (DerivDom × Phase) × ℝ =>
        (q.2, q.1.1.1.2, q.1.2, q.1.1.2.1)) (by fun_prop)
    have ha : Continuous (fun p : DerivDom × Phase => p.1.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_fst)
    have hb : Continuous (fun p : DerivDom × Phase => p.1.1.1) :=
      continuous_fst.comp (continuous_fst.comp continuous_fst)
    exact M6.kp7_cont_var (F := fun (p : DerivDom × Phase) (r : ℝ) =>
      M6.kpB hK Tx r p.1.1.2 p.2 p.1.2.1) hF ha hb
  let IK2w : DerivDom × Phase → ℝ := fun p => ∫ r in p.1.1.2..p.1.1.1,
    M6.kpB hK Tx r p.1.1.2 p.2 p.1.2.2
  have hIK2w : Continuous IK2w := by
    have hF : Continuous (fun q : (DerivDom × Phase) × ℝ =>
        M6.kpB hK Tx q.2 q.1.1.1.2 q.1.2 q.1.1.2.2) :=
      hBcont.comp (f := fun q : (DerivDom × Phase) × ℝ =>
        (q.2, q.1.1.1.2, q.1.2, q.1.1.2.2)) (by fun_prop)
    have ha : Continuous (fun p : DerivDom × Phase => p.1.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_fst)
    have hb : Continuous (fun p : DerivDom × Phase => p.1.1.1) :=
      continuous_fst.comp (continuous_fst.comp continuous_fst)
    exact M6.kp7_cont_var (F := fun (p : DerivDom × Phase) (r : ℝ) =>
      M6.kpB hK Tx r p.1.1.2 p.2 p.1.2.2) hF ha hb
  have hKw1 : Continuous (fun p : DerivDom × Phase => Kx p.1.1.2 p.2 p.1.2.1) :=
    hKcont.comp (f := fun p : DerivDom × Phase => (p.1.1.2, p.2, p.1.2.1)) (by fun_prop)
  have hKw2 : Continuous (fun p : DerivDom × Phase => Kx p.1.1.2 p.2 p.1.2.2) :=
    hKcont.comp (f := fun p : DerivDom × Phase => (p.1.1.2, p.2, p.1.2.2)) (by fun_prop)
  let G : DerivDom × Phase → ℝ := fun p =>
    ((Kx p.1.1.2 p.2 p.1.2.1 - IK1w p) * M6.kpC hK Tx p.1.1.1 p.1.1.2 p.2 p.1.2.2 +
      M6.kpC hK Tx p.1.1.1 p.1.1.2 p.2 p.1.2.1 *
        (Kx p.1.1.2 p.2 p.1.2.2 - IK2w p))
  have hGcont : Continuous G :=
    ((hKw1.sub hIK1w).mul hkpCw).add (hkpCw'.mul (hKw2.sub hIK2w))
  -- continuity of the outer integral on the compact box
  have hOut : ContinuousOn (fun q : DerivDom =>
      ∫ w, ((Kx q.1.2 w q.2.1 - ∫ r in q.1.2..q.1.1, M6.kpB hK Tx r q.1.2 w q.2.1) *
          M6.kpC hK Tx q.1.1 q.1.2 w q.2.2 +
        M6.kpC hK Tx q.1.1 q.1.2 w q.2.1 *
          (Kx q.1.2 w q.2.2 - ∫ r in q.1.2..q.1.1, M6.kpB hK Tx r q.1.2 w q.2.2)) ∂μ)
      ((Set.Icc (0 : ℝ) T0 ×ˢ Set.Icc (0 : ℝ) T0) ×ˢ
        (Set.univ : Set (Phase × Phase))) := by
    refine continuousOn_of_dominated (s := (Set.Icc (0 : ℝ) T0 ×ˢ Set.Icc (0 : ℝ) T0) ×ˢ
        (Set.univ : Set (Phase × Phase)))
      (bound := fun _ : Phase => 2 * (CK + Bk * (2 * R)) * B) ?_ ?_ (integrable_const _) ?_
    · intro q _hq
      exact (hGcont.comp (f := fun w : Phase => (q, w)) (by fun_prop)).aestronglyMeasurable
    · intro q hq
      refine Filter.Eventually.of_forall fun w => ?_
      have hq1 : q.1.1 ∈ Set.Icc (0 : ℝ) T0 := hq.1.1
      have hq2 : q.1.2 ∈ Set.Icc (0 : ℝ) T0 := hq.1.2
      have hd1 : ‖Kx q.1.2 w q.2.1 - IK1w (q, w)‖ ≤ CK + Bk * (2 * R) :=
        M6.kp11_dkpC_bound hK hCK0 hCK hBk0 hBk (hsubI q.1.1 hq1)
          (hsubI q.1.2 hq2) w q.2.1
      have hd2 : ‖Kx q.1.2 w q.2.2 - IK2w (q, w)‖ ≤ CK + Bk * (2 * R) :=
        M6.kp11_dkpC_bound hK hCK0 hCK hBk0 hBk (hsubI q.1.1 hq1)
          (hsubI q.1.2 hq2) w q.2.2
      have hc1 : ‖M6.kpC hK Tx q.1.1 q.1.2 w q.2.2‖ ≤ B := by
        rw [Real.norm_eq_abs]
        exact hB q.1.1 (hsubI q.1.1 hq1) q.1.2 (hsubI q.1.2 hq2) w q.2.2
      have hc2 : ‖M6.kpC hK Tx q.1.1 q.1.2 w q.2.1‖ ≤ B := by
        rw [Real.norm_eq_abs]
        exact hB q.1.1 (hsubI q.1.1 hq1) q.1.2 (hsubI q.1.2 hq2) w q.2.1
      show ‖G (q, w)‖ ≤ 2 * (CK + Bk * (2 * R)) * B
      dsimp only [G]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have hpos : (0 : ℝ) ≤ CK + Bk * (2 * R) := by
        have := hCK0; have := hBk0; positivity
      nlinarith [norm_nonneg (Kx q.1.2 w q.2.1 - IK1w (q, w)),
        norm_nonneg (Kx q.1.2 w q.2.2 - IK2w (q, w)),
        mul_le_mul hd1 hc1 (norm_nonneg _) hpos,
        mul_le_mul hc2 hd2 (norm_nonneg _) hB0]
    · exact Filter.Eventually.of_forall fun w =>
        (hGcont.comp (f := fun q : DerivDom => (q, w)) (by fun_prop)).continuousOn
  -- assemble the derivative formula
  have hderiv_eq : (fun q : DerivDom => kp10PDerivS hK hTc hM q.1.1 q.1.2 q.2.1 q.2.2) =
      fun q : DerivDom => -((Kx q.1.2 q.2.1 q.2.2 - IK q) +
        (Kx q.1.2 q.2.2 q.2.1 - IK' q) +
        ∫ w, ((Kx q.1.2 w q.2.1 - ∫ r in q.1.2..q.1.1, M6.kpB hK Tx r q.1.2 w q.2.1) *
            M6.kpC hK Tx q.1.1 q.1.2 w q.2.2 +
          M6.kpC hK Tx q.1.1 q.1.2 w q.2.1 *
            (Kx q.1.2 w q.2.2 - ∫ r in q.1.2..q.1.1, M6.kpB hK Tx r q.1.2 w q.2.2)) ∂μ) := by
    funext q
    rfl
  rw [hderiv_eq]
  exact (((hDK1.continuousOn.add hDK2.continuousOn).add hOut).neg)

end RieszChaos.ProofsB
