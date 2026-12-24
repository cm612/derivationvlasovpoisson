module

public import RieszChaos.Proofs.RegBackward2
public import RieszChaos.Proofs.Propagator
public import RieszChaos.Proofs.BeTerminalC
public import RieszChaos.Proofs.BeTerminalRep
public import RieszChaos.Proofs.KernelP2

/-!
# Terminal-time kernel of the backward operator

Operator-level Duhamel formula for the clamped propagator
`V t s := pr_U Tx t s` with `P t s = 1 - (V t s)† ∘ V t s`:
`P t s = ∫ r in s..t, (V r s)† ∘ (Tx r + (Tx r)†) ∘ V r s`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct

namespace RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}

/-- Derivative of `t ↦ pr_U Tx t s` (first argument). -/
lemma bt_pr_U_hasDerivAt (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s t : ℝ) :
    HasDerivAt (fun σ => pr_U Tx σ s) (-(Tx t ∘L pr_U Tx t s)) t :=
  pr_W_hasDerivAt hTc hM s t

/-- Derivative of `t ↦ (V t s)† ∘ V t s`, with `V t s = pr_U Tx t s`. -/
lemma bt_UU_hasDerivAt (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s t : ℝ) :
    HasDerivAt (fun σ => (pr_U Tx σ s)† ∘L pr_U Tx σ s)
      (-((pr_U Tx t s)† ∘L ((Tx t)† + Tx t) ∘L pr_U Tx t s)) t := by
  have hV := bt_pr_U_hasDerivAt hTc hM s t
  have hA : HasDerivAt (fun σ => (pr_U Tx σ s)†)
      (-((pr_U Tx t s)† ∘L (Tx t)†)) t := by
    have h := rb_adjoint_hasDerivWithinAt
      (I := univ) (s := t) (H := fun σ => pr_U Tx σ s) (H' := -(Tx t ∘L pr_U Tx t s))
      hV.hasDerivWithinAt
    rw [hasDerivWithinAt_univ] at h
    convert h using 1
    rw [map_neg ContinuousLinearMap.adjoint, ContinuousLinearMap.adjoint_comp]
  have h := hA.clm_comp hV
  convert h using 1
  simp only [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ← ContinuousLinearMap.comp_assoc]
  abel

/-- Continuity of `r ↦ (V r s)†` and of `r ↦ V r s`. -/
lemma bt_pr_U_continuous (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s : ℝ) :
    Continuous fun r => pr_U Tx r s :=
  continuous_iff_continuousAt.2 fun t => (bt_pr_U_hasDerivAt hTc hM s t).continuousAt

lemma bt_adj_continuous (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s : ℝ) :
    Continuous fun r => (pr_U Tx r s)† := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h := rb_adjoint_hasDerivWithinAt
    (I := univ) (s := t) (H := fun σ => pr_U Tx σ s) (H' := -(Tx t ∘L pr_U Tx t s))
    (bt_pr_U_hasDerivAt hTc hM s t).hasDerivWithinAt
  exact (hasDerivWithinAt_univ.1 h).continuousAt

/-- Operator-level Duhamel formula for `P t s = 1 - V† V`. -/
theorem bt_op_ftc (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s t : ℝ) :
    (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - (pr_U Tx t s)† ∘L pr_U Tx t s =
      ∫ r in s..t, (pr_U Tx r s)† ∘L ((Tx r)† + Tx r) ∘L pr_U Tx r s := by
  set F : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := fun σ => 1 - (pr_U Tx σ s)† ∘L pr_U Tx σ s with hF
  set g : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := fun r =>
    (pr_U Tx r s)† ∘L ((Tx r)† + Tx r) ∘L pr_U Tx r s with hg
  have hderiv : ∀ x ∈ uIcc s t, HasDerivAt F (g x) x := by
    intro x _
    have h := (bt_UU_hasDerivAt hTc hM s x).const_sub (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    convert h using 1
    simp [hg]
  have hcont : Continuous g := by
    have h1 := bt_adj_continuous hTc hM s
    have h2 := bt_pr_U_continuous hTc hM s
    have hA : Continuous fun r => (Tx r)† :=
      ContinuousLinearMap.adjoint.isometry.continuous.comp hTc
    have h3 : Continuous fun r => (Tx r)† + Tx r := hA.add hTc
    exact h1.clm_comp (h3.clm_comp h2)
  have hint : IntervalIntegrable g volume s t := hcont.intervalIntegrable s t
  have hFs : F s = 0 := by
    simp only [hF, pr_U_self, ContinuousLinearMap.adjoint_one]
    ext x
    simp
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [this, hFs, sub_zero]




lemma bt_op_selfadj (T V : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    (V† ∘L (T† + T) ∘L V)† = V† ∘L (T† + T) ∘L V := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, map_add ContinuousLinearMap.adjoint,
    ContinuousLinearMap.adjoint_adjoint, add_comm T, ← ContinuousLinearMap.comp_assoc]

lemma bt_op_cont (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s : ℝ) :
    Continuous fun r => (pr_U Tx r s)† ∘L ((Tx r)† + Tx r) ∘L pr_U Tx r s := by
  have hA : Continuous fun r => (Tx r)† :=
    ContinuousLinearMap.adjoint.isometry.continuous.comp hTc
  exact (bt_adj_continuous hTc hM s).clm_comp (((hA.add hTc)).clm_comp (bt_pr_U_continuous hTc hM s))

lemma bt_btC_eq {Kx : ℝ → Phase → Phase → ℝ} {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hK : GlobalKernel μ Kx) {a b s r : ℝ} (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) :
    btC (Tx := Tx) hK a b (s, r) = kpC hK Tx r s := by
  funext z z'
  show kpC hK Tx (kpProj a b r) (kpProj a b s) z z' = kpC hK Tx r s z z'
  rw [bt_kpProj_id hr, bt_kpProj_id hs]

lemma bt_int_col {P : Phase → Phase → ℝ} (hP : Continuous fun p : Phase × Phase => P p.1 p.2)
    {C : ℝ} (hPb : ∀ z z', |P z z'| ≤ C) (z0 : Phase) :
    Integrable (fun z => P z0 z) μ :=
  Integrable.mono' (integrable_const C)
    (hP.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hPb z0 z)

/-- Symmetry of the integrand kernel, from self-adjointness of the operator. -/
theorem bt_btQ_symm {Kx : ℝ → Phase → Phase → ℝ} {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    [MeasureTheory.Measure.IsOpenPosMeasure μ]
    (hK : GlobalKernel μ Kx) (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    {a b : ℝ} (hab : a ≤ b) {s r : ℝ} (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) (z z' : Phase) :
    btQ μ (btB Kx) (btC (Tx := Tx) hK a b) (s, r) z z' =
      btQ μ (btB Kx) (btC (Tx := Tx) hK a b) (s, r) z' z := by
  have hfam := bt_famQ (μ := μ) (bt_famB hK) (bt_famC (μ := μ) hK hTc hM hab)
  have hc : Continuous fun p : Phase × Phase => btQ μ (btB Kx) (btC (Tx := Tx) hK a b) (s, r) p.1 p.2 :=
    bt_slice_cont hfam (s, r)
  obtain ⟨CQ, hCQ⟩ := bt_slice_bdd hfam (s, r)
  have hrep := bt_q_rep hK hTc hM hR hab hs hr
  have hT := bt_rep_adj hc (B := CQ) hCQ hrep
  rw [bt_op_selfadj] at hT
  have hc2 : Continuous fun p : Phase × Phase =>
      transposedKernel (btQ μ (btB Kx) (btC (Tx := Tx) hK a b) (s, r)) p.1 p.2 :=
    bt_slice_cont (bq_transpose hfam) (s, r)
  have key := bq_unique (K₁ := btQ μ (btB Kx) (btC (Tx := Tx) hK a b) (s, r))
    (K₂ := transposedKernel (btQ μ (btB Kx) (btC (Tx := Tx) hK a b) (s, r)))
    hc hc2 ⟨CQ, hCQ⟩ ⟨CQ, fun z z' => hCQ z' z⟩ hrep hT
  exact key z z'

/-- Interval representation with either orientation of the endpoints. -/
theorem bt_rep_interval_all {K : ℝ → Phase → Phase → ℝ} {Op : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hK : Continuous fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2) {C : ℝ}
    (hKb : ∀ r z z', |K r z z'| ≤ C) (hOp : Continuous Op)
    (hrep : ∀ r, RepresentsIntegralOperator (K r) (Op r)) (s t : ℝ) :
    RepresentsIntegralOperator (fun z z' => ∫ r in s..t, K r z z') (∫ r in s..t, Op r) := by
  rcases le_total s t with h | h
  · exact bq_rep_interval h hK hKb hOp hrep
  · have h' := bq_rep_interval h hK hKb hOp hrep
    have e1 : (fun z z' => ∫ r in s..t, K r z z') = fun z z' => -∫ r in t..s, K r z z' := by
      funext z z'
      exact (intervalIntegral.integral_symm t s)
    have e2 : (∫ r in s..t, Op r) = -∫ r in t..s, Op r := intervalIntegral.integral_symm t s
    rw [e1, e2]
    intro φ
    rw [show ∀ (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (x : Lp ℝ 2 μ), (-A) x = -(A x) from fun _ _ => rfl]
    filter_upwards [h' φ, Lp.coeFn_neg ((∫ r in t..s, Op r) φ)] with z hz hz2
    rw [hz2, Pi.neg_apply, hz]
    simp only [neg_mul, integral_neg]

/-- Terminal-time kernel: the regularised backward kernel `Pk` is the time integral of the
kernel `q s r` (a `BqFam` family, symmetric and separately centred for `s, r` in `[a, b]`). -/
theorem bq_terminal [MeasureTheory.Measure.IsOpenPosMeasure μ] {a b : ℝ} (hab : a ≤ b)
    {Kx : ℝ → Phase → Phase → ℝ} {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hK : GlobalKernel μ Kx) (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    {UR : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hUR : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, UR t s = pr_U Tx t s)
    {Pk : ℝ → ℝ → Phase → Phase → ℝ}
    (hPk : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      RepresentsIntegralOperator (Pk s t) (1 - (UR t s)† ∘L UR t s))
    (hPkc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Continuous fun p : Phase × Phase => Pk s t p.1 p.2)
    (hPkb : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∃ C : ℝ, ∀ z z', |Pk s t z z'| ≤ C) :
    ∃ q : ℝ → ℝ → Phase → Phase → ℝ,
      BqFam μ (fun p : ℝ × ℝ => q p.1 p.2) ∧
      (∀ s ∈ Icc a b, ∀ r ∈ Icc a b, ∀ z z', q s r z z' = q s r z' z) ∧
      (∀ s ∈ Icc a b, ∀ r ∈ Icc a b, IsSeparatelyCentredKernel μ (q s r)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z z',
        Pk s t z z' = ∫ r in s..t, q s r z z' ∂volume) := by
  set B := btB Kx with hBdef
  set C := btC (Tx := Tx) hK a b with hCdef
  have hfam := bt_famQ (μ := μ) (bt_famB hK) (bt_famC (μ := μ) hK hTc hM hab)
  refine ⟨fun s r => btQ μ B C (s, r), hfam, ?_, ?_, ?_⟩
  · intro s hs r hr z z'
    exact bt_btQ_symm hK hTc hM hR hab hs hr z z'
  · intro s hs r hr
    have hB1 : ∀ w, ∫ z, B (s, r) z w ∂μ = 0 := by
      intro w
      have hKc := bt_slice_cont (bt_famK hK) r
      obtain ⟨CK, hCK⟩ := bt_slice_bdd (bt_famK hK) r
      have i1 : Integrable (fun z => Kx r z w) μ := bt_int_row hKc hCK w
      have i2 : Integrable (fun z => Kx r w z) μ := bt_int_col hKc hCK w
      show ∫ z, (Kx r z w + Kx r w z) ∂μ = 0
      rw [integral_add i1 i2, (hK.centred r).2 w, (hK.centred r).1 w, add_zero]
    have hC1 : ∀ w, ∫ z, C (s, r) w z ∂μ = 0 := by
      intro w
      rw [hCdef, bt_btC_eq hK hs hr]
      exact kp12_kpC_zero_z' hK hTc hM r s w
    have hcen := bt_btQ_centre (μ := μ) (bt_famB hK) (bt_famC (μ := μ) hK hTc hM hab) (s, r) hB1 hC1
    refine ⟨fun z => ?_, fun z' => hcen z'⟩
    have h2 : ∫ z', btQ μ B C (s, r) z z' ∂μ = ∫ z', btQ μ B C (s, r) z' z ∂μ := by
      congr 1
      funext z'
      exact bt_btQ_symm hK hTc hM hR hab hs hr z z'
    rw [h2]
    exact hcen z
  · intro s hs t ht z z'
    have hsub : uIcc s t ⊆ Icc a b := Set.uIcc_subset_Icc hs ht
    have hfamC := hfam.cont
    have hK' : Continuous fun q : ℝ × (Phase × Phase) =>
        btQ μ B C (s, kpProj a b q.1) q.2.1 q.2.2 :=
      hfam.cont.comp ((continuous_const.prodMk ((kpProj_continuous a b).comp continuous_fst)).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))
    obtain ⟨CQ, _, hCQ⟩ := hfam.bdd
    have hOpK : Continuous fun r : ℝ => (pr_U Tx (kpProj a b r) s)† ∘L
        ((Tx (kpProj a b r))† + Tx (kpProj a b r)) ∘L pr_U Tx (kpProj a b r) s :=
      (bt_op_cont hTc hM s).comp (kpProj_continuous a b)
    have hrepK : ∀ r : ℝ, RepresentsIntegralOperator (btQ μ B C (s, kpProj a b r))
        ((pr_U Tx (kpProj a b r) s)† ∘L ((Tx (kpProj a b r))† + Tx (kpProj a b r)) ∘L
          pr_U Tx (kpProj a b r) s) :=
      fun r => bt_q_rep hK hTc hM hR hab hs (kpProj_mem hab r)
    have h0 := bt_rep_interval_all (μ := μ) (K := fun r => btQ μ B C (s, kpProj a b r))
      (Op := fun r => (pr_U Tx (kpProj a b r) s)† ∘L
        ((Tx (kpProj a b r))† + Tx (kpProj a b r)) ∘L pr_U Tx (kpProj a b r) s)
      hK' (C := CQ) (fun r z z' => hCQ (s, kpProj a b r) z z') hOpK hrepK s t
    have eOp : (∫ r in s..t, (pr_U Tx (kpProj a b r) s)† ∘L
        ((Tx (kpProj a b r))† + Tx (kpProj a b r)) ∘L pr_U Tx (kpProj a b r) s) =
        ∫ r in s..t, (pr_U Tx r s)† ∘L ((Tx r)† + Tx r) ∘L pr_U Tx r s := by
      refine intervalIntegral.integral_congr (fun r hr => ?_)
      show _ = _
      rw [bt_kpProj_id (hsub hr)]
    have eK : (fun z z' => ∫ r in s..t, btQ μ B C (s, kpProj a b r) z z') =
        fun z z' => ∫ r in s..t, btQ μ B C (s, r) z z' := by
      funext z z'
      refine intervalIntegral.integral_congr (fun r hr => ?_)
      show btQ μ B C (s, kpProj a b r) z z' = btQ μ B C (s, r) z z'
      rw [bt_kpProj_id (hsub hr)]
    have hA : RepresentsIntegralOperator (fun z z' => ∫ r in s..t, btQ μ B C (s, r) z z')
        (∫ r in s..t, (pr_U Tx r s)† ∘L ((Tx r)† + Tx r) ∘L pr_U Tx r s) := by
      rw [← eK, ← eOp]
      exact h0
    have hP : RepresentsIntegralOperator (Pk s t)
        (∫ r in s..t, (pr_U Tx r s)† ∘L ((Tx r)† + Tx r) ∘L pr_U Tx r s) := by
      rw [← bt_op_ftc hTc hM s t]
      have h1 := hPk s hs t ht
      rw [hUR t ht s hs] at h1
      exact h1
    have hcont : Continuous fun p : Phase × Phase => ∫ r in s..t, btQ μ B C (s, r) p.1 p.2 := by
      have hf : Continuous fun q : (Phase × Phase) × ℝ => btQ μ B C (s, q.2) q.1.1 q.1.2 :=
        hfam.cont.comp ((continuous_const.prodMk continuous_snd).prodMk
          ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (x : Phase × Phase) (r : ℝ) => btQ μ B C (s, r) x.1 x.2) hf s t
    have hbd : ∃ C' : ℝ, ∀ z z', |∫ r in s..t, btQ μ B C (s, r) z z'| ≤ C' := by
      refine ⟨CQ * |t - s|, fun z z' => ?_⟩
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := s) (b := t) (C := CQ) (f := fun r => btQ μ B C (s, r) z z')
        (fun r _ => by rw [Real.norm_eq_abs]; exact hCQ (s, r) z z')
      rwa [Real.norm_eq_abs] at h2
    have key := bq_unique (K₁ := Pk s t) (K₂ := fun z z' => ∫ r in s..t, btQ μ B C (s, r) z z')
      (hPkc s hs t ht) hcont (hPkb s hs t ht) hbd hP hA
    exact key z z'


end RieszChaos.Proofs
