module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpTransport
public import CoulombCutoff.Infra.VP.BoundsParts.StagesAux
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# First-order score control for the transported non-Gaussian density

For a bounded `C¹` spatial field `E` with bounded spatial derivative, the
logarithm of the transported non-Gaussian density `spExpTransDens E` has a
bounded full phase derivative on any compact time interval `[0, τ]`, and
hence the velocity score `∇_v log f_t` is uniformly bounded on `[0, τ]`.
This is the first non-Gaussian score estimate towards the strong-profile
hypotheses; Lipschitz continuity of the score requires a second derivative
of the flow (a jet hypothesis on `E`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos

/-- Flow hypotheses for the Vlasov field of a bounded `C¹` spatial field
(copy of `CoulombCutoff.vlasovField_flowHyp_of_fderiv_bound`, with reference). -/
lemma spExp_vlasovField_flowHyp {E : ℝ → Pos → Pos}
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hEd : ∀ t, Differentiable ℝ (E t))
    (hDEc : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2))
    {K : ℝ} (hK : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ K) :
    Continuous (Function.uncurry (spVF E)) ∧ (∀ t, Differentiable ℝ (spVF E t)) ∧
      Continuous (fun p : ℝ × Phase => fderiv ℝ (spVF E p.1) p.2) ∧
      ∀ t z, ‖fderiv ℝ (spVF E t) z‖ ≤ 1 + K := by
  have hsp : spVF E = CoulombCutoff.vlasovField E := rfl
  rw [hsp]
  refine ⟨?_, fun t z => (CoulombCutoff.hasFDerivAt_vlasovField ((hEd t z.1).hasFDerivAt)).differentiableAt,
    ?_, fun t z => (CoulombCutoff.norm_fderiv_vlasovField_le (hEd t) z).trans (by linarith [hK t z.1])⟩
  · have : Continuous fun p : ℝ × Phase => E p.1 p.2.1 :=
      hEc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_snd.comp continuous_snd).prodMk this
  · have e : (fun p : ℝ × Phase => fderiv ℝ (CoulombCutoff.vlasovField E p.1) p.2) =
        fun p => CoulombCutoff.vlasovLinConst +
          CoulombCutoff.vlasovLinPart (fderiv ℝ (E p.1) p.2.1) := by
      funext p; rw [CoulombCutoff.fderiv_vlasovField_eq (hEd p.1)]
    rw [e]
    exact continuous_const.add (CoulombCutoff.vlasovLinPart.continuous.comp
      (hDEc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))

/-- Bound on the spatial derivative of the characteristic flow of a bounded
`C¹` field. -/
lemma spExp_flow_fderiv_bound {E : ℝ → Pos → Pos}
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hEd : ∀ t, Differentiable ℝ (E t))
    (hDEc : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2))
    {K : ℝ} (hK : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ K)
    (hL0 : 0 ≤ max 1 K)
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ max 1 K * ‖x - y‖)
    {t : ℝ} (ht0 : 0 ≤ t) (z : Phase) :
    ‖fderiv ℝ (spFlow E 0 t) z‖ ≤ Real.exp ((1 + K) * t) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  obtain ⟨hFc, hFd, hDF, hKb⟩ :=
    spExp_vlasovField_flowHyp hEc hEd hDEc hK
  let Kn : NNReal := ⟨1 + K, by linarith⟩
  have hKn : (Kn : ℝ) = 1 + K := rfl
  have hKb' : ∀ (t' : ℝ) (z' : Phase), ‖fderiv ℝ (CoulombCutoff.vlasovField E t') z'‖ ≤ Kn := fun t' z' => by
    rw [hKn]
    exact hKb t' z'
  have hφv : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField E) (spFlow E) := hφ
  obtain ⟨-, -, hbound⟩ := CoulombCutoff.flow_fderiv_continuous_bound hFc hFd hDF hKb' hφv 0 t
  have hbd := hbound z
  have hch : (Kn : ℝ) * |(0 : ℝ) - t| = (1 + K) * t := by
    rw [hKn, zero_sub, abs_neg, abs_of_nonneg ht0]
  calc ‖fderiv ℝ (spFlow E 0 t) z‖
      ≤ Real.exp ((Kn : ℝ) * |(0 : ℝ) - t|) := hbd
    _ = Real.exp ((1 + K) * t) := by rw [hch]

/-- On a short interval the full phase derivative of `log (spExpTransDens E t)` is
uniformly bounded. -/
theorem spExp_transDens_log_fderiv_bound {E : ℝ → Pos → Pos}
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hEd : ∀ t, Differentiable ℝ (E t))
    (hDEc : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2))
    {K : ℝ} (hK : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ K)
    {τ : ℝ} (hτ0 : 0 ≤ τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase,
      ‖fderiv ℝ (fun z' : Phase => Real.log (spExpTransDens E t z')) z‖ ≤ C := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
  have hL0 : 0 ≤ max 1 K := le_trans zero_le_one (le_max_left _ _)
  have hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ max 1 K * ‖x - y‖ := by
    intro t x y
    have hdiff : Differentiable ℝ (E t) := hEd t
    have hconv : Convex ℝ (Set.univ : Set Pos) := convex_univ
    have hderiv : ∀ w ∈ (Set.univ : Set Pos), DifferentiableAt ℝ (E t) w :=
      fun w _ => hdiff w
    have hbd : ∀ w ∈ (Set.univ : Set Pos), ‖fderiv ℝ (E t) w‖ ≤ max 1 K :=
      fun w _ => (hK t w).trans (le_max_right _ _)
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le (f := E t)
      (s := Set.univ) (C := max 1 K) hderiv hbd (Set.mem_univ x) (Set.mem_univ y)
    simpa [norm_sub_rev] using h
  refine ⟨2 * Real.exp ((1 + K) * τ), by positivity, fun t ht z => ?_⟩
  have hφdiff := spExp_flow_fderiv_bound hEc hEd hDEc hK hL0 hLip ht.1 z
  have hexp_le : Real.exp ((1 + K) * t) ≤ Real.exp ((1 + K) * τ) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left ht.2 (by linarith)
  have hDφ : DifferentiableAt ℝ (spFlow E 0 t) z := by
    have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
      spFlow_isFlow (spFlow_exists hL0 hEc hLip)
    obtain ⟨hFc, hFd, hDF, hKb⟩ :=
      spExp_vlasovField_flowHyp hEc hEd hDEc hK
    let Kn : NNReal := ⟨1 + K, by linarith⟩
    have hKn : (Kn : ℝ) = 1 + K := rfl
    have hKb' : ∀ (t' : ℝ) (z' : Phase), ‖fderiv ℝ (CoulombCutoff.vlasovField E t') z'‖ ≤ Kn :=
      fun t' z' => by rw [hKn]; exact hKb t' z'
    have hφv : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField E) (spFlow E) := hφ
    exact (CoulombCutoff.flow_fderiv_continuous_bound hFc hFd hDF hKb' hφv 0 t).1 z
  have hjb : HasFDerivAt (fun z' : Phase => japaneseBracket (spFlow E 0 t z'))
      ((fderiv ℝ japaneseBracket (spFlow E 0 t z)).comp (fderiv ℝ (spFlow E 0 t) z)) z := by
    have h := (japaneseBracket_hasFDerivAt (spFlow E 0 t z)).comp z hDφ.hasFDerivAt
    simpa [(japaneseBracket_hasFDerivAt (spFlow E 0 t z)).fderiv, Function.comp_def] using h
  have hlog : HasFDerivAt (fun z' : Phase => Real.log (spExpTransDens E t z'))
      (-((fderiv ℝ japaneseBracket (spFlow E 0 t z)).comp (fderiv ℝ (spFlow E 0 t) z))) z := by
    have hfun : (fun z' : Phase => Real.log (spExpTransDens E t z')) =
        fun z' : Phase => -japaneseBracket (spFlow E 0 t z') +
          (-Real.log (∫ w : Phase, spExpRaw w)) := by
      funext z'
      unfold spExpTransDens
      rw [log_spExpDatum_eq]
      ring
    rw [hfun]
    have h := hjb.neg.add_const (-Real.log (∫ w : Phase, spExpRaw w))
    simpa [Function.comp_def] using h
  rw [hlog.fderiv]
  have hcomp : ‖(fderiv ℝ japaneseBracket (spFlow E 0 t z)).comp
      (fderiv ℝ (spFlow E 0 t) z)‖ ≤
      ‖fderiv ℝ japaneseBracket (spFlow E 0 t z)‖ * ‖fderiv ℝ (spFlow E 0 t) z‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have h1 := japaneseBracket_fderiv_norm_le (spFlow E 0 t z)
  have h2 := hφdiff.trans hexp_le
  have hop0 : 0 ≤ ‖fderiv ℝ (spFlow E 0 t) z‖ := norm_nonneg _
  have hcomb : ‖(fderiv ℝ japaneseBracket (spFlow E 0 t z)).comp
      (fderiv ℝ (spFlow E 0 t) z)‖ ≤ 2 * Real.exp ((1 + K) * τ) := by
    calc ‖(fderiv ℝ japaneseBracket (spFlow E 0 t z)).comp
          (fderiv ℝ (spFlow E 0 t) z)‖
        ≤ ‖fderiv ℝ japaneseBracket (spFlow E 0 t z)‖ *
            ‖fderiv ℝ (spFlow E 0 t) z‖ := hcomp
      _ ≤ 2 * Real.exp ((1 + K) * τ) := by
          have := mul_le_mul h1 h2 hop0 (by norm_num : (0 : ℝ) ≤ 2)
          simpa [mul_assoc] using this
  calc ‖-((fderiv ℝ japaneseBracket (spFlow E 0 t z)).comp (fderiv ℝ (spFlow E 0 t) z))‖
      = ‖(fderiv ℝ japaneseBracket (spFlow E 0 t z)).comp
          (fderiv ℝ (spFlow E 0 t) z)‖ := norm_neg _
    _ ≤ 2 * Real.exp ((1 + K) * τ) := hcomb

/-- Uniform bound on the velocity score of the transported non-Gaussian density
on a compact time interval. -/
theorem spExp_transDens_score_le {E : ℝ → Pos → Pos}
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hEd : ∀ t, Differentiable ℝ (E t))
    (hDEc : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2))
    {K : ℝ} (hK : ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (E t) x‖ ≤ K)
    {τ : ℝ} (hτ0 : 0 ≤ τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase,
      ‖velocityScore (spExpTransDens E) t z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := spExp_transDens_log_fderiv_bound hEc hEd hDEc hK hτ0
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hpos : 0 < spExpTransDens E t z := by
    unfold spExpTransDens spExpDatum
    exact mul_pos (inv_pos.mpr spExpRaw_integral_pos) (spExpRaw_pos _)
  rw [velocityScore_of_pos _ _ _ hpos]
  let L : Phase →L[ℝ] ℝ := fderiv ℝ (fun z' : Phase => Real.log (spExpTransDens E t z')) z
  have hL : ‖L‖ ≤ C := hC t ht z
  have hin : HasFDerivAt (fun w : Pos => ((z.1, w) : Phase))
      (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hlogd : DifferentiableAt ℝ (fun z' : Phase => Real.log (spExpTransDens E t z')) z := by
    have hpos' : spExpTransDens E t z ≠ 0 := ne_of_gt hpos
    have hfun : (fun z' : Phase => Real.log (spExpTransDens E t z')) =
        fun z' => -japaneseBracket (spFlow E 0 t z') + (-Real.log (∫ w : Phase, spExpRaw w)) := by
      funext z'
      unfold spExpTransDens
      rw [log_spExpDatum_eq]
      ring
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (fun z' : Phase => japaneseBracket (spFlow E 0 t z')) z := by
      have hL0 : 0 ≤ max 1 K := le_trans zero_le_one (le_max_left _ _)
      have hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ max 1 K * ‖x - y‖ := by
        intro r x y
        have hdiffE : Differentiable ℝ (E r) := hEd r
        have hconv : Convex ℝ (Set.univ : Set Pos) := convex_univ
        have hderiv : ∀ w ∈ (Set.univ : Set Pos), DifferentiableAt ℝ (E r) w :=
          fun w _ => hdiffE w
        have hbd : ∀ w ∈ (Set.univ : Set Pos), ‖fderiv ℝ (E r) w‖ ≤ max 1 K :=
          fun w _ => (hK r w).trans (le_max_right _ _)
        have h := hconv.norm_image_sub_le_of_norm_fderiv_le (f := E r)
          (s := Set.univ) (C := max 1 K) hderiv hbd (Set.mem_univ x) (Set.mem_univ y)
        simpa [norm_sub_rev] using h
      have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
        spFlow_isFlow (spFlow_exists hL0 hEc hLip)
      have hDφ : DifferentiableAt ℝ (spFlow E 0 t) z := by
        obtain ⟨hFc, hFd, hDF, hKb⟩ :=
          spExp_vlasovField_flowHyp hEc hEd hDEc hK
        have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
        let Kn : NNReal := ⟨1 + K, by linarith⟩
        have hKn : (Kn : ℝ) = 1 + K := rfl
        have hKb' : ∀ (t' : ℝ) (z' : Phase), ‖fderiv ℝ (CoulombCutoff.vlasovField E t') z'‖ ≤ Kn :=
          fun t' z' => by rw [hKn]; exact hKb t' z'
        have hφv : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField E) (spFlow E) := hφ
        exact (CoulombCutoff.flow_fderiv_continuous_bound hFc hFd hDF hKb' hφv 0 t).1 z
      exact (japaneseBracket_hasFDerivAt (spFlow E 0 t z)).comp z hDφ.hasFDerivAt |>.differentiableAt
    exact hdiff.neg.add_const _
  have hsl : HasFDerivAt (fun w : Pos => Real.log (spExpTransDens E t (z.1, w)))
      (L.comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 := by
    simpa [L, Function.comp_def] using (hlogd.hasFDerivAt).comp z.2 hin
  have hgrad : gradient (fun w : Pos => Real.log (spExpTransDens E t (z.1, w))) z.2 =
      (toDual ℝ Pos).symm (L.comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    rw [gradient]
    exact congrArg (toDual ℝ Pos).symm hsl.fderiv
  rw [hgrad]
  have hnorm : ‖(toDual ℝ Pos).symm (L.comp (ContinuousLinearMap.inr ℝ Pos Pos))‖ =
      ‖L.comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ :=
    (toDual ℝ Pos).symm.norm_map _
  rw [hnorm]
  calc ‖L.comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
      ≤ ‖L‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * 1 := by
        gcongr
        exact ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
    _ = C := mul_one _

end RieszChaos.I1
