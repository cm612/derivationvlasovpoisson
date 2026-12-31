module

public import RieszChaos.ProofsB.DenseData.DexLadder2
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Port of `AlphaTwo.TwoLog`: derivative bounds for `log f_t` and the velocity score

For a general `DexDatum F` and horizon `T ≥ 0`: uniform bounds on all positive-order
phase derivatives of `log f_t` on `[-1,T+1]`, and the bounded Lipschitz velocity score
on the profile window.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace RieszChaos.ProofsB

open RieszChaos
open RepulsiveChaos.ExampleSplit

/-- Composition bound for positive-order derivatives which does not require a
bound on the zeroth derivative of `g`. -/
lemma dex_norm_iteratedFDeriv_comp_le_pos {n : ℕ} (hn : 1 ≤ n)
    {g : Phase → ℝ} {f : Phase → Phase} (hg : ContDiff ℝ n g) (hf : ContDiff ℝ n f) (x : Phase)
    {C D : ℝ} (hC : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n := by
  let g' : Phase → ℝ := fun y => g y - g (f x)
  have hg' : ContDiff ℝ n g' := hg.sub contDiff_const
  have hC' : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g' (f x)‖ ≤ max C 0 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [norm_iteratedFDeriv_zero]
      have h0 : g' (f x) = 0 := by simp [g']
      rw [h0, norm_zero]
      exact le_max_right _ _
    · have heq : iteratedFDeriv ℝ i g' (f x) = iteratedFDeriv ℝ i g (f x) := by
        simpa [g'] using iteratedFDeriv_sub_const_apply (𝕜 := ℝ) (f := g) (c := g (f x)) hpos
      rw [heq]
      exact (hC i hpos hi).trans (le_max_left _ _)
  have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := g') (f := f) hg' hf le_rfl x hC' hD
  have hsub : iteratedFDeriv ℝ n (g' ∘ f) x = iteratedFDeriv ℝ n (g ∘ f) x := by
    have hfun : g' ∘ f = fun z => (g ∘ f) z - g (f x) := rfl
    rw [hfun]
    exact iteratedFDeriv_sub_const_apply (𝕜 := ℝ) hn (f := g ∘ f) (c := g (f x))
  rw [hsub] at h
  refine h.trans ?_
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 le_rfl hn)
  have hm : max C 0 = C := max_eq_left hC0
  rw [hm]

/-- Smoothness of `log F` in phase variables. -/
lemma dex_log_contDiff {F : Phase → ℝ} (hF : DexDatum F) (n : ℕ) :
    ContDiff ℝ n (fun z : Phase => Real.log (F z)) := by
  have h := hF.contDiff.log (fun z => ne_of_gt (hF.pos z))
  exact h.of_le (by simp)

/-- Uniform bounds for all positive orders `1 ≤ j ≤ n` of `log F`. -/
lemma dex_log_deriv_bounds {F : Phase → ℝ} (hF : DexDatum F) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, 1 ≤ j → j ≤ n → ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun z : Phase => Real.log (F z)) z‖ ≤ C := by
  have hb : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (1 ≤ j → ∀ z : Phase, ‖iteratedFDeriv ℝ j (fun z : Phase => Real.log (F z)) z‖ ≤ C) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨C, hC0, hC⟩ := hF.logDeriv j (by omega)
      exact ⟨C, hC0, fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hj⟩
  choose C hC0 hC using hb
  refine ⟨∑ j ∈ Finset.range (n + 1), C j, Finset.sum_nonneg fun j _ => hC0 j, ?_⟩
  intro j hj1 hjn z
  have h1 := hC j hj1 z
  have hle : C j ≤ ∑ i ∈ Finset.range (n + 1), C i :=
    Finset.single_le_sum (f := C) (fun i _ => hC0 i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
  linarith [hC0 j]

/-- Uniform bounds for the positive-order derivatives of `log f_t` on `[-1,T+1]`. -/
theorem dex_log_f_deriv_bound {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hS : DexSetup T F f φ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ dexI T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (fun z' : Phase => Real.log (f t z')) z‖ ≤ C := by
  obtain ⟨Cφ, hCφ⟩ := (ladder hS (max 2 n) (le_max_left 2 n)).1
  set M : ℕ := max 2 n with hM
  have hMn : n ≤ M := le_max_right 2 n
  obtain ⟨Cg, hCg0, hCg⟩ := dex_log_deriv_bounds hS.dat n
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℝ, t0 ∈ dexI T := ⟨0, mem_dexI_zero hS.hT⟩
  obtain ⟨x0, _⟩ : ∃ x0 : Pos, True := ⟨0, trivial⟩
  have hCφ0 : 0 ≤ Cφ :=
    (norm_nonneg (iteratedFDeriv ℝ 0 (dexSelfE f t0) x0)).trans
      ((hCφ t0 ht0).1.2 0 (Nat.zero_le _) x0)
  set D : ℝ := max 1 Cφ with hDdef
  have hD1 : 1 ≤ D := by simp only [D]; exact le_max_left _ _
  have hDpos : 0 ≤ D := le_trans zero_le_one hD1
  refine ⟨n.factorial * Cg * D ^ n, ?_, fun t ht z => ?_⟩
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCg0) (pow_nonneg hDpos _)
  · have h0 : (0 : ℝ) ∈ dexI T := mem_dexI_zero hS.hT
    have hφd := (hCφ t ht).2 0 h0
    have hφcd : ContDiff ℝ n (φ 0 t) := hφd.1.of_le (by exact_mod_cast hMn)
    have hfun : (fun z' : Phase => Real.log (f t z')) =
        (fun y : Phase => Real.log (F y)) ∘ (φ 0 t) := by
      funext w
      simp [f_eq_comp hS t w]
    rw [hfun]
    have hC : ∀ j, 1 ≤ j → j ≤ n →
        ‖iteratedFDeriv ℝ j (fun y : Phase => Real.log (F y)) (φ 0 t z)‖ ≤ Cg :=
      fun j hj1 hj => hCg j hj1 hj (φ 0 t z)
    have hDb : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (φ 0 t) z‖ ≤ D ^ i := by
      intro i hi1 hi
      have hiM : i ≤ M := hi.trans hMn
      have h1 := hφd.2 i hi1 hiM z
      have hCφle : Cφ ≤ D := by simp only [D]; exact le_max_right _ _
      have h2 : Cφ ≤ D ^ i := hCφle.trans (le_self_pow₀ hD1 (by omega))
      exact h1.trans h2
    exact dex_norm_iteratedFDeriv_comp_le_pos hn (dex_log_contDiff hS.dat n) hφcd z hC hDb

/-- Formula for the velocity score as the Riesz representative of the velocity
component of `∇ log f_t`, on the window `t ∈ [-1,T+1]`. -/
lemma dex_velocityScore_eq_gradient {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hS : DexSetup T F f φ) {t : ℝ} (ht : t ∈ dexI T) (z : Phase) :
    velocityScore f t z =
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (fun z' : Phase => Real.log (f t z')) z).comp
          (ContinuousLinearMap.inr ℝ Pos Pos)) := by
  have hpos := dex_positive hS t z
  rw [velocityScore_of_pos f t z hpos]
  unfold gradient
  obtain ⟨C, c, hC0, hc, hdec⟩ := density_decay_nonneg hS (m := 1) (by norm_num) hS.ms_one
  have hcd : ContDiff ℝ 1 (f t) := (hdec t ht).1
  have hlog : DifferentiableAt ℝ (fun z' : Phase => Real.log (f t z')) z :=
    (hcd.log (fun z' => ne_of_gt (dex_positive hS t z'))).differentiable one_ne_zero z
  have hinner : HasFDerivAt (fun v : Pos => (z.1, v))
      (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hcomp := hlog.hasFDerivAt.comp z.2 hinner
  have hfd : fderiv ℝ (fun w : Pos => Real.log (f t (z.1, w))) z.2 =
      (fderiv ℝ (fun z' : Phase => Real.log (f t z')) z).comp
        (ContinuousLinearMap.inr ℝ Pos Pos) := by
    have h := hcomp.fderiv
    simpa [Function.comp_def] using h
  rw [hfd]

/-- Uniform boundedness and Lipschitz continuity of the velocity score on `[0,T+1]`. -/
theorem dex_score_boundedLipschitz {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hS : DexSetup T F f φ) :
    UniformBoundedLipschitzScore T f := by
  obtain ⟨C1, hC10, hC1⟩ := dex_log_f_deriv_bound hS (n := 1) (by norm_num)
  obtain ⟨C2, hC20, hC2⟩ := dex_log_f_deriv_bound hS (n := 2) (by norm_num)
  obtain ⟨C, c, hC0, hc, hdec⟩ := density_decay_nonneg hS (m := 2) (by norm_num) hS.base
  constructor
  · -- boundedness
    refine ⟨C1, hC10, fun t ht z => ?_⟩
    have htI := mem_dexI_of_mem_profileTimeInterval ht
    rw [dex_velocityScore_eq_gradient hS htI z, LinearIsometryEquiv.norm_map]
    have hinr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 :=
      ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
    calc ‖(fderiv ℝ (fun z' : Phase => Real.log (f t z')) z).comp
            (ContinuousLinearMap.inr ℝ Pos Pos)‖
        ≤ ‖fderiv ℝ (fun z' : Phase => Real.log (f t z')) z‖ *
            ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (fun z' : Phase => Real.log (f t z')) z‖ * 1 := by gcongr
      _ = ‖iteratedFDeriv ℝ 1 (fun z' : Phase => Real.log (f t z')) z‖ := by
          rw [norm_iteratedFDeriv_one, mul_one]
      _ ≤ C1 := hC1 t htI z
  · -- Lipschitz
    refine ⟨C2, hC20, fun t ht z z' => ?_⟩
    have htI := mem_dexI_of_mem_profileTimeInterval ht
    have hlogcd : ContDiff ℝ 2 (fun z' : Phase => Real.log (f t z')) :=
      (hdec t htI).1.log (fun z' => ne_of_gt (dex_positive hS t z'))
    let L : (Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ Pos Phase ℝ).flip (ContinuousLinearMap.inr ℝ Pos Pos)
    have hL : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
      calc ‖L y‖ = ‖y.comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ := rfl
        _ ≤ ‖y‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖y‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
        _ = 1 * ‖y‖ := by rw [mul_one, one_mul]
    let Φ : Phase → (Pos →L[ℝ] ℝ) := fun w => L (fderiv ℝ (fun z' : Phase => Real.log (f t z')) w)
    have hdiffΦ : ∀ w, DifferentiableAt ℝ Φ w := by
      intro w
      have hfd : DifferentiableAt ℝ (fderiv ℝ (fun z' : Phase => Real.log (f t z'))) w :=
        (hlogcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w
      exact L.differentiableAt.comp w hfd
    have hbdΦ : ∀ w ∈ (Set.univ : Set Phase), ‖fderiv ℝ Φ w‖ ≤ C2 := by
      intro w _
      have hfd : HasFDerivAt (fderiv ℝ (fun z' : Phase => Real.log (f t z')))
          (fderiv ℝ (fderiv ℝ (fun z' : Phase => Real.log (f t z'))) w) w :=
        ((hlogcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w).hasFDerivAt
      have hΦd : HasFDerivAt Φ (L.comp (fderiv ℝ (fderiv ℝ
          (fun z' : Phase => Real.log (f t z'))) w)) w :=
        L.hasFDerivAt.comp w hfd
      rw [hΦd.fderiv]
      have hnorm : ‖fderiv ℝ (fderiv ℝ (fun z' : Phase => Real.log (f t z'))) w‖ ≤ C2 := by
        have e1 : ‖fderiv ℝ (fderiv ℝ (fun z' : Phase => Real.log (f t z'))) w‖ =
            ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fun z' : Phase => Real.log (f t z'))) w‖ := by
          rw [norm_iteratedFDeriv_one]
        rw [e1]
        have e2 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fun z' : Phase => Real.log (f t z'))) w‖ =
            ‖iteratedFDeriv ℝ 2 (fun z' : Phase => Real.log (f t z')) w‖ := by
          simpa using (norm_iteratedFDeriv_fderiv (𝕜 := ℝ)
            (f := fun z' : Phase => Real.log (f t z')) (n := 1) (x := w))
        rw [e2]
        exact hC2 t htI w
      calc ‖(L.comp (fderiv ℝ (fderiv ℝ
              (fun z' : Phase => Real.log (f t z'))) w))‖
          ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ
              (fun z' : Phase => Real.log (f t z'))) w‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * C2 := mul_le_mul hL hnorm
          (norm_nonneg (fderiv ℝ (fderiv ℝ (fun z' : Phase => Real.log (f t z'))) w))
          zero_le_one
        _ = C2 := one_mul _
    have hLipΦ := Convex.norm_image_sub_le_of_norm_fderiv_le (f := Φ) (s := Set.univ)
      (fun w _ => hdiffΦ w) hbdΦ convex_univ (Set.mem_univ z') (Set.mem_univ z)
    have hval : ∀ w, velocityScore f t w =
        (InnerProductSpace.toDual ℝ Pos).symm (Φ w) := by
      intro w
      rw [dex_velocityScore_eq_gradient hS htI w]
      rfl
    calc ‖velocityScore f t z - velocityScore f t z'‖
        = ‖(InnerProductSpace.toDual ℝ Pos).symm (Φ z - Φ z')‖ := by
          rw [hval z, hval z']
          rw [← map_sub]
      _ = ‖Φ z - Φ z'‖ := LinearIsometryEquiv.norm_map _ _
      _ ≤ C2 * ‖z - z'‖ := by
          simpa [norm_sub_rev] using hLipΦ
      _ ≤ C2 * phaseDist z z' := by
          gcongr
          exact RieszChaos.I1.prod_norm_le_phaseDist z z'

end RieszChaos.ProofsB
