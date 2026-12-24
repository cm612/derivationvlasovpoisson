module
public import RepulsiveChaos.Restart.Shell.Defs
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
namespace RepulsiveChaos
open Set Filter Topology

/-- Mean value bound on `(a, b)` for a function continuous on `[a, b]`. -/
theorem seg_open_bound {g g' : ℝ → Pos} {a b C : ℝ} (hab : a < b)
    (hc : ContinuousOn g (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Ioo a b, ‖g' t‖ ≤ C) : ‖g b - g a‖ ≤ C*(b-a) := by
  have closed : ∀ a' b' : ℝ, a < a' → a' ≤ b' → b' < b → ‖g b' - g a'‖ ≤ C*(b'-a') := by
    intro a' b' ha' hab' hb'
    have hmem : ∀ x ∈ Icc a' b', x ∈ Ioo a b :=
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := a') (b := b') (f' := g')
      (C := C) (fun x hx => (hd x (hmem x hx)).hasDerivWithinAt)
      (fun x hx => hb x (hmem x (Ico_subset_Icc_self hx))) b' ⟨hab', le_rfl⟩
    exact this
  have step1 : ∀ b' : ℝ, a < b' → b' < b → ‖g b' - g a‖ ≤ C*(b'-a) := by
    intro b' hab1 hbb
    have hcw : Tendsto g (𝓝[>] a) (𝓝 (g a)) :=
      (hc a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
    have hL : Tendsto (fun a' => ‖g b' - g a'‖) (𝓝[>] a) (𝓝 ‖g b' - g a‖) :=
      (tendsto_const_nhds.sub hcw).norm
    have hR : Tendsto (fun a' => C*(b'-a')) (𝓝[>] a) (𝓝 (C*(b'-a))) :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto a).mono_left
        nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto hL hR
    filter_upwards [Ioo_mem_nhdsGT hab1] with a' ha'
    exact closed a' b' ha'.1 ha'.2.le hbb
  have hcw2 : Tendsto g (𝓝[<] b) (𝓝 (g b)) :=
    (hc b ⟨hab.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Icc_self)
  have hL2 : Tendsto (fun b' => ‖g b' - g a‖) (𝓝[<] b) (𝓝 ‖g b - g a‖) :=
    (hcw2.sub tendsto_const_nhds).norm
  have hR2 : Tendsto (fun b' => C*(b'-a)) (𝓝[<] b) (𝓝 (C*(b-a))) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto b).mono_left
      nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto hL2 hR2
  filter_upwards [Ioo_mem_nhdsLT hab] with b' hb'
  exact step1 b' hb'.1 hb'.2

/-- Mean value bound allowing exceptions in the form of a proper case split. -/
theorem seg_no_exc {g g' : ℝ → Pos} {a b C : ℝ} (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hdb : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t ∧ ‖g' t‖ ≤ C) :
    ‖g b - g a‖ ≤ C*(b-a) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  · exact seg_open_bound h hc (fun t ht => (hdb t ht).1) (fun t ht => (hdb t ht).2)

/-- Mean value bound for a function whose derivative is bounded off a finite set. -/
theorem seg_finite_bound {g g' : ℝ → Pos} {C : ℝ} (S : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → ContinuousOn g (Icc a b) →
      (∀ t ∈ Ioo a b, t ∉ S → HasDerivAt g (g' t) t ∧ ‖g' t‖ ≤ C) →
      ‖g b - g a‖ ≤ C*(b-a) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro a b hab hc hdb
    by_cases hex : ∃ s ∈ S, s ∈ Ioo a b
    · obtain ⟨s, hsS, hs⟩ := hex
      have hsa : a < s := hs.1
      have hsb : s < b := hs.2
      have h1 := ih (S.erase s) (Finset.erase_ssubset hsS) (le_of_lt hsa)
        (hc.mono (Icc_subset_Icc le_rfl hsb.le))
        (fun t ht htS => hdb t ⟨ht.1, ht.2.trans hsb⟩
          (fun htS' => htS (Finset.mem_erase.mpr ⟨ne_of_lt ht.2, htS'⟩)))
      have h2 := ih (S.erase s) (Finset.erase_ssubset hsS) (le_of_lt hsb)
        (hc.mono (Icc_subset_Icc hsa.le le_rfl))
        (fun t ht htS => hdb t ⟨hsa.trans ht.1, ht.2⟩
          (fun htS' => htS (Finset.mem_erase.mpr ⟨ne_of_gt ht.1, htS'⟩)))
      calc ‖g b - g a‖ = ‖(g b - g s) + (g s - g a)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖g b - g s‖ + ‖g s - g a‖ := norm_add_le _ _
        _ ≤ C*(b-s) + C*(s-a) := add_le_add h2 h1
        _ = C*(b-a) := by ring
    · push_neg at hex
      exact seg_no_exc hab hc (fun t ht => hdb t ht (fun htS => hex t htS ht))

/-- A line meets a sphere in a finite set (a quadratic in the parameter). -/
theorem line_sphere_finite {x v : Pos} (c : ℝ) (hv : v ≠ 0) :
    {t : ℝ | ‖x + t • v‖ = c}.Finite := by
  set P : Polynomial ℝ := Polynomial.C (‖v‖^2) * Polynomial.X^2
    + Polynomial.C (2 * @inner ℝ _ _ x v) * Polynomial.X + Polynomial.C (‖x‖^2 - c^2) with hP
  have hP0 : P ≠ 0 := by
    intro h
    have ev : ∀ t : ℝ, ‖v‖^2 * t^2 + 2 * @inner ℝ _ _ x v * t + (‖x‖^2 - c^2) = 0 := by
      intro t
      have := congrArg (Polynomial.eval t) h
      simpa [hP] using this
    have h0 := ev 0
    have h1 := ev 1
    have hm := ev (-1)
    have hz : ‖v‖^2 * 2 = 0 := by norm_num at h0 h1 hm; linarith
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)) (by linarith)
  refine (Polynomial.finite_setOfPred_isRoot hP0).subset ?_
  intro t ht
  simp only [Set.mem_setOf_eq] at ht ⊢
  rw [Polynomial.IsRoot.def, hP]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hn : ‖x + t • v‖^2 = ‖x‖^2 + 2 * @inner ℝ _ _ x (t • v) + ‖t • v‖^2 := norm_add_sq_real x (t • v)
  have hn2 : @inner ℝ _ _ x (t • v) = t * @inner ℝ _ _ x v := real_inner_smul_right x v t
  have hn3 : ‖t • v‖^2 = t^2 * ‖v‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have key : ‖x + t • v‖^2 = c^2 := by rw [ht]
  rw [hn2, hn3] at hn
  linear_combination key - hn

/-- (RD5) A continuous map that is `C¹` off the sphere `|x| = c` with `‖Dk‖ ≤ B` there is `B`-Lipschitz. -/
theorem lipschitz_off_sphere {k : Pos → Pos} {c B : ℝ} (hk : Continuous k)
    (hd : ∀ x : Pos, ‖x‖ ≠ c → DifferentiableAt ℝ k x) (hB : ∀ x : Pos, ‖x‖ ≠ c → ‖fderiv ℝ k x‖ ≤ B) :
    ∀ x y : Pos, ‖k x - k y‖ ≤ B*‖x-y‖ := by
  intro x y
  rcases eq_or_ne x y with rfl | hne
  · simp
  have hv : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  set v : Pos := y - x with hv_def
  set ℓ : ℝ → Pos := fun t => x + t • v with hℓ
  have hline : ∀ t : ℝ, HasDerivAt ℓ v t := fun t => by
    have := ((hasDerivAt_id t).smul_const v).const_add x
    simpa [hℓ] using this
  have hgc : Continuous (fun t => k (ℓ t)) :=
    hk.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hfin := line_sphere_finite (x := x) (v := v) c hv
  have hdb : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ hfin.toFinset →
      HasDerivAt (fun t => k (ℓ t)) (fderiv ℝ k (ℓ t) v) t ∧
        ‖fderiv ℝ k (ℓ t) v‖ ≤ B*‖v‖ := by
    intro t _ ht
    have hne' : ‖ℓ t‖ ≠ c := fun h => ht ((Set.Finite.mem_toFinset hfin).mpr h)
    have hdiff : DifferentiableAt ℝ k (ℓ t) := hd _ hne'
    have hder : HasDerivAt (fun t => k (ℓ t)) (fderiv ℝ k (ℓ t) v) t :=
      hdiff.hasFDerivAt.comp_hasDerivAt t (hline t)
    refine ⟨hder, ?_⟩
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hB _ hne') (norm_nonneg v))
  have hbound := seg_finite_bound (g := fun t => k (ℓ t)) (g' := fun t => fderiv ℝ k (ℓ t) v)
    (C := B*‖v‖) hfin.toFinset zero_le_one hgc.continuousOn hdb
  have e1 : ℓ 1 = y := by simp [hℓ, hv_def]
  have e0 : ℓ 0 = x := by simp [hℓ]
  simp only [e1, e0] at hbound
  calc ‖k x - k y‖ = ‖k y - k x‖ := norm_sub_rev _ _
    _ ≤ B*‖v‖*(1-0) := hbound
    _ = B*‖x-y‖ := by rw [sub_zero, mul_one, hv_def, norm_sub_rev]

end RepulsiveChaos
