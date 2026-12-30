module

public import RieszChaos.ProofsB.MshC1
public import RieszChaos.ProofsB.MshLag
public import RieszChaos.ProofsB.MshKernel
public import RieszChaos.ProofsB.MicTrunc
public import RieszChaos.Estimates.MicroDefs

/-!
# `SmoothSymmetricCorrection` for the shell pair average and its truncation (`MshSSC`)

The pair average `P_r = pairKernelAverage (micTriKernel T h β Φ r)` is used through the clamped
time `micClamp T r`. The clamp agrees with `r` on `[0, T+1]`, where all the properties that enter
`SmoothSymmetricCorrection` (transport, `C¹`, bounds) are needed, and it makes the observable
globally measurable, which the structure requires for every `r ∈ ℝ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- The pair average with clamped time, as a configuration observable. -/
noncomputable def mshPClamp {N : ℕ} (T h : ℝ) (β : ℝ → Phase → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : ConfigObservable N :=
  fun r Z => pairKernelAverage (micTriKernel T h β Φ (micClamp T r)) Z

/-- Global joint continuity of the clamped triangular kernel. -/
lemma msh_micTri_clamp_continuous {α T h : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ)
    {β : ℝ → Phase → Phase → ℝ}
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))) :
    Continuous (fun q : ℝ × (Phase × Phase) =>
      micTriKernel T h β Φ (micClamp T q.1) q.2.1 q.2.2) := by
  have hΦ := msh_Phi3_continuousOn hframe
  have hcr : Continuous (fun k : (ℝ × (Phase × Phase)) × ℝ =>
      micClamp T (micClamp T k.1.1 + k.2)) :=
    (micClamp_continuous T).comp
      (((micClamp_continuous T).comp (continuous_fst.comp continuous_fst)).add continuous_snd)
  have hcs : Continuous (fun k : (ℝ × (Phase × Phase)) × ℝ => micClamp T k.1.1) :=
    (micClamp_continuous T).comp (continuous_fst.comp continuous_fst)
  have hΦ1 : Continuous (fun k : (ℝ × (Phase × Phase)) × ℝ =>
      Φ (micClamp T (micClamp T k.1.1 + k.2)) (micClamp T k.1.1) k.1.2.1) :=
    hΦ.comp_continuous (f := fun k : (ℝ × (Phase × Phase)) × ℝ =>
      ((micClamp T (micClamp T k.1.1 + k.2), micClamp T k.1.1, k.1.2.1) : ℝ × ℝ × Phase))
      (hcr.prodMk (hcs.prodMk (by fun_prop)))
      (fun k => ⟨micClamp_mem hT _, micClamp_mem hT _, mem_univ _⟩)
  have hΦ2 : Continuous (fun k : (ℝ × (Phase × Phase)) × ℝ =>
      Φ (micClamp T (micClamp T k.1.1 + k.2)) (micClamp T k.1.1) k.1.2.2) :=
    hΦ.comp_continuous (f := fun k : (ℝ × (Phase × Phase)) × ℝ =>
      ((micClamp T (micClamp T k.1.1 + k.2), micClamp T k.1.1, k.1.2.2) : ℝ × ℝ × Phase))
      (hcr.prodMk (hcs.prodMk (by fun_prop)))
      (fun k => ⟨micClamp_mem hT _, micClamp_mem hT _, mem_univ _⟩)
  have hB : Continuous (fun k : (ℝ × (Phase × Phase)) × ℝ =>
      β (micClamp T (micClamp T k.1.1 + k.2)) (Φ (micClamp T (micClamp T k.1.1 + k.2))
        (micClamp T k.1.1) k.1.2.1) (Φ (micClamp T (micClamp T k.1.1 + k.2))
        (micClamp T k.1.1) k.1.2.2)) :=
    hβc.comp_continuous (f := fun k : (ℝ × (Phase × Phase)) × ℝ =>
      ((micClamp T (micClamp T k.1.1 + k.2), (Φ (micClamp T (micClamp T k.1.1 + k.2))
        (micClamp T k.1.1) k.1.2.1, Φ (micClamp T (micClamp T k.1.1 + k.2))
        (micClamp T k.1.1) k.1.2.2)) : ℝ × Phase × Phase))
      (hcr.prodMk (hΦ1.prodMk hΦ2))
      (fun k => ⟨micClamp_mem hT _, mem_univ _⟩)
  have hF : Continuous (fun k : (ℝ × (Phase × Phase)) × ℝ =>
      (1 - k.2 / h) * β (micClamp T (micClamp T k.1.1 + k.2)) (Φ (micClamp T (micClamp T k.1.1 + k.2))
        (micClamp T k.1.1) k.1.2.1) (Φ (micClamp T (micClamp T k.1.1 + k.2))
        (micClamp T k.1.1) k.1.2.2)) :=
    ((continuous_const.sub (continuous_snd.div_const h))).mul hB
  have hint : Continuous (fun q : ℝ × (Phase × Phase) => ∫ u in (0 : ℝ)..h,
      (1 - u / h) * β (micClamp T (micClamp T q.1 + u)) (Φ (micClamp T (micClamp T q.1 + u))
        (micClamp T q.1) q.2.1) (Φ (micClamp T (micClamp T q.1 + u)) (micClamp T q.1) q.2.2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (q : ℝ × (Phase × Phase)) (u : ℝ) =>
      (1 - u / h) * β (micClamp T (micClamp T q.1 + u)) (Φ (micClamp T (micClamp T q.1 + u))
        (micClamp T q.1) q.2.1) (Φ (micClamp T (micClamp T q.1 + u)) (micClamp T q.1) q.2.2)) hF 0 h
  unfold micTriKernel
  exact hint

/-- Bound on the triangular kernel from a uniform bound on `β` over `[0, T+1]`. -/
lemma msh_micTri_abs_le {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) (hh : 0 < h) {β : ℝ → Phase → Phase → ℝ}
    {Cβ : ℝ} (hC0 : 0 ≤ Cβ)
    (hβb : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase, |β t z z'| ≤ Cβ)
    (r : ℝ) (z z' : Phase) :
    |micTriKernel T h β Φ r z z'| ≤ Cβ * h := by
  unfold micTriKernel
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := Cβ)
    (f := fun u : ℝ => (1 - u / h) * β (micClamp T (r + u)) (Φ (micClamp T (r + u)) r z)
      (Φ (micClamp T (r + u)) r z')) (by
      intro u hu
      rw [Set.uIoc_of_le hh.le] at hu
      have hu0 : 0 ≤ u / h := div_nonneg hu.1.le hh.le
      have hu1 : u / h ≤ 1 := (div_le_one hh).2 hu.2
      rw [Real.norm_eq_abs, abs_mul]
      have hw : |1 - u / h| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have hb := hβb (micClamp T (r + u)) (micClamp_mem hT (r + u))
        (Φ (micClamp T (r + u)) r z) (Φ (micClamp T (r + u)) r z')
      have hm := mul_le_mul hw hb (abs_nonneg _) zero_le_one
      rwa [one_mul] at hm)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh] at hbound
  exact hbound

/-- The pair average is invariant under relabelling of the particles, for symmetric kernels. -/
lemma msh_pairAvg_perm {N : ℕ} (P : Phase → Phase → ℝ) (hP : ∀ a b, P a b = P b a)
    (Z : Config N) (σ : Equiv.Perm (Fin N)) :
    pairKernelAverage P (Z ∘ σ) = pairKernelAverage P Z := by
  have hG : ∀ W : Config N, 2 * ∑ i : Fin N, ∑ j : Fin N, (if i < j then P (W i) (W j) else 0) =
      ∑ i : Fin N, ∑ j : Fin N, (if i = j then 0 else P (W i) (W j)) := by
    intro W
    have hF' : ∑ i : Fin N, ∑ j : Fin N, (if j < i then P (W i) (W j) else 0) =
        ∑ i : Fin N, ∑ j : Fin N, (if i < j then P (W i) (W j) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      by_cases h : a < b
      · have h' : ¬ b < a := not_lt.2 h.le
        simp [h, h', hP]
      · by_cases h2 : b < a
        · simp [h, h2, hP]
        · simp [h, h2]
    have hsplit : ∀ i j : Fin N, (if i < j then P (W i) (W j) else 0) +
        (if j < i then P (W i) (W j) else 0) = (if i = j then 0 else P (W i) (W j)) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne, not_lt.2 h.le]
      · simp [h]
      · simp [h, h.ne', not_lt.2 h.le]
    have hsum : ∑ i : Fin N, ∑ j : Fin N, ((if i < j then P (W i) (W j) else 0) +
        (if j < i then P (W i) (W j) else 0)) =
        ∑ i : Fin N, ∑ j : Fin N, (if i = j then 0 else P (W i) (W j)) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hsplit i j))
    simp only [Finset.sum_add_distrib] at hsum
    rw [hF'] at hsum
    linarith
  have hGσ : ∑ i : Fin N, ∑ j : Fin N, (if i = j then 0 else P (Z (σ i)) (Z (σ j))) =
      ∑ i : Fin N, ∑ j : Fin N, (if i = j then 0 else P (Z i) (Z j)) := by
    set H : Fin N → Fin N → ℝ := fun a b => if a = b then 0 else P (Z a) (Z b) with hH
    have e1 : ∀ i j : Fin N, (if i = j then (0 : ℝ) else P (Z (σ i)) (Z (σ j))) = H (σ i) (σ j) := by
      intro i j
      by_cases h : i = j
      · simp [hH, h]
      · have : σ i ≠ σ j := fun e => h (σ.injective e)
        simp [hH, h, this]
    simp only [e1]
    have inner : ∀ i : Fin N, ∑ j : Fin N, H (σ i) (σ j) = ∑ j : Fin N, H (σ i) j :=
      fun i => Equiv.sum_comp σ (H (σ i))
    rw [Finset.sum_congr rfl (fun i _ => inner i)]
    exact Equiv.sum_comp σ (fun a => ∑ j : Fin N, H a j)
  have h1 := hG (Z ∘ σ)
  have h2 := hG Z
  have h3 : ∑ i : Fin N, ∑ j : Fin N, (if i = j then 0 else P ((Z ∘ σ) i) ((Z ∘ σ) j)) =
      ∑ i : Fin N, ∑ j : Fin N, (if i = j then 0 else P (Z i) (Z j)) := hGσ
  have h4 : ∑ i : Fin N, ∑ j : Fin N, (if i < j then P ((Z ∘ σ) i) ((Z ∘ σ) j) else 0) =
      ∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0) := by
    have : 2 * ∑ i : Fin N, ∑ j : Fin N, (if i < j then P ((Z ∘ σ) i) ((Z ∘ σ) j) else 0) =
        2 * ∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0) := by
      rw [h1, h2, h3]
    linarith
  unfold pairKernelAverage
  rw [h4]


/-- Symmetry of the triangular kernel from symmetry of `β`. -/
lemma msh_micTri_symm {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {β : ℝ → Phase → Phase → ℝ} (hβs : ∀ t z z', β t z z' = β t z' z) (r : ℝ) (a b : Phase) :
    micTriKernel T h β Φ r a b = micTriKernel T h β Φ r b a := by
  unfold micTriKernel
  congr 1
  funext u
  rw [hβs]

/-- Measurability of the clamped pair observable on `ℝ × Config N`. -/
lemma msh_mshPClamp_measurable {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {β : ℝ → Phase → Phase → ℝ}
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))) :
    Measurable (Function.uncurry (mshPClamp (N := N) T h β Φ)) := by
  have hK := msh_micTri_clamp_continuous (h := h) hT hframe hβc
  have hterm : ∀ i j : Fin N, Measurable (fun p : ℝ × Config N =>
      if i < j then micTriKernel T h β Φ (micClamp T p.1) (p.2 i) (p.2 j) else 0) := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, if_true]
      exact (hK.comp (by fun_prop : Continuous fun p : ℝ × Config N =>
        (p.1, (p.2 i, p.2 j)))).measurable
    · simp only [hij, if_false]
      exact measurable_const
  unfold mshPClamp pairKernelAverage
  exact measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
    Finset.measurable_sum _ (fun j _ => hterm i j)))

/-- Uniform bound of the clamped pair observable on `[0, T+1]`. -/
lemma msh_mshPClamp_bounded {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) (hh : 0 < h)
    {β : ℝ → Phase → Phase → ℝ} {Cβ : ℝ} (hC0 : 0 ≤ Cβ)
    (hβb : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase, |β t z z'| ≤ Cβ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ Z : Config N,
      |mshPClamp (N := N) T h β Φ s Z| ≤ C := by
  have hc : 0 ≤ Cβ * h := mul_nonneg hC0 hh.le
  refine ⟨(N : ℝ)⁻¹ * ((N : ℝ) * (N : ℝ) * (Cβ * h)), by positivity, fun s hs Z => ?_⟩
  have hcell : ∀ i j : Fin N, |if i < j then micTriKernel T h β Φ (micClamp T s) (Z i) (Z j) else 0|
      ≤ Cβ * h := by
    intro i j
    split_ifs
    · exact msh_micTri_abs_le hT hframe hh hC0 hβb _ _ _
    · simpa using hc
  unfold mshPClamp pairKernelAverage
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg _))
  calc |∑ i : Fin N, ∑ j : Fin N, if i < j then micTriKernel T h β Φ (micClamp T s) (Z i) (Z j) else 0|
      ≤ ∑ i : Fin N, |∑ j : Fin N, if i < j then micTriKernel T h β Φ (micClamp T s) (Z i) (Z j) else 0|
        := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, Cβ * h :=
        Finset.sum_le_sum (fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun j _ => hcell i j)))
    _ = (N : ℝ) * (N : ℝ) * (Cβ * h) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- `C¹` regularity of the clamped pair observable on `[0, T+1] × Config N`. -/
lemma msh_mshPClamp_smooth {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hh : 0 < h) {β : ℝ → Phase → Phase → ℝ}
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => β t q.1 q.2) w)
    (hβpg : ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => β w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))) :
    ContDiffOn ℝ 1 (Function.uncurry (mshPClamp (N := N) T h β Φ))
      (profileTimeInterval T ×ˢ (univ : Set (Config N))) := by
  have hT : 0 < T := hbase.hT
  have hC := msh_micTri_contDiffOn hα hbase hframe hh hβc hβd hβpg
  have hc1 : ContDiffOn ℝ 1 (fun x : ℝ => micClamp T x) (profileTimeInterval T) :=
    contDiffOn_id.congr (fun x hx => micClamp_of_mem hx)
  have hclamp : ContDiffOn ℝ 1 (fun p : ℝ × Config N => micClamp T p.1)
      (profileTimeInterval T ×ˢ (univ : Set (Config N))) :=
    hc1.comp contDiffOn_fst (fun p hp => hp.1)
  have hterm : ∀ i j : Fin N, ContDiffOn ℝ 1 (fun p : ℝ × Config N =>
      if i < j then micTriKernel T h β Φ (micClamp T p.1) (p.2 i) (p.2 j) else 0)
      (profileTimeInterval T ×ˢ (univ : Set (Config N))) := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, if_true]
      have hmap : ContDiffOn ℝ 1 (fun p : ℝ × Config N =>
          ((micClamp T p.1, (p.2 i, p.2 j)) : ℝ × (Phase × Phase)))
          (profileTimeInterval T ×ˢ (univ : Set (Config N))) :=
        hclamp.prodMk ((((contDiff_apply ℝ (fun _ : Fin N => Phase) i).comp contDiff_snd).contDiffOn).prodMk
          (((contDiff_apply ℝ (fun _ : Fin N => Phase) j).comp contDiff_snd).contDiffOn))
      exact hC.comp hmap (fun p hp => ⟨micClamp_mem hT _, mem_univ _⟩)
    · simp only [hij, if_false]
      exact contDiffOn_const
  have hsum : ContDiffOn ℝ 1 (fun p : ℝ × Config N => ∑ i : Fin N, ∑ j : Fin N,
      if i < j then micTriKernel T h β Φ (micClamp T p.1) (p.2 i) (p.2 j) else 0)
      (profileTimeInterval T ×ˢ (univ : Set (Config N))) :=
    ContDiffOn.sum (fun i _ => ContDiffOn.sum (fun j _ => hterm i j))
  unfold mshPClamp pairKernelAverage
  exact contDiffOn_const.mul hsum

/-- Transport differentiability of the clamped pair observable, transferred from the unclamped
one on `[0, T+1]`. -/
lemma msh_mshPClamp_transport {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N} (hT : 0 < T) {β : ℝ → Phase → Phase → ℝ}
    (hTr : TransportDifferentiable T S
      (fun r W => pairKernelAverage (micTriKernel T h β Φ r) W)) :
    TransportDifferentiable T S (mshPClamp (N := N) T h β Φ) := by
  intro s hs Z hZ
  refine (hTr s hs Z hZ).congr (fun t ht => ?_) ?_
  · simp only [mshPClamp, micClamp_of_mem ht]
  · simp only [mshPClamp, micClamp_of_mem hs]

/-- The clamped shell pair average is a `SmoothSymmetricCorrection`. -/
theorem msh_pairAvg_ssc {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N} (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hh : 0 < h) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (rr : ℝ) (hrr : 0 < rr) (hS : IsRieszParticleFlow α S) :
    SmoothSymmetricCorrection T S (mshPClamp (N := N) T h (shellSymmetrisedKernel α χ rr f) Φ) := by
  have hT : 0 < T := hbase.hT
  have hβc := msh_shell_continuousOn hα hbase hχ hrr
  have hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => shellSymmetrisedKernel α χ rr f t q.1 q.2) w :=
    fun t ht w => msh_shell_differentiableAt hα hbase hχ hrr ht w
  have hβpg := msh_shell_fderiv_continuousOn hα hbase hχ hrr
  obtain ⟨C, hC0, hCb⟩ := msh_shell_bounded hα hbase hχ hrr
  have hTr := (msh_shell_lag hα hbase hframe hh χ hχ rr hrr hS).1
  refine
    { measurable := msh_mshPClamp_measurable (h := h) hT hframe hβc
      bounded := msh_mshPClamp_bounded hT hframe hh hC0 hCb
      transport := msh_mshPClamp_transport (α := α) (f := f) (Φ := Φ) (h := h) hT hTr
      smooth := msh_mshPClamp_smooth hα hbase hframe hh hβc hβd hβpg
      symmetric := ?_ }
  intro s σ Z
  unfold mshPClamp
  exact msh_pairAvg_perm (micTriKernel T h (shellSymmetrisedKernel α χ rr f) Φ (micClamp T s))
    (fun a b => msh_micTri_symm (T := T) (h := h) (α := α) (f := f) (Φ := Φ)
      (β := shellSymmetrisedKernel α χ rr f) (fun t z z' => mic_shell_symmetric α χ rr f t z z') (micClamp T s) a b) Z σ

/-- Truncation by a bounded `C¹` function with bounded derivative preserves the structure. -/
theorem msh_trunc_ssc {T : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    {P : ConfigObservable N} (hP : SmoothSymmetricCorrection T S P)
    {Λ : ℝ → ℝ} (hΛc : ContDiff ℝ 1 Λ) (hΛb : ∀ x, |Λ x| ≤ 2)
    {lam : ℝ} (hlam : 0 < lam) :
    SmoothSymmetricCorrection T S (micTruncObs Λ lam P) := by
  have hΛd : Differentiable ℝ Λ := hΛc.differentiable (by norm_num)
  refine
    { measurable := ?_
      bounded := ⟨2 * lam, by positivity, fun s _ Z => micTrunc_abs_le hΛb hlam _⟩
      transport := ?_
      smooth := ?_
      symmetric := ?_ }
  · exact measurable_const.mul (hΛc.continuous.measurable.comp (hP.measurable.div_const lam))
  · intro s hs Z hZ
    have hd := hP.transport s hs Z hZ
    have hg : DifferentiableWithinAt ℝ (micTrunc Λ lam) Set.univ (P s (S (s - s) Z)) :=
      (micTrunc_hasDerivAt hΛd hlam _).differentiableAt.differentiableWithinAt
    exact DifferentiableWithinAt.comp s hg hd (mapsTo_univ _ _)
  · have hf : ContDiff ℝ 1 (fun x : ℝ => lam * Λ (x / lam)) :=
      contDiff_const.mul (hΛc.comp (contDiff_id.div_const lam))
    exact hf.comp_contDiffOn hP.smooth
  · intro s σ Z
    simp only [micTruncObs, hP.symmetric s σ Z]


/-- First conjunct of `MicroIntegrable` for the clamped pair average: it is bounded and
measurable, hence integrable under the product law (a probability measure for `s ∈ [0, T+1]`). -/
theorem msh_mshPClamp_integrable {α T h : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hh : 0 < h)
    {β : ℝ → Phase → Phase → ℝ}
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    {Cβ : ℝ} (hC0 : 0 ≤ Cβ)
    (hβb : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase, |β t z z'| ≤ Cβ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Integrable (fun Z : Config N => mshPClamp (N := N) T h β Φ s Z) (productLaw f s N) := by
  have hT : 0 < T := hbase.hT
  have hprob : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  have hpl : IsProbabilityMeasure (productLaw f s N) :=
    isProbabilityMeasure_productLaw hprob
  obtain ⟨C, _, hCb⟩ := msh_mshPClamp_bounded (N := N) hT hframe hh hC0 hβb
  have hu : Measurable (Function.uncurry (mshPClamp (N := N) T h β Φ)) :=
    msh_mshPClamp_measurable (h := h) hT hframe hβc
  have hpair : Measurable (fun Z : Config N => ((s, Z) : ℝ × Config N)) :=
    Measurable.prodMk measurable_const measurable_id
  have hmeas : Measurable (fun Z : Config N => mshPClamp (N := N) T h β Φ s Z) :=
    Measurable.comp (f := fun Z : Config N => ((s, Z) : ℝ × Config N))
      (g := Function.uncurry (mshPClamp (N := N) T h β Φ)) hu hpair
  exact Integrable.of_bound hmeas.aestronglyMeasurable C
    (Eventually.of_forall (fun Z => by rw [Real.norm_eq_abs]; exact hCb s hs Z))

end RieszChaos.ProofsB
