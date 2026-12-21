module

public import CoulombCutoff.Long.S5Paths.PathsBootstrapGroupAux
public import CoulombCutoff.Long.S5Paths.PartnerFlowAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- External acceleration relative to a given finite group: the far force of all particles
plus the near force of the particles outside the group. -/
noncomputable def pathsBootstrapExternal {N : ℕ} (χ : ℝ → ℝ) (Kε : Pos → Pos) (b : ℝ)
    (A : Finset (Fin N)) (Z : Config N) (i : Fin N) : Pos :=
  (N : ℝ)⁻¹ • (∑ k ∈ Finset.univ.erase i, farKernelLong χ Kε b ((Z i).1 - (Z k).1)) +
  (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ \ A,
    (Kε ((Z i).1 - (Z k).1) - farKernelLong χ Kε b ((Z i).1 - (Z k).1))

/-- The kernel removed from the far part inherits oddness and continuity. -/
theorem pathsBootstrap_near_kernel {ω ε C₀ b : ℝ} (hω : ω = 1 ∨ ω = -1)
    {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    (hε : 0 < ε) (hb : 0 < b) :
    let G (x : Pos) := Kε x - farKernelLong χ Kε b x
    Continuous G ∧ (∀ x, G (-x) = -G x) ∧
      ∀ x, ‖G x‖ ≤ (4 * max 1 |C₀|) * (ε + ‖x‖) ^ (-(2 : ℝ)) := by
  dsimp only
  have hfar : Continuous (farKernelLong χ Kε b) := by
    unfold farKernelLong
    exact hK.continuous.sub ((hχ.contDiff.continuous.comp
      ((continuous_const.mul continuous_norm).div_const b)).smul hK.continuous)
  refine ⟨hK.continuous.sub hfar, ?_, ?_⟩
  · intro x
    simp [farKernelLong, hK.odd, norm_neg, smul_neg]
  · intro x
    have hω' : |ω| ≤ (1 : ℝ) := by rcases hω with rfl | rfl <;> norm_num
    exact (partnerNearForce_bounds hχ hb x).1.trans (cutoffKernel_norm_le_s3 hK hω' hε x)

/-- A finite group enumerated by its canonical equivalence has the same sums on and off
a distinguished label. -/
theorem pathsBootstrap_enum_sums {N : ℕ} (A : Finset (Fin N)) (j : Fin A.card)
    (F : Fin N → Pos) :
    let e := A.equivFin.symm
    (∑ k : Fin A.card, F (e k).1) = ∑ k ∈ A, F k ∧
      (∑ k ∈ Finset.univ.erase j, F (e k).1) = ∑ k ∈ A.erase (e j).1, F k := by
  classical
  dsimp only
  have hfull : (∑ k : Fin A.card, F (A.equivFin.symm k).1) = ∑ k ∈ A, F k := by
    rw [← A.sum_attach, Finset.attach_eq_univ]
    exact A.equivFin.symm.sum_comp (fun k : A => F k.1)
  refine ⟨hfull, ?_⟩
  apply add_right_cancel (b := F (A.equivFin.symm j).1)
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ _),
    Finset.sum_erase_add _ _ (A.equivFin.symm j).2]
  exact hfull

/-- The particle acceleration splits into the near force within the group and the
external acceleration. -/
theorem pathsBootstrap_split_force {N : ℕ} (χ : ℝ → ℝ) (Kε : Pos → Pos) (b : ℝ)
    (Z : Config N) (A : Finset (Fin N)) {i : Fin N} (hi : i ∈ A) :
    particleForce Kε Z i =
      (N : ℝ)⁻¹ • (∑ k ∈ A.erase i,
        (Kε ((Z i).1 - (Z k).1) - farKernelLong χ Kε b ((Z i).1 - (Z k).1))) +
      pathsBootstrapExternal χ Kε b A Z i := by
  classical
  let G (k : Fin N) := Kε ((Z i).1 - (Z k).1) - farKernelLong χ Kε b ((Z i).1 - (Z k).1)
  let F (k : Fin N) := farKernelLong χ Kε b ((Z i).1 - (Z k).1)
  have he : (Finset.univ.erase i \ A.erase i) = Finset.univ \ A := by
    ext k
    by_cases h : k = i
    · simp [h, hi]
    · simp [h]
  have hs := Finset.sum_sdiff (s₁ := A.erase i) (s₂ := Finset.univ.erase i)
    (f := G) (Finset.erase_subset_erase i (Finset.subset_univ A))
  rw [he] at hs
  unfold particleForce pathsBootstrapExternal
  change _ = (N : ℝ)⁻¹ • (∑ k ∈ A.erase i, G k) +
    ((N : ℝ)⁻¹ • (∑ k ∈ Finset.univ.erase i, F k) + (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ \ A, G k)
  rw [← smul_add, ← smul_add]
  congr 1
  calc
    _ = ∑ k ∈ Finset.univ.erase i, (G k + F k) := Finset.sum_congr rfl fun k _ => by
      dsimp [G, F]
      abel
    _ = _ := by rw [Finset.sum_add_distrib, ← hs]; abel

/-- Motion of one distinguished group member compared with its Vlasov characteristic.
The only remaining group-dependent input is an integral bound for the external acceleration. -/
theorem pathsBootstrap_velocity_step {N : ℕ} {ω : ℝ} {f : ℝ → Phase → ℝ}
    (hsol : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ)
    {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {Kε : Pos → Pos} {β C₀ b : ℝ}
    (hK : IsCutoffKernel ω (cutoffScale β N) C₀ Kε) (hω : ω = 1 ∨ ω = -1)
    (hb : 0 < b) (hN : 1 ≤ N) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (Z₀ : Config N)
    (A : Finset (Fin N)) {i : Fin N} (hi : i ∈ A) {K D a t : ℝ} (hK0 : 0 ≤ K) (hat : a ≤ t)
    (hg : PathsBootstrapGroupBound (4 * max 1 |C₀|) K A.card)
    (hExt : ∀ j ∈ A, (∫ s in a..t, ‖pathsBootstrapExternal χ Kε b A (Φ s Z₀) j -
      selfField ω f s (φ s 0 (Z₀ i)).1‖) ≤ D) :
    ‖(Φ t Z₀ i).2 - (φ t 0 (Z₀ i)).2‖ ≤ ‖(Φ a Z₀ i).2 - (φ a 0 (Z₀ i)).2‖ +
      K * etaScale β N + (2 * K + 1) * ((A.card : ℝ) * D) := by
  classical
  let e := A.equivFin.symm
  let j := A.equivFin ⟨i, hi⟩
  have hej : (e j).1 = i := by simp [e, j]
  let X (k : Fin A.card) (s : ℝ) := (Φ s Z₀ (e k).1).1
  let V (k : Fin A.card) (s : ℝ) := (Φ s Z₀ (e k).1).2
  let B (k : Fin A.card) (s : ℝ) := pathsBootstrapExternal χ Kε b A (Φ s Z₀) (e k).1
  let u (s : ℝ) := selfField ω f s (φ s 0 (Z₀ i)).1
  let G (x : Pos) := Kε x - farKernelLong χ Kε b x
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hN0 _
  obtain ⟨hG, hodd, hGb⟩ := pathsBootstrap_near_kernel hω hχ hK hε hb
  have hfar : Continuous (farKernelLong χ Kε b) := by
    have h : Continuous (fun x => Kε x - G x) := hK.continuous.sub hG
    convert h using 1
    ext x
    dsimp [G]
    abel
  have hc (k : Fin N) : Continuous (fun s => Φ s Z₀ k) :=
    continuous_iff_continuousAt.2 (fun s => (hasDerivAt_pi.mp (hΦ.deriv Z₀ s) k).continuousAt)
  have hpos (k : Fin N) : Continuous (fun s => (Φ s Z₀ k).1) := continuous_fst.comp (hc k)
  have hvel (k : Fin N) : Continuous (fun s => (Φ s Z₀ k).2) := continuous_snd.comp (hc k)
  have hbc (k : Fin A.card) : Continuous (B k) := by
    unfold B pathsBootstrapExternal
    have h1 : Continuous (fun s : ℝ => ∑ l ∈ Finset.univ.erase (e k).1,
        farKernelLong χ Kε b ((Φ s Z₀ (e k).1).1 - (Φ s Z₀ l).1)) :=
      continuous_finsetSum _ (fun l _ => hfar.comp ((hpos (e k).1).sub (hpos l)))
    have h2 : Continuous (fun s : ℝ => ∑ l ∈ Finset.univ \ A,
        G ((Φ s Z₀ (e k).1).1 - (Φ s Z₀ l).1)) :=
      continuous_finsetSum _ (fun l _ => hG.comp ((hpos (e k).1).sub (hpos l)))
    exact (h1.const_smul ((N : ℝ)⁻¹)).add (h2.const_smul ((N : ℝ)⁻¹))
  have hu : Continuous u := by
    have hh : Continuous (fun s => φ s 0 (Z₀ i)) :=
      continuous_iff_continuousAt.2 (fun s => (hφ.deriv 0 (Z₀ i) s).continuousAt)
    exact hsol.field_continuous.comp (continuous_id.prodMk (continuous_fst.comp hh))
  have hXd (k : Fin A.card) (s : ℝ) : HasDerivAt (X k) (V k s) s := by
    simpa [X, V, Function.comp_def, particleField] using
      (hasFDerivAt_fst (𝕜 := ℝ) (p := Φ s Z₀ (e k).1)).comp_hasDerivAt s
        (hasDerivAt_pi.mp (hΦ.deriv Z₀ s) (e k).1)
  have hVd (k : Fin A.card) (s : ℝ) : HasDerivAt (V k)
      ((N : ℝ)⁻¹ • (∑ l ∈ Finset.univ.erase k, G (X k s - X l s)) + B k s) s := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := Φ s Z₀ (e k).1)).comp_hasDerivAt s
        (hasDerivAt_pi.mp (hΦ.deriv Z₀ s) (e k).1)
    have h' : HasDerivAt (V k) (particleForce Kε (Φ s Z₀) (e k).1) s := by
      simpa [V, Function.comp_def, particleField] using h
    rw [pathsBootstrap_split_force χ Kε b _ A (e k).2] at h'
    have hsum := (pathsBootstrap_enum_sums A k (fun l => G ((Φ s Z₀ (e k).1).1 - (Φ s Z₀ l).1))).2
    exact h'.congr_deriv ((congrArg (fun z : Pos => ((N : ℝ)⁻¹ • z) + B k s) hsum).symm)
  have hXI (k : Fin A.card) (s : ℝ) (hs : s ∈ Set.Icc a t) :
      X k s = X k a + ∫ r in a..s, V k r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hXd k r)
      ((hvel (e k).1).intervalIntegrable _ _)]
    abel
  have hVI (k : Fin A.card) (s : ℝ) (hs : s ∈ Set.Icc a t) :
      V k s = V k a + ∫ r in a..s, ((N : ℝ)⁻¹ • (∑ l ∈ Finset.univ.erase k,
        G (X k r - X l r)) + B k r) := by
    have hsum : Continuous (fun r : ℝ => ∑ l ∈ Finset.univ.erase k, G (X k r - X l r)) :=
      continuous_finsetSum _ fun l _ => hG.comp ((hpos (e k).1).sub (hpos (e l).1))
    have hi : IntervalIntegrable (fun r => (N : ℝ)⁻¹ • (∑ l ∈ Finset.univ.erase k,
        G (X k r - X l r)) + B k r) volume a s :=
      ((hsum.const_smul ((N : ℝ)⁻¹)).add (hbc k)).intervalIntegrable a s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hVd k r) hi]
    abel
  have hVr : (∫ s in a..t, u s) = (φ t 0 (Z₀ i)).2 - (φ a 0 (Z₀ i)).2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hu.intervalIntegrable a t)
    intro s _
    simpa [u, Function.comp_def] using
      (hasFDerivAt_snd (𝕜 := ℝ) (p := φ s 0 (Z₀ i))).comp_hasDerivAt s (hφ.deriv 0 (Z₀ i) s)
  have hgroup := pathsBootstrap_group_common hK0 (Finset.card_pos.mpr ⟨i, hi⟩) hg hN hε
    G hG.measurable hodd hGb hat X V B (fun k => (hbc k).intervalIntegrable a t)
    (fun k => (hpos (e k).1).continuousOn) hXI hVI u (hu.intervalIntegrable _ _) j ⟨hat, le_rfl⟩
  have hsum : (∫ s in a..t, ∑ k, ‖B k s - u s‖) ≤ (A.card : ℝ) * D := by
    rw [intervalIntegral.integral_finsetSum (f := fun k s => ‖B k s - u s‖) (fun k _ => ((hbc k).sub hu).norm.intervalIntegrable a t)]
    calc
      _ ≤ ∑ _k : Fin A.card, D := Finset.sum_le_sum (fun k _ => hExt (e k).1 (e k).2)
      _ = _ := by simp
  rw [hVr, show ((N : ℝ) * cutoffScale β N) ^ (-(1 / 2 : ℝ)) = etaScale β N from rfl] at hgroup
  have hh : ‖(Φ t Z₀ i).2 - (Φ a Z₀ i).2 - ((φ t 0 (Z₀ i)).2 - (φ a 0 (Z₀ i)).2)‖ ≤
      K * etaScale β N + (2 * K + 1) * ((A.card : ℝ) * D) := by
    have h := hgroup.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity)))
    simpa only [V, hej] using h
  calc
    _ = ‖((Φ a Z₀ i).2 - (φ a 0 (Z₀ i)).2) +
      ((Φ t Z₀ i).2 - (Φ a Z₀ i).2 - ((φ t 0 (Z₀ i)).2 - (φ a 0 (Z₀ i)).2))‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by linarith only [hh])

/-- Integrating the velocity error on a stopped prefix costs its length times the
local error threshold. -/
theorem pathsBootstrap_position_step {N : ℕ} {ω : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ)
    (Z₀ : Config N) (i : Fin N) {a t E : ℝ} (hat : a ≤ t)
    (hstop : ∀ s ∈ Set.Icc a t, phaseDist (Φ s Z₀ i) (φ s 0 (Z₀ i)) ≤ E) :
    ‖(Φ t Z₀ i).1 - (φ t 0 (Z₀ i)).1‖ ≤
      ‖(Φ a Z₀ i).1 - (φ a 0 (Z₀ i)).1‖ + E * (t - a) := by
  let X (s : ℝ) := (Φ s Z₀ i).1 - (φ s 0 (Z₀ i)).1
  let V (s : ℝ) := (Φ s Z₀ i).2 - (φ s 0 (Z₀ i)).2
  have hd (s : ℝ) (_ : s ∈ Set.Icc a t) : HasDerivWithinAt X (V s) (Set.Icc a t) s := by
    have h1 : HasDerivAt (fun r => (Φ r Z₀ i).1) ((Φ s Z₀ i).2) s := by
      simpa [Function.comp_def, particleField] using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := Φ s Z₀ i)).comp_hasDerivAt s
          (hasDerivAt_pi.mp (hΦ.deriv Z₀ s) i)
    have h2 : HasDerivAt (fun r => (φ r 0 (Z₀ i)).1) ((φ s 0 (Z₀ i)).2) s := by
      simpa only [refPos, refVel, zero_add] using pathAux_refPos_hasDerivAt hφ 0 (Z₀ i) s
    exact (h1.sub h2).hasDerivWithinAt
  have hv (s : ℝ) (hs : s ∈ Set.Icc a t) : ‖V s‖ ≤ E :=
    (le_add_of_nonneg_left (norm_nonneg (X s))).trans (hstop s hs)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hv (convex_Icc _ _)
    ⟨le_rfl, hat⟩ ⟨hat, le_rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hat)] at hh
  change ‖X t‖ ≤ ‖X a‖ + E * (t - a)
  have ht := norm_add_le (X t - X a) (X a)
  rw [sub_add_cancel] at ht
  linarith only [ht, hh]

end CoulombCutoff
