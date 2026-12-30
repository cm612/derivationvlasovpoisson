module

public import ChaosF.Section4.Proofs.WtsSum
public import ChaosF.Section4.Proofs.WtsTest
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelTime
public import ChaosF.Gen.KernelVel

/-! The deterministic estimate of `work_to_signed` on one inner step. -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical RepulsiveChaos ChaosF.S4
open scoped ENNReal

variable {N : ℕ}

/-- The full centred row of `K^R` over the list `S`, on the reference paths `x`. -/
noncomputable def wts_W (E : Env) (χ : ℝ → ℝ) (x : ℝ → Fin N → Pos) (S : Finset (Fin N)) (u : ℝ) (i : Fin N) : Pos :=
  charge N • ∑ j ∈ S.erase i, (nearK E χ N (x u i - x u j) - forceMean (nearK E χ N) E.f u (x u i))

/-- The split of the full row: list part of `P`, its mean, the full centred far row, the omitted sources. -/
lemma wts_W_split (Fk Pk : Pos → Pos) (S : Finset (Fin N)) (X : Fin N → Pos) (i : Fin N) (hi : i ∈ S)
    (c : ℝ) (a b : Pos) :
    c • ∑ j ∈ S.erase i, ((Pk (X i - X j) + Fk (X i - X j)) - (a + b)) =
      c • (∑ j ∈ S.erase i, Pk (X i - X j)) - (c * (S.erase i).card) • a +
        c • (∑ k ∈ univ.erase i, (Fk (X i - X k) - b)) - c • (∑ k ∈ Sᶜ, (Fk (X i - X k) - b)) := by
  have h : ∑ k ∈ univ.erase i, (Fk (X i - X k) - b) =
      (∑ j ∈ S.erase i, (Fk (X i - X j) - b)) + ∑ k ∈ Sᶜ, (Fk (X i - X k) - b) := by
    have he : univ.erase i = (S.erase i) ∪ Sᶜ := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_compl]
      constructor
      · intro hk
        by_cases hkS : k ∈ S
        · exact Or.inl ⟨hk, hkS⟩
        · exact Or.inr hkS
      · rintro (⟨hk, _⟩ | hk)
        · exact hk
        · exact fun h => hk (h ▸ hi)
    rw [he, sum_union]
    exact Finset.disjoint_left.mpr fun k hk hk' => Finset.mem_compl.mp hk' (Finset.mem_of_mem_erase hk)
  rw [h, mul_smul, Nat.cast_smul_eq_nsmul, ← sum_const, ← smul_sub, ← smul_add, ← smul_sub]
  congr 1
  rw [← sum_sub_distrib, add_sub_assoc, add_sub_cancel_right, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by abel

/-- Lipschitz bound of the second term of the projection (zero for the score). -/
theorem wts_velMean_lip {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {χ : ℝ → ℝ} {y : ℝ}
    (hk : wts_KernFacts E χ N y) (hε : 0 < E.ε N) (hτ : 0 < scTau N) {u : ℝ} (hu : u ∈ paddedWindow E.T pad) (x x' : Pos) :
    ‖velMean E.s E.f (nearK E χ N) u x - velMean E.s E.f (nearK E χ N) u x'‖ ≤
      8 * Cf * (wts_M Cf cf * (2 * (3 * ballVol * (2 * scTau N)))) * ‖x - x'‖ := by
  have hf := hE.data.toDensData
  set R := 2 * scTau N with hR
  have hR0 : 0 < R := by positivity
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hcap (w : Pos) : ‖nearK E χ N w‖ ≤ 2 / (E.ε N) ^ 2 :=
    (hk.R_le w).trans (by
      gcongr
      exact le_max_left _ _)
  have hdom (w : Pos) : ‖nearK E χ N w‖ ≤ 2 * (if ‖w‖ ≤ R then (‖w‖ ^ 2)⁻¹ else 0) := by
    by_cases hw : ‖w‖ ≤ R
    · rw [if_pos hw]
      by_cases h0 : w = 0
      · have hz : nearK E χ N w = 0 := by
          have := hk.R_odd 0
          rw [neg_zero] at this
          have h2 : (2:ℝ) • nearK E χ N 0 = 0 := by rw [two_smul]; nth_rewrite 2 [this]; simp
          rw [h0]; exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
        rw [hz, norm_zero]; positivity
      · refine (hk.R_le w).trans (le_of_eq_of_le (div_eq_mul_inv _ _) ?_)
        have hwp : 0 < ‖w‖ := norm_pos_iff.mpr h0
        gcongr
        exact le_max_right _ _
    · rw [if_neg hw, hk.R_supp w (le_of_lt (not_le.mp hw)), norm_zero, mul_zero]
  have hKint : Integrable (fun w => ‖nearK E χ N w‖) :=
    ((integrable_inv_sq_ball R).const_mul 2).mono' hk.R_cont.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by rw [norm_norm]; exact hdom w)
  obtain ⟨hJc, hJb⟩ := gen_velJ_jets hf hE.vel hu
  set L := 8 * Cf * Cf * (∫ v : Pos, Real.exp (-(cf * ‖v‖))) with hL
  have hI0 : 0 ≤ ∫ v : Pos, Real.exp (-(cf * ‖v‖)) := integral_nonneg fun _ => (Real.exp_pos _).le
  have hL0 : 0 ≤ L := by positivity
  have hJ1 (a : Pos) : ‖fderiv ℝ (velJ E.s E.f u) a‖ ≤ L := by
    have h := hJb 1 (by norm_num) a
    rw [norm_iteratedFDeriv_one] at h
    refine h.trans (mul_le_of_le_one_right hL0 (Real.exp_le_one_iff.mpr ?_))
    exact neg_nonpos.mpr (mul_nonneg hf.c_pos.le (norm_nonneg _))
  have hJlip (a b : Pos) : ‖velJ E.s E.f u a - velJ E.s E.f u b‖ ≤ L * ‖a - b‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => (hJc.differentiable (by norm_num)) z) (fun z _ => hJ1 z) convex_univ (mem_univ b) (mem_univ a)
  have hI (a : Pos) : Integrable (fun w => inner ℝ (velJ E.s E.f u (a - w)) (nearK E χ N w)) := by
    refine (hKint.const_mul (‖velJ E.s E.f u 0‖ + L * (‖a‖ + R))).mono'
      ((hJc.continuous.comp (continuous_const.sub continuous_id)).inner hk.R_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    by_cases hw : R ≤ ‖w‖
    · rw [hk.R_supp w hw, norm_zero, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := hJlip (a - w) 0
      rw [sub_zero] at h1
      have h2 : ‖a - w‖ ≤ ‖a‖ + R := (norm_sub_le _ _).trans (by linarith [(not_le.mp hw).le])
      have h3 := norm_le_norm_add_norm_sub' (velJ E.s E.f u (a - w)) (velJ E.s E.f u 0)
      exact h3.trans (add_le_add_right (h1.trans (mul_le_mul_of_nonneg_left h2 hL0)) _)
  rw [gen_velMean_eq_velJ hf hE.vel hu _ hk.R_cont.measurable _ hcap x,
    gen_velMean_eq_velJ hf hE.vel hu _ hk.R_cont.measurable _ hcap x', ← integral_sub (hI x) (hI x')]
  have hint : ∫ w : Pos, (if ‖w‖ ≤ R then (‖w‖ ^ 2)⁻¹ else 0) = 3 * ballVol * R := integral_inv_sq_ball hR0.le
  refine (norm_integral_le_of_norm_le (((integrable_inv_sq_ball R).const_mul 2).const_mul (L * ‖x - x'‖))
    (Filter.Eventually.of_forall fun w => ?_)).trans (le_of_eq ?_)
  · rw [← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 := hJlip (x - w) (x' - w)
    rw [sub_sub_sub_cancel_right] at h1
    exact mul_le_mul h1 (hdom w) (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _))
  · rw [integral_const_mul, integral_const_mul, hint]
    unfold wts_M
    rw [abs_of_nonneg hCf, hL]
    ring

/-- The work difference minus the signed work, for a kernel `K^R` and general data of the list. -/
theorem wts_diff (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (χ : ℝ → ℝ) (I : Step N) (hI : I.InTime E.T) (hh1 : I.h ≤ 1)
    (hlen : I.b - I.a ≤ I.h) (hh : 0 ≤ I.h) (Z : ℝ → Config N) (hZ : E.Solution Z) (back : Bool) (S : Finset (Fin N)) {y : ℝ}
    (hk : wts_KernFacts E χ N y) (hε : 0 < E.ε N) (hτ : 0 < scTau N) (hq : charge N * N ≤ 1)
    (s : Fin N → ℝ) (hs : ∀ i ∈ S, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) (hs0 : ∀ i ∈ S, 0 ≤ s i)
    {sm Fd : ℝ} {R : Fin N → ℝ} (hsm : ∀ i ∈ S, s i ≤ sm) (hsm0 : 0 ≤ sm) (hR : ∀ i ∈ S, (∫ u in I.a..I.b, ‖wts_W E χ (fun u j => (I.ref E Z back u j).1) S u i‖) ≤ R i)
    (hFd : ∑ i ∈ S, ∑ j ∈ S.erase i, I.fdiff E Z (nearK E χ N) back i j ≤ Fd) :
    |(I.work E (nearK E χ N) S Z - I.work E (nearK E χ N) S (I.ref E Z back)) - I.signedWork E Z (nearK E χ N) back S| ≤
      Cf * (∑ i ∈ S, s i * R i) + Cf * sm * Fd +
        9 * Cf * (wts_M Cf cf * (2 * (3 * ballVol * (2 * scTau N)))) * I.h * I.h * ∑ i ∈ S, s i := by
  set K := nearK E χ N with hKd
  set G0 := wts_M Cf cf * (2 * (3 * ballVol * (2 * scTau N))) with hG0
  have hf := hE.data
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hG00 : 0 ≤ G0 := mul_nonneg (wts_M_nonneg _ _) (by
    have : 0 ≤ ballVol := measureReal_nonneg
    positivity)
  have hsub : Icc I.a I.b ⊆ paddedWindow E.T pad := prc_Icc_sub_window hE hI
  have hfm : I.from' back ∈ paddedWindow E.T pad := hsub (prc_from'_mem hI back)
  have hM : ∀ x, ‖K x‖ ≤ 2 / (E.ε N) ^ 2 := fun x => (hk.R_le x).trans (by
    gcongr
    exact le_max_left _ _)
  have hM0 : 0 ≤ 2 / (E.ε N) ^ 2 := by positivity
  set q := charge N with hqd
  have hq0 : 0 ≤ q := by unfold q charge; positivity
  set zR := I.ref E Z back with hzR
  have hZc (i : Fin N) : ContinuousOn (fun u => Z u i) (Icc I.a I.b) :=
    ((continuous_apply i).comp (continuous_iff_continuousAt.mpr fun t => (hZ.2 t).continuousAt)).continuousOn
  have hRc (i : Fin N) : ContinuousOn (fun u => zR u i) (Icc I.a I.b) := by
    have h1 : ContinuousOn (fun u : ℝ => (u, I.from' back, Z (I.from' back) i)) (Icc I.a I.b) :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact hE.flow.joint_continuous.comp h1 (fun u hu => ⟨hsub hu, hfm, mem_univ _⟩)
  have hhc (z : ℝ → Config N) (hz : ∀ i, ContinuousOn (fun u => z u i) (Icc I.a I.b)) (i j : Fin N) :
      ContinuousOn (fun u => wts_h E.s E.f K u (z u i) (z u j)) (Icc I.a I.b) :=
    wts_h_cont hf hE.vel hE.flow hk.R_cont hM hI.order hsub (hz i) (hz j)
  have hint {g : ℝ → ℝ} (hg : ContinuousOn g (Icc I.a I.b)) : IntervalIntegrable g volume I.a I.b :=
    hg.intervalIntegrable_of_Icc hI.order
  -- the three integrands
  let A := fun (z : ℝ → Config N) u => ∑ i ∈ S, ∑ j ∈ S.erase i, q * wts_h E.s E.f K u (z u i) (z u j)
  let B := fun u => ∑ i ∈ S, ∑ j ∈ S.erase i, inner ℝ (E.s u (zR u i))
    (q • (K ((Z u i).1 - (Z u j).1) - K ((zR u i).1 - (zR u j).1)))
  have hAc (z : ℝ → Config N) (hz : ∀ i, ContinuousOn (fun u => z u i) (Icc I.a I.b)) : ContinuousOn (A z) (Icc I.a I.b) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hhc z hz i j)
  have hΔc (i j : Fin N) : ContinuousOn (fun u => K ((Z u i).1 - (Z u j).1) - K ((zR u i).1 - (zR u j).1)) (Icc I.a I.b) :=
    (hk.R_cont.comp_continuousOn ((hZc i).fst.sub (hZc j).fst)).sub (hk.R_cont.comp_continuousOn ((hRc i).fst.sub (hRc j).fst))
  have hBc : ContinuousOn B (Icc I.a I.b) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ContinuousOn.inner (hE.vel.cont.comp (continuousOn_id.prodMk (hRc i))
        (fun u hu => ⟨hsub hu, mem_univ _⟩)) ((hΔc i j).const_smul q)
  have hwork (z : ℝ → Config N) : I.work E K S z = ∫ u in I.a..I.b, A z u := by
    rw [Step.work_eq_vel]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hI.order] at hu
    change q * pairSum S (centredS E.s E.f K u) (z u) = A z u
    rw [wts_pairSum hf hE.vel hk.R_cont.measurable hk.R_odd hM (hsub hu)]
    simp only [A, mul_sum]
    rfl
  have hsigned : I.signedWork E Z K back S = ∫ u in I.a..I.b, B u := Step.signedWork_eq_vel I E Z K back S
  have hsub1 : IntervalIntegrable (fun u => A Z u - A zR u) volume I.a I.b := hint ((hAc Z hZc).sub (hAc zR hRc))
  rw [hwork, hwork, hsigned, ← intervalIntegral.integral_sub (hint (hAc Z hZc)) (hint (hAc zR hRc)),
    ← intervalIntegral.integral_sub hsub1 (hint hBc)]
  -- the pointwise bound
  set x := fun u j => (zR u j).1 with hx
  let g1 := fun u => ∑ i ∈ S, s i * ‖wts_W E χ x S u i‖
  let g2 := fun u => ∑ i ∈ S, ∑ j ∈ S.erase i, q * ‖K ((Z u i).1 - (Z u j).1) - K ((zR u i).1 - (zR u j).1)‖
  have hWc (i : Fin N) : ContinuousOn (fun u => ‖wts_W E χ x S u i‖) (Icc I.a I.b) := by
    refine ContinuousOn.norm ?_
    change ContinuousOn (fun u => q • ∑ j ∈ S.erase i, (K (x u i - x u j) - forceMean K E.f u (x u i))) (Icc I.a I.b)
    refine (continuousOn_finsetSum _ fun j _ => ?_).const_smul q
    exact (hk.R_cont.comp_continuousOn ((hRc i).fst.sub (hRc j).fst)).sub
      (wts_mean_cont hf hE.flow hk.R_cont hM hI.order hsub (hRc i).fst)
  have hg1c : ContinuousOn g1 (Icc I.a I.b) := continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hWc i)
  have hg2c : ContinuousOn g2 (Icc I.a I.b) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hΔc i j).norm
  set c3 := 9 * Cf * G0 * I.h * ∑ i ∈ S, s i with hc3
  have hc30 : 0 ≤ c3 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf) hG00) hh) (sum_nonneg hs0)
  have hpt (u : ℝ) (hu : u ∈ Icc I.a I.b) : ‖A Z u - A zR u - B u‖ ≤ Cf * g1 u + Cf * sm * g2 u + c3 := by
    have huw := hsub hu
    have hdz (i : Fin N) (hi : i ∈ S) : ‖Z u i - zR u i‖ ≤ s i ∧ ‖(Z u i).1 - (zR u i).1‖ ≤ I.h * s i := by
      have hd := hs i hi u hu
      unfold Step.dev at hd
      rw [Prod.norm_def, max_le_iff] at hd
      obtain ⟨h1, h2⟩ := hd
      change ‖I.h⁻¹ • ((Z u i).1 - (zR u i).1)‖ ≤ s i at h1
      change ‖(Z u i).2 - (zR u i).2‖ ≤ s i at h2
      have h3 : ‖(Z u i).1 - (zR u i).1‖ ≤ I.h * s i := by
        rcases eq_or_lt_of_le hh with h0 | h0
        · have hab : I.a = I.b := le_antisymm hI.order (by linarith)
          have hu' : u = I.from' back := by
            have := prc_from'_mem hI back
            rw [← hab, Set.Icc_self, Set.mem_singleton_iff] at this
            rw [this]
            rw [← hab, Set.Icc_self, Set.mem_singleton_iff] at hu
            exact hu
          have : zR u i = Z u i := by
            rw [hu', hzR]
            exact hE.flow.self _ hfm _
          rw [this, sub_self, norm_zero, ← h0, zero_mul]
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh), inv_mul_le_iff₀ h0] at h1
          exact h1
      refine ⟨?_, h3⟩
      rw [Prod.norm_def]
      exact max_le (h3.trans (mul_le_of_le_one_left (hs0 i hi) hh1)) h2
    have hdecomp : A Z u - A zR u - B u = ∑ i ∈ S, (inner ℝ (E.s u (Z u i) - E.s u (zR u i)) (wts_W E χ x S u i)
        + ∑ j ∈ S.erase i, inner ℝ (E.s u (Z u i) - E.s u (zR u i))
            (q • (K ((Z u i).1 - (Z u j).1) - K ((zR u i).1 - (zR u j).1)))
        - ∑ _j ∈ S.erase i, q * inner ℝ (E.s u (Z u i)) (forceMean K E.f u (Z u i).1 - forceMean K E.f u (zR u i).1)
        + ∑ _j ∈ S.erase i, q * (velMean E.s E.f K u (Z u i).1 - velMean E.s E.f K u (zR u i).1)) := by
      simp only [A, B, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hW : inner ℝ (E.s u (Z u i) - E.s u (zR u i)) (wts_W E χ x S u i) =
          ∑ j ∈ S.erase i, inner ℝ (E.s u (Z u i) - E.s u (zR u i))
            (q • (K ((zR u i).1 - (zR u j).1) - forceMean K E.f u (zR u i).1)) := by
        unfold wts_W
        rw [smul_sum, inner_sum]
      rw [hW, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold wts_h
      simp only [real_inner_smul_right, inner_sub_left, inner_sub_right]
      ring
    have hscore (i : Fin N) (hi : i ∈ S) : ‖E.s u (Z u i) - E.s u (zR u i)‖ ≤ Cf * s i :=
      (hE.vel.lip huw _ _).trans (mul_le_mul_of_nonneg_left (hdz i hi).1 hCf)
    have hsb (z : Phase) : ‖E.s u z‖ ≤ Cf := by
      exact hE.vel.norm_le huw z
    have hterm (i : Fin N) (hi : i ∈ S) :
        ‖inner ℝ (E.s u (Z u i) - E.s u (zR u i)) (wts_W E χ x S u i)
          + ∑ j ∈ S.erase i, inner ℝ (E.s u (Z u i) - E.s u (zR u i))
              (q • (K ((Z u i).1 - (Z u j).1) - K ((zR u i).1 - (zR u j).1)))
          - ∑ _j ∈ S.erase i, q * inner ℝ (E.s u (Z u i)) (forceMean K E.f u (Z u i).1 - forceMean K E.f u (zR u i).1)
          + ∑ _j ∈ S.erase i, q * (velMean E.s E.f K u (Z u i).1 - velMean E.s E.f K u (zR u i).1)‖ ≤
        Cf * (s i * ‖wts_W E χ x S u i‖) + Cf * sm * (∑ j ∈ S.erase i, q * ‖K ((Z u i).1 - (Z u j).1) - K ((zR u i).1 - (zR u j).1)‖)
          + 9 * Cf * G0 * I.h * s i := by
      rw [show 9 * Cf * G0 * I.h * s i = Cf * G0 * I.h * s i + 8 * Cf * G0 * I.h * s i by ring, ← add_assoc]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
      · refine (norm_inner_le_norm _ _).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hscore i hi) (norm_nonneg _)
      · rw [mul_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        refine (norm_inner_le_norm _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hq0]
        exact mul_le_mul_of_nonneg_right ((hscore i hi).trans (mul_le_mul_of_nonneg_left (hsm i hi) hCf)) (by positivity)
      · have hG : ‖forceMean K E.f u (Z u i).1 - forceMean K E.f u (zR u i).1‖ ≤ G0 * (I.h * s i) :=
          (wts_mean_lip hE hk hε hτ huw _ _).trans (mul_le_mul_of_nonneg_left (hdz i hi).2 hG00)
        have h1 : ‖q * inner ℝ (E.s u (Z u i)) (forceMean K E.f u (Z u i).1 - forceMean K E.f u (zR u i).1)‖ ≤
            q * (Cf * (G0 * (I.h * s i))) := by
          rw [norm_mul, Real.norm_of_nonneg hq0]
          exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul (hsb _) hG (norm_nonneg _) hCf)) hq0
        have h0 : 0 ≤ Cf * (G0 * (I.h * s i)) := mul_nonneg hCf (mul_nonneg hG00 (mul_nonneg hh (hs0 i hi)))
        rw [sum_const, nsmul_eq_mul, norm_mul, Real.norm_natCast]
        refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans ?_
        have h2 : ((S.erase i).card : ℝ) * q ≤ 1 := by
          rw [mul_comm]
          exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin N)) hq0).trans hq
        rw [← mul_assoc]
        exact (mul_le_of_le_one_left h0 h2).trans_eq (by ring)
      · have hv : ‖velMean E.s E.f K u (Z u i).1 - velMean E.s E.f K u (zR u i).1‖ ≤ 8 * Cf * G0 * (I.h * s i) :=
          (wts_velMean_lip hE hk hε hτ huw _ _).trans
            (mul_le_mul_of_nonneg_left (hdz i hi).2 (mul_nonneg (mul_nonneg (by norm_num) hCf) hG00))
        have h1 : ‖q * (velMean E.s E.f K u (Z u i).1 - velMean E.s E.f K u (zR u i).1)‖ ≤
            q * (8 * Cf * G0 * (I.h * s i)) := by
          rw [norm_mul, Real.norm_of_nonneg hq0]
          exact mul_le_mul_of_nonneg_left hv hq0
        have h0 : 0 ≤ 8 * Cf * G0 * (I.h * s i) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf) hG00) (mul_nonneg hh (hs0 i hi))
        rw [sum_const, nsmul_eq_mul, norm_mul, Real.norm_natCast]
        refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans ?_
        have h2 : ((S.erase i).card : ℝ) * q ≤ 1 := by
          rw [mul_comm]
          exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin N)) hq0).trans hq
        rw [← mul_assoc]
        exact (mul_le_of_le_one_left h0 h2).trans_eq (by ring)
    rw [hdecomp]
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans (le_of_eq ?_))
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have hmaj : ContinuousOn (fun u => Cf * g1 u + Cf * sm * g2 u + c3) (Icc I.a I.b) :=
    ((continuousOn_const.mul hg1c).add (continuousOn_const.mul hg2c)).add continuousOn_const
  have h1 : ‖∫ u in I.a..I.b, (A Z u - A zR u - B u)‖ ≤ ∫ u in I.a..I.b, (Cf * g1 u + Cf * sm * g2 u + c3) :=
    intervalIntegral.norm_integral_le_of_norm_le hI.order
      (Filter.Eventually.of_forall fun u hu => hpt u (Ioc_subset_Icc_self hu)) (hint hmaj)
  rw [← Real.norm_eq_abs]
  refine h1.trans ?_
  have i1 : IntervalIntegrable (fun u => Cf * g1 u) volume I.a I.b := (hint hg1c).const_mul _
  have i2 : IntervalIntegrable (fun u => Cf * sm * g2 u) volume I.a I.b := (hint hg2c).const_mul _
  rw [intervalIntegral.integral_add (i1.add i2) intervalIntegrable_const, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have e1 : ∫ u in I.a..I.b, g1 u ≤ ∑ i ∈ S, s i * R i := by
    have he : ∫ u in I.a..I.b, g1 u = ∑ i ∈ S, s i * ∫ u in I.a..I.b, ‖wts_W E χ x S u i‖ := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => (hint (hWc i)).const_mul _)]
      exact sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    rw [he]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hR i hi) (hs0 i hi)
  have e2 : ∫ u in I.a..I.b, g2 u ≤ Fd := by
    have hc (i j : Fin N) : IntervalIntegrable (fun u => q * ‖K ((Z u i).1 - (Z u j).1) - K ((zR u i).1 - (zR u j).1)‖) volume I.a I.b :=
      (hint (hΔc i j).norm).const_mul _
    have hc' (i : Fin N) : IntervalIntegrable (fun u => ∑ j ∈ S.erase i, q * ‖K ((Z u i).1 - (Z u j).1) - K ((zR u i).1 - (zR u j).1)‖) volume I.a I.b :=
      hint (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hΔc i j).norm)
    refine le_trans (le_of_eq ?_) hFd
    rw [intervalIntegral.integral_finsetSum (fun i _ => hc' i)]
    exact sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum (fun j _ => hc i j)
  have e3 : (I.b - I.a) * c3 ≤ 9 * Cf * G0 * I.h * I.h * ∑ i ∈ S, s i :=
    (mul_le_mul_of_nonneg_right hlen hc30).trans_eq (by rw [hc3]; ring)
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left e2 (mul_nonneg hCf hsm0))) e3
  exact mul_le_mul_of_nonneg_left e1 hCf

end ChaosF.Proofs
